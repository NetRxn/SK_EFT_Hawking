-- Import the full Lean meta-programming API
import Lean
import Lean.Util.CollectAxioms
import Lean.Data.Json
import Lean.Structure
import Lean.Meta.Instances
import Lean.PrettyPrinter

-- Import the root module which transitively imports ALL project modules.
-- This ensures ExtractDeps always sees every declaration without maintaining
-- a separate import list that drifts out of sync.
import SKEFTHawking
-- Memoized transitive axiom-closure + the immediate constant-dependency graph (one Tarjan pass).
-- `axiomClosuresWithDeps` returns both the per-decl axiom closure AND `depCache` (every const's
-- immediate `type ∪ value` references), so proof-dependency edges come for free — see below.
import SKEFTHawking.AxiomClosure

/-!
# ExtractDeps — Lean 4 meta-programming script for dependency extraction

Extracts all declarations from the SKEFTHawking namespace with:
- kind (axiom, theorem, def, structure, class, instance, inductive, opaque)
- type signature (pretty-printed)
- module of origin
- transitive axiom dependencies (via the memoized `AxiomClosure`), split into project vs core
- structure field names and types
- **proof-dependency edges** (`name_deps_project`): the project-local constants this declaration's
  `type ∪ value` immediately references — the who-invokes-whom DAG the proof-dependency graph /
  derived atlas frontier needs.
- **statement-vs-proof split** (`type_deps_project` / `value_deps_project`, R-06 2026-07-20): the same
  immediate references partitioned into the constants used in the declaration's TYPE (statement /
  "assumes") vs its VALUE (proof / "uses"). `name_deps_project` (the union) is retained verbatim for
  consumer back-compat; the two split fields are additive, so an old `lean_deps.json` (pre-re-extract)
  simply lacks them and every consumer that reads `name_deps_project` is unaffected.

**ADR-005 D-G (proof-dep edges are a free byproduct).** `name_deps_project` is derived from the
immediate-dependency map (`depCache`) that the axiom-closure Tarjan pass (`AxiomClosure`) ALREADY
builds and would otherwise discard — there is NO second `getUsedConstantsAsSet` traversal, no
`EXTRACT_NAME_DEPS` opt-in, and no per-decl time budget. The O(total-expr-size) walk is paid once,
in `axiomClosuresWithDeps`, for every extraction.

Output: JSON array to stdout, consumed by `extract_lean_deps.py`.
-/

open Lean
open Lean.Meta

/-- The SKEFTHawking namespace prefix. -/
private def skPrefix : Name := `SKEFTHawking

/-- Check if a Name is in the SKEFTHawking namespace. -/
private def inSKNamespace (n : Name) : Bool :=
  skPrefix.isPrefixOf n

/-- Check if a Name lives in a module belonging to the SKEFTHawking package
    (i.e., the module path starts with `SKEFTHawking`). This is the architectural
    successor to `inSKNamespace`: it includes declarations defined at root namespace
    (or sub-namespaces like `FermionBag4D`) as long as they live in our package. -/
private def inSKPackage (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let modules := env.header.modules
    if h : idx.toNat < modules.size then
      skPrefix.isPrefixOf modules[idx.toNat].module
    else false
  | none => false

/-- The libraries whose source lives in this repository. They can change under an unchanged producer
pin, so their axiom closures are recomputed on every run and never cached. A test compares this list
with the `lean_lib` entries of `lakefile.toml`. -/
private def localLibraries : List Name := [`SKEFTHawking, `NavierStokes]

/-- Is this declaration compiled from source in this repository, rather than from a pinned package? -/
private def isLocalSource (env : Environment) (n : Name) : Bool :=
  match (env.getModuleIdxFor? n).bind fun idx => env.header.modules[idx.toNat]? with
  | some m => localLibraries.any (·.isPrefixOf m.module)
  | none => false

/-- Check if a Name is an auxiliary/internal name (contains `._` component). -/
private def isAuxName (n : Name) : Bool :=
  n.isInternal

/-- **Is this declaration COMPILER-GENERATED rather than author-written?**

    Answered STRUCTURALLY, from Lean's own predicates, so consumers stop inferring it from
    the shape of a name. Downstream Python previously matched `.casesOn` / `.injEq` /
    `._eq_1` with a regex; every count that filtered on it inherited that guess.

    Sources, because no single predicate covers the family:
    * `Name.isInternalDetail` — `_`-prefixed parts, `eq_N`, `match_N`, `proof_N`, `omega_N`,
      numeric components (so `._eq_1`, `.proof_2`, `._sunfold`);
    * `isAuxRecursor` — the `@[auxRecursor]` family (`casesOn`, `recOn`, …);
    * `isNoConfusion` — `noConfusion` ONLY, see below;
    * an explicit suffix leg for the families the three env predicates miss.

    ⚠️ **THE SUFFIX LEG IS LOAD-BEARING; the docstring used to claim coverage this
    predicate did not have.** It said `isNoConfusion` covers "`noConfusion` /
    `noConfusionType`" — `Lean.isNoConfusion` returns **false** for `noConfusionType`.
    And `.injEq` was named in the motivation as one of the three families this field
    replaces the downstream regex for, while no leg matched it at all. Measured on the
    live extraction (2026-08-10), the field marked these COMPILER-GENERATED
    declarations as author-written:

        noConfusionType  498
        injEq (any)      417   (400 of them `.mk.injEq`)
        below              3
        brecOn             3
        UNION            921

    So the field billed as strictly better than the regex was LESS complete on two of
    the three families it cites, and any consumer switching to it inflated
    author-written counts by 921. `below`/`brecOn` are `@[auxRecursor]` for inductives
    but not for structures, which is why they leak here.

    Constructors, recursors and `Quot` never reach here: `shouldSkip` drops them earlier. -/
private def isCompilerSuffix (n : Name) : Bool :=
  match n with
  | .str _ s => s == "noConfusionType" || s == "injEq" || s == "below" || s == "brecOn"
  | _        => false

private def isAutogenerated (env : Environment) (n : Name) : Bool :=
  n.isInternalDetail || isAuxRecursor env n || isNoConfusion env n || isCompilerSuffix n

/-- Check if a Name's last string component starts with "inst".
    This is Lean's naming convention for auto-generated instances. -/
private def nameHasInstPrefix (n : Name) : Bool :=
  match n with
  | .str _ s => s.startsWith "inst"
  | _ => false

/-- Classify a ConstantInfo into a kind string.
    Priority: structure/class > instance > base ConstantInfo kind.
    Uses CoreM for instance check, with name heuristic fallback. -/
private def classifyDecl (env : Environment) (name : Name) (ci : ConstantInfo) : MetaM String := do
  -- Check structure/class before falling through to generic classification
  if isStructure env name then
    return if isClass env name then "class" else "structure"
  -- Check instance via extension, then fallback to name heuristic
  else if (← isInstance name) || nameHasInstPrefix name then
    return "instance"
  else
    return match ci with
    | .axiomInfo _  => "axiom"
    | .thmInfo _    => "theorem"
    | .defnInfo _   => "def"
    | .opaqueInfo _ => "opaque"
    | .inductInfo _ => "inductive"
    | .ctorInfo _   => "constructor"
    | .recInfo _    => "recursor"
    | .quotInfo _   => "quot"

/-- Get the module name for a declaration from the environment. -/
private def getModuleName (env : Environment) (name : Name) : String :=
  match env.getModuleIdxFor? name with
  | some idx =>
    let modules := env.header.modules
    if h : idx.toNat < modules.size then
      toString modules[idx.toNat].module
    else
      "<unknown>"
  | none => "<current>"

/-- Pretty-print an expression to a string in MetaM.
    Falls back to a simple string representation on timeout or error. -/
private def ppExprStr (e : Expr) : MetaM String := do
  try
    let fmt ← Lean.PrettyPrinter.ppExpr e
    return toString fmt
  catch _ =>
    -- Fallback: use a basic string representation
    return s!"<expr:{e.hash}>"

/-- Render every declaration's type, on all cores. This is never cached: the text depends on binder
names and kinds, on those of every constant it applies, and on definitions unfolded to find them. -/
private def renderTypes (decls : Array (Name × ConstantInfo)) : MetaM (Std.HashMap Name String) := do
  let context ← readThe Core.Context
  let env ← getEnv
  let mut tasks := #[]
  for start in [0:decls.size:500] do
    let render : MetaM (Array (Name × String)) :=
      (decls.extract start (start + 500)).mapM fun (name, ci) => return (name, ← ppExprStr ci.type)
    tasks := tasks.push (← IO.asTask (Prod.fst <$> render.run'.toIO context { env := env }))
  let mut rendered := {}
  for task in tasks do
    rendered := rendered.insertMany (← IO.ofExcept task.get)
  return rendered

/-- The fields a structure or class declares, with the rendered types of their projections. -/
private def structureFields (env : Environment) (types : Std.HashMap Name String) (name : Name) :
    MetaM (Array (String × String)) := do
  let some info := getStructureInfo? env name | return #[]
  info.fieldNames.mapM fun field => do
    let projection := name ++ field
    let type ← match types[projection]?, env.find? projection with
      | some type, _    => pure type
      | none, some proj => ppExprStr proj.type
      | none, none      => pure "<unknown>"
    return (toString field, type)

/-- Check if a ConstantInfo should be skipped (constructors, recursors, quot). -/
private def shouldSkip (ci : ConstantInfo) : Bool :=
  match ci with
  | .ctorInfo _ => true
  | .recInfo _  => true
  | .quotInfo _ => true
  | _ => false

/-- Split a declaration's immediate constant references into the constants used in its **type**
    (statement dependencies — "assumes / mentions in its type") and the constants used in its
    **value** (proof/definition dependencies — "uses in its proof"). Mirrors exactly the per-kind
    match `AxiomClosure.immediateRefs` uses (only `defn`/`thm`/`opaque` carry a value expression),
    so the split is the same `getUsedConstantsAsSet` walk, partitioned instead of unioned.

    R-06 (2026-07-20): `name_deps_project` was the *union* of these two sets while being called
    "proof dependencies", so a reverse edge could not distinguish "appears in the type" from
    "appears in the proof". This helper is the source of the honest `type_deps_project` /
    `value_deps_project` split emitted alongside the (unchanged, back-compat) union. -/
private def typeValueConsts (ci : ConstantInfo) : Array Name × Array Name :=
  let typeConsts := ci.type.getUsedConstantsAsSet.toArray
  let valueConsts := match ci with
    | .defnInfo v   => v.value.getUsedConstantsAsSet.toArray
    | .thmInfo v    => v.value.getUsedConstantsAsSet.toArray
    | .opaqueInfo v => v.value.getUsedConstantsAsSet.toArray
    | _             => #[]
  (typeConsts, valueConsts)

/-- Process a single declaration: extract all metadata as JSON.

`nameDeps` is the project-local immediate reference list from the Tarjan pass, excluding self edges.
Reusing that list here and in the cache key keeps the cached union aligned with emitted edges. -/
private def buildDeclJsonStr (env : Environment) (name : Name) (nameDeps : Array Name)
    (typeStr : String) (fields : Array (String × String)) (kind : String) (moduleName : String)
    (axioms : Array Name) : String :=
  -- Everything but the environment is precomputed by the caller, which also builds the JSON cache
  -- key from it (ADR-005 D-G.2 Phase 1c). This runs ONLY on a JSON-cache miss; the dominant cost is the
  -- `Json.mkObj` build + ~10 `toString`-of-`Name` per decl, which the cache skips on a hit.
  let projectAxioms := axioms.filter (fun a => inSKPackage env a)
  let coreAxioms := axioms.filter (fun a => !inSKPackage env a)

  -- Proof-dependency edges: the project-local immediate references in this decl's `type ∪ value`,
  -- taken straight from the axiom-closure pass's `depCache` (ADR-005 D-G byproduct). Excludes
  -- self-references and non-project (Mathlib/core) names so the edge set is the project DAG.
  -- `name_deps_project` is the UNION (retained verbatim for consumer back-compat).

  -- R-06 honest split: partition the immediate references into statement (`type_deps_project`) and
  -- proof/value (`value_deps_project`) sets, so a downstream reverse edge can distinguish "assumes /
  -- mentions in its type" from "uses in its proof". Computed directly from THIS decl's type and value
  -- expressions (a local, per-decl walk mirroring the `defn`/`thm`/`opaque` cases of
  -- `AxiomClosure.immediateRefs`), with the identical `inSKPackage ∧ ≠ self` project-filter as
  -- `name_deps_project`. The union of the two closely tracks `name_deps_project` (both are the
  -- project-filtered `getUsedConstantsAsSet` of `type ∪ value`); they can differ only where the
  -- closure pass folds in extra references for a kind that carries no `value` here (e.g. an
  -- inductive's constructors) — which is why `name_deps_project` (the union) is kept as the
  -- authoritative back-compat field and these two are additive.
  let (typeConstsAll, valueConstsAll) :=
    match env.find? name with
    | some ci => typeValueConsts ci
    | none    => (#[], #[])
  let typeDeps := typeConstsAll.filter (fun n => inSKPackage env n && n != name)
  let valueDeps := valueConstsAll.filter (fun n => inSKPackage env n && n != name)

  let json := Json.mkObj [
    ("name", Json.str (toString name)),
    ("kind", Json.str kind),
    ("module", Json.str moduleName),
    ("type", Json.str typeStr),
    ("axiom_deps_project", Json.arr (projectAxioms.map (fun a => Json.str (toString a)))),
    ("axiom_deps_core", Json.arr (coreAxioms.map (fun a => Json.str (toString a)))),
    ("name_deps_project", Json.arr (nameDeps.map (fun a => Json.str (toString a)))),
    -- R-06 honest statement-vs-proof split (additive; old consumers keep reading name_deps_project).
    ("type_deps_project", Json.arr (typeDeps.map (fun a => Json.str (toString a)))),
    ("value_deps_project", Json.arr (valueDeps.map (fun a => Json.str (toString a)))),
    -- Retained for consumer back-compat: edges are ALWAYS populated now (no opt-in, no budget),
    -- so name_deps_extracted is always true and name_deps_timed_out always false.
    ("name_deps_extracted", Json.bool true),
    ("name_deps_timed_out", Json.bool false),
    -- Compiler-generated vs author-written, decided by Lean rather than by a downstream
    -- regex over the name. See `isAutogenerated`.
    ("autogen", Json.bool (isAutogenerated env name)),
    ("structure_fields", Json.arr (fields.map fun (field, type) =>
      Json.mkObj [("name", Json.str field), ("type", Json.str type)]))
  ]
  -- Return the COMPACT (`Json.compress`) rendering — canonical, deterministic, ~25 % smaller than the
  -- pretty form, and version-stable (no Format line-width layout to drift). The loop caches it verbatim
  -- and `main` streams the array as `[s₀,s₁,…]`; the result is well-formed compact JSON parsed
  -- identically by every downstream `json.load` consumer (ADR-005 D-G.2 Phase 1c).
  Json.compress json

/-- Encode a cache name by its ordered components. A JSON string represents
a string component, and a JSON natural number represents a numeric component. -/
private def encodeCacheName (name : Name) : Json :=
  .arr (components name)
where
  components : Name → Array Json
    | .anonymous => #[]
    | .str parent component => (components parent).push (.str component)
    | .num parent component => (components parent).push (toJson component)

private def decodeCacheName (json : Json) : Except String Name := do
  (← json.getArr?).foldlM (init := .anonymous) fun name component =>
    match component with
    | .str s => pure (.str name s)
    | .num _ => return .num name (← component.getNat?)
    | _ => throw "invalid cache name component"

private def decodeCacheHash (json : Json) : Except String UInt64 := do
  let some hash := (← json.getStr?).toNat? | throw "invalid cache hash"
  if hash < UInt64.size then return hash.toUInt64
  throw "cache hash outside UInt64"

-- Display-string cache files have no schema version and trigger a cold rebuild.
private def cacheVersion : Nat := 3

private def loadCacheRows (file : System.FilePath) (pin : Option String) :
    IO (Array Json) := do
  let some expected := pin | return #[]
  try
    let content ← IO.FS.readFile file
    let rows : Except String (Array Json) := do
      let json ← Json.parse content
      unless (← (← json.getObjVal? "version").getNat?) == cacheVersion do
        throw "unsupported cache version"
      unless (← (← json.getObjVal? "pin").getStr?) == expected do
        throw "stale cache pin"
      (← json.getObjVal? "entries").getArr?
    return rows.toOption.getD #[]
  catch _ => return #[]

private def saveCacheRows (file : System.FilePath) (rows : Array Json)
    (pin : Option String) : IO Unit := do
  let some value := pin | return ()
  let fields := [("version", toJson cacheVersion), ("pin", .str value), ("entries", .arr rows)]
  IO.FS.writeFile file (Json.mkObj fields).compress

/-- Persistent immediate-ref cache file (ADR-005 D-G.2), relative to the `lean/` cwd. Gitignored. -/
private def immRefCachePath : System.FilePath := ".lean_immref_cache.json"

/-- Load complete immediate-reference rows. A malformed reference invalidates
its row so the extractor recomputes all of that declaration's edges. -/
private def loadImmRefCache (pin : Option String) : IO (Std.HashMap Name (UInt64 × Array Name)) := do
  let mut cache := {}
  for entry in ← loadCacheRows immRefCachePath pin do
    if let .ok #[jn, jh, jr] := entry.getArr? then
      if let (.ok name, .ok hash, .ok refs) :=
          (decodeCacheName jn, decodeCacheHash jh, jr.getArr? >>= (·.mapM decodeCacheName)) then
        cache := cache.insert name (hash, refs)
  return cache

private def saveImmRefCache (pin : Option String)
    (cache : Std.HashMap Name (UInt64 × Array Name)) : IO Unit := do
  let rows := cache.toArray.map fun (name, (hash, refs)) =>
    Json.arr #[encodeCacheName name, .str (toString hash), .arr (refs.map encodeCacheName)]
  saveCacheRows immRefCachePath rows pin

/-- Persistent Mathlib boundary axiom-closure cache (ADR-005 D-G.2). Gitignored.
The pin tracks the toolchain and resolved dependencies used to compute a closure. -/
private def mathlibCachePath : System.FilePath := ".lean_mathlib_closure_cache.json"

/-- A single identity for all three persisted caches. Bind the interpreted entry point,
the compiled traversal module selected by Lean's search path, the runtime/toolchain and
the resolved package configuration. If any input cannot be read, do not reuse or save
persistent rows. Ordinary proof edits still use the per-declaration key. -/
private def computePinKey : IO (Option String) := do
  try
    let traversal ← Lean.findOLean `SKEFTHawking.AxiomClosure
    let paths : List System.FilePath :=
      ["lake-manifest.json", "lakefile.toml", "lean-toolchain",
       "SKEFTHawking/ExtractDeps.lean", traversal]
    let mut key := mixHash (mixHash (hash cacheVersion) Lean.versionString.hash) Lean.githash.hash
    for path in paths do
      let bytes ← IO.FS.readBinFile path
      if bytes.size == 0 then return none
      key := mixHash key (hash bytes)
    return some (toString key)
  catch e =>
    IO.eprintln s!"[name_deps] persistent cache disabled: {e}"
    return none

private def loadMathlibCache (pin : Option String) : IO (Std.HashMap Name (Array Name)) := do
  let mut cache := {}
  for entry in ← loadCacheRows mathlibCachePath pin do
    if let .ok #[jn, ja] := entry.getArr? then
      if let (.ok name, .ok axioms) :=
          (decodeCacheName jn, ja.getArr? >>= (·.mapM decodeCacheName)) then
        cache := cache.insert name axioms
  return cache

private def saveMathlibCache (pin : Option String) (cache : Std.HashMap Name (Array Name)) : IO Unit := do
  let rows := cache.toArray.map fun (name, axioms) =>
    Json.arr #[encodeCacheName name, .arr (axioms.map encodeCacheName)]
  saveCacheRows mathlibCachePath rows pin

/-- Load a rendered-string cache keyed by structural name and declaration hash. -/
private def loadTextCache (file : System.FilePath) (pin : Option String) :
    IO (Std.HashMap Name (UInt64 × String)) := do
  let mut cache := {}
  for entry in ← loadCacheRows file pin do
    if let .ok #[jn, jh, jt] := entry.getArr? then
      if let (.ok name, .ok hash, .ok rendered) :=
          (decodeCacheName jn, decodeCacheHash jh, jt.getStr?) then
        cache := cache.insert name (hash, rendered)
  return cache

private def saveTextCache (file : System.FilePath) (pin : Option String)
    (cache : Std.HashMap Name (UInt64 × String)) : IO Unit := do
  let rows := cache.toArray.map fun (name, (hash, rendered)) =>
    Json.arr #[encodeCacheName name, .str (toString hash), .str rendered]
  saveCacheRows file rows pin

/-- Persistent **per-decl rendered-JSON** cache (ADR-005 D-G.2 Phase 1c), relative to `lean/` cwd.
Gitignored. The JSON build (`Json.mkObj` + ~244k `toString`-of-`Name`) is the dominant warm cost
(~124 s benched); this caches `name ↦ (key, jsonString)` so an unchanged decl reuses its compressed
JSON verbatim, skipping the entire build. The per-decl `key` covers every value `buildDeclJsonStr`
writes, and the shared producer pin covers its code. A field added to the record must be added to
`jsonCacheKey` too. The standing check is that a cached and an uncached run are byte-identical. -/
private def jsonCachePath : System.FilePath := ".lean_json_cache.json"

/-- Per-decl JSON-cache key: the values written to the record. The type and the structure fields enter
as rendered text. `declHash` stands for the split of `nameDeps` into statement and proof edges, and
each axiom carries the project/core side it is listed on. -/
private def jsonCacheKey (env : Environment) (name : Name) (declH : UInt64) (typeStr : String)
    (fields : Array (String × String)) (kind moduleName : String)
    (axioms nameDeps : Array Name) : UInt64 :=
  let axiomSides := axioms.map fun a => (a, inSKPackage env a)
  hash [declH, hash typeStr, hash fields, hash kind, hash moduleName, hash axiomSides, hash nameDeps,
    hash (isAutogenerated env name)]

/-- Main extraction: iterate over all constants, filter, process.
    Filters by module membership in the SKEFTHawking package, not by namespace.
    This catches Phase-4 modules (FermionBag4D, SO4Weingarten, etc.) whose
    declarations live at root/sub-namespace but in a SKEFTHawking.* module. -/
private def extractAll (env : Environment) (valCache : Std.HashMap Name (UInt64 × Array Name))
    (mathlibCache : Std.HashMap Name (Array Name))
    (jsonCache : Std.HashMap Name (UInt64 × String))
    : MetaM (Array String × Std.HashMap Name (UInt64 × Array Name)
             × Std.HashMap Name (Array Name)
             × Std.HashMap Name (UInt64 × String)) := do
  -- Collect all declaration names from modules in the SKEFTHawking package
  let declNames : Array (Name × ConstantInfo) :=
    env.constants.fold (init := #[]) fun acc name ci =>
      if inSKPackage env name && !shouldSkip ci && !isAuxName name
          && !(`SKEFTHawking.AxiomClosure).isPrefixOf name then
        acc.push (name, ci)
      else
        acc
  -- Sort by name for deterministic output. Precompute each decl's `toString` key ONCE (not O(n log n)
  -- times inside the comparator — the comparator-side `toString` was a measurable slice of env-scan).
  let declNames := ((declNames.map (fun p => (toString p.1, p))).qsort (fun a b => a.1 < b.1)).map (·.2)
  -- ONE Tarjan pass yields the batched axiom closures + the immediate-dependency map (`depCache`)
  -- + the updated incremental immref cache (`newCache`) + the updated Mathlib boundary leaf cache
  -- (`newMathlib`), all ADR-005 D-G.2. `name_deps_project` derives from `depCache` in `processDecl`
  -- — no separate proof-term walk (ADR-005 D-G). Mathlib consts in `mathlibCache` are walk leaves.
  let (closures, immDeps, newCache, newMathlib) ←
    SKEFTHawking.AxiomClosure.axiomClosuresWithDepsCached (declNames.map (·.1))
      (isLocalSource env) valCache
      -- A cached package name may since have been declared in this repository instead.
      (mathlibCache.filter fun name _ => !isLocalSource env name)
  let mut results : Array String := #[]
  let mut newJsonCache : Std.HashMap Name (UInt64 × String) := {}
  let types ← renderTypes declNames
  for (name, ci) in declNames do
    -- Phase 1c per-decl JSON cache: on a hit, reuse the verbatim compressed string and SKIP the whole
    -- `buildDeclJsonStr` build. `jsonCacheKey` covers its inputs and the producer pin its code.
    let h := SKEFTHawking.AxiomClosure.declHash env name
    let typeStr := types.getD name "<unknown>"
    let fields ← structureFields env types name
    let kind ← classifyDecl env name ci
    let moduleName := getModuleName env name
    let axioms := (closures[name]?).getD #[]
    let nameDeps := ((immDeps[name]?).getD #[]).filter (fun n => inSKPackage env n && n != name)
    let key := jsonCacheKey env name h typeStr fields kind moduleName axioms nameDeps
    let build := fun (_ : Unit) =>
      buildDeclJsonStr env name nameDeps typeStr fields kind moduleName axioms
    let jstr := match jsonCache[name]? with
      | some (k, s) => if k == key then s else build ()
      | none        => build ()
    newJsonCache := newJsonCache.insert name (key, jstr)
    results := results.push jstr
  return (results, newCache, newMathlib, newJsonCache)

/-- Entry point: load environment, run extraction, print JSON. -/
unsafe def main : IO Unit := do
  -- Initialize Lean search path
  Lean.initSearchPath (← Lean.findSysroot)
  -- Import all project modules
  let imports : Array Import := #[{ module := `SKEFTHawking.ExtractDeps }]
  let env ← importModules imports {} 0
  -- Set up Core/Meta context for ppExpr and collectAxioms
  -- Disable heartbeat limit (0 = unlimited) for bulk extraction
  let opts := ({} : Options).insert `maxHeartbeats (0 : Nat)
  let coreCtx : Lean.Core.Context := {
    fileName := "<ExtractDeps>"
    fileMap := { source := "", positions := #[0] }
    options := opts
    maxHeartbeats := 0  -- unlimited
  }
  let coreState : Lean.Core.State := { env := env }
  -- Load the three ADR-005 D-G.2 caches under one producer pin; run; persist all three.
  let pin ← computePinKey
  let valCache ← loadImmRefCache pin
  let mathlibCache ← loadMathlibCache pin
  let jsonCache ← loadTextCache jsonCachePath pin
  let (results, newCache, newMathlib, newJsonCache) ← Lean.Core.CoreM.toIO'
    (MetaM.run' (extractAll env valCache mathlibCache jsonCache)) coreCtx coreState
  saveImmRefCache pin newCache
  saveMathlibCache pin newMathlib
  saveTextCache jsonCachePath pin newJsonCache
  -- Stream the JSON array to stdout as `[s₀,s₁,…]` from the per-decl COMPACT strings (consumed by
  -- scripts/extract_lean_deps.py). Streaming avoids an O(n²) multi-MB string rebuild and lets the
  -- Phase-1c JSON cache feed verbatim strings straight through. NOTE: this emits COMPACT JSON, vs the
  -- pre-1c pretty-printed `toString (Json.arr …)` — same data, parsed identically by every
  -- `json.load` consumer, ~25 % smaller; the one-time reformat is expected on the 1c regen.
  let out ← IO.getStdout
  out.putStr "["
  let mut first := true
  for s in results do
    if first then first := false else out.putStr ","
    out.putStr s
  out.putStr "]\n"
  -- Status on stderr (stdout is captured by the Python wrapper).
  IO.eprintln s!"[name_deps] proof-dep edges from the axiom-closure pass (ADR-005 D-G) — {results.size} decls; immref cache {valCache.size}->{newCache.size}; mathlib leaf cache {mathlibCache.size}->{newMathlib.size}; json cache {jsonCache.size}->{newJsonCache.size} (D-G.2)."
