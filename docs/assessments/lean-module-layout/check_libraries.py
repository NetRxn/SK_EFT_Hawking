"""Test the proposed libraries against the import graph and the theorem dependency graph.

Usage: python3 check_libraries.py [REV] [TABLE.tsv] [LINKS.tsv]   (run from the repository root; stdlib only)

Lists every link from a library to one it may not use. `uses` names the declarations taken. The records
leave out private proofs, tactics, notation and attributes, so other imports are searched in the source:
`named in source` lists names of the imported file found in the text, `carries` lists names found in a file
that only this import brings in, and `no name found` still needs a build before the import is cut.
Exits 1 if a module has no row, or a row has no module.
"""
import collections, csv, io, json, re, subprocess, sys, tarfile

MAY_USE = {"Tools": [], "Mathematics": ["Tools"], "Topology": ["Mathematics", "Tools"],
           "QuantumInformation": ["Mathematics", "Tools"],
           "QuantumCompiling": ["QuantumInformation", "Mathematics", "Tools"],
           "Physics": ["QuantumCompiling", "QuantumInformation", "Topology", "Mathematics", "Tools"]}
DECL = (r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|noncomputable|protected|scoped|local)\s+)*"
        r"(?:theorem|lemma|def|abbrev|structure|inductive|class|instance)\s+([^\s:({\[]+)")

def main():
    rev = sys.argv[1] if len(sys.argv) > 1 else "origin/main"
    table = sys.argv[2] if len(sys.argv) > 2 else "table.tsv"
    new = {r["old"]: r["new"] for r in csv.DictReader(open(table), delimiter="\t")}
    lib = {k: v.split(".")[1] for k, v in new.items()}
    data = subprocess.run(["git", "archive", rev, "lean/SKEFTHawking", "lean/lean_deps_shards"], capture_output=True, check=True).stdout
    text_of = {}
    imports, records = collections.defaultdict(set), []
    for m in (t := tarfile.open(fileobj=io.BytesIO(data))):
        text = t.extractfile(m).read().decode() if m.isfile() else ""
        if m.name.endswith(".lean"):
            text_of[m.name[5:-5].replace("/", ".")] = text
            imports[m.name[5:-5].replace("/", ".")] = set(re.findall(r"^(?:public )?import (SKEFTHawking\.\S+)", text, re.M))
        elif m.name.endswith(".jsonl"): records += map(json.loads, text.splitlines())
    missing, stale = sorted(set(text_of) - set(new)), sorted(set(new) - set(text_of))
    for what, names in (("modules without a row", missing), ("rows without a module", stale)):
        if names: print(what, len(names), names[:10], file=sys.stderr)
    if missing or stale: return 1
    home = {r["name"]: r["module"] for r in records}
    uses = collections.defaultdict(set)
    for r in records:
        for d in r.get("name_deps_project") or []:
            if home.get(d, r["module"]) != r["module"]: uses[r["module"], home[d]].add(d)
    edges = {(a, b) for a in imports for b in imports[a] if a in lib and b in lib} | {e for e in uses if e[0] in lib and e[1] in lib}
    bad = sorted((a, b) for a, b in edges if lib[a] != lib[b] and lib[b] not in MAY_USE[lib[a]])
    used = [e for e in bad if e in uses]
    print("modules", dict(collections.Counter(lib.values())))
    print(len(used), "links use a declaration, from", len({a for a, _ in used}), "modules;", len(bad) - len(used), "are imports only")
    print(collections.Counter((lib[a], lib[b]) for a, b in used))
    def reach(start):
        seen, todo = set(), list(start)
        while todo:
            if (m := todo.pop()) not in seen: seen.add(m); todo += imports.get(m, ())
        return seen
    def named(a, b):
        body = re.sub(r"/-.*?-/|--[^\n]*", "", text_of[a], flags=re.S)
        names = {n.split(".")[-1] for n in re.findall(DECL, text_of[b], re.M)}
        return sorted(n for n in names if len(n) > 3 and re.search(r"(?<!\w)" + re.escape(n) + r"(?!\w)", body))
    def kind(a, b):
        if (a, b) in uses: return "uses", sorted(uses[a, b])
        if found := named(a, b): return "named in source", found
        only = reach([b]) - reach(imports[a] - {b}) - {b}
        if found := sorted({n for m in only for n in named(a, m)}): return "carries", found
        return "no name found", []
    if len(sys.argv) > 3:
        with open(sys.argv[3], "w") as f:
            f.write("from\tto\tkind\tdeclarations\n")
            for a, b in bad:
                how, names = kind(a, b)
                f.write(f"{new[a]}\t{new[b]}\t{how}\t{', '.join(names[:6])}{' ...' if len(names) > 6 else ''}\n")

if __name__ == "__main__": sys.exit(main())
