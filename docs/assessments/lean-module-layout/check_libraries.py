"""Test the proposed libraries against the import graph and the theorem dependency graph.

Usage: python3 check_libraries.py [REV] [TABLE.tsv] [LINKS.tsv]   (run from the repository root; stdlib only)

Lists every link from a library to one it may not use. `uses` names the declarations taken. `import`
means no recorded declaration is used, so the import may only be a habit. Tactics, notation and
attributes are not recorded, so a build has to confirm that. Imports that only carry another file are
counted as `import` too.
"""
import collections, csv, io, json, re, subprocess, sys, tarfile

MAY_USE = {"Tools": [], "Mathematics": ["Tools"], "Topology": ["Mathematics", "Tools"],
           "QuantumInformation": ["Mathematics", "Tools"],
           "QuantumCompiling": ["QuantumInformation", "Mathematics", "Tools"],
           "Physics": ["QuantumCompiling", "QuantumInformation", "Topology", "Mathematics", "Tools"]}

def main():
    rev = sys.argv[1] if len(sys.argv) > 1 else "origin/main"
    table = sys.argv[2] if len(sys.argv) > 2 else "table.tsv"
    new = {r["old"]: r["new"] for r in csv.DictReader(open(table), delimiter="\t")}
    lib = {k: v.split(".")[1] for k, v in new.items()}
    data = subprocess.run(["git", "archive", rev, "lean/SKEFTHawking", "lean/lean_deps_shards"], capture_output=True, check=True).stdout
    imports, records = collections.defaultdict(set), []
    for m in (t := tarfile.open(fileobj=io.BytesIO(data))):
        text = t.extractfile(m).read().decode() if m.isfile() else ""
        if m.name.endswith(".lean"):
            imports[m.name[5:-5].replace("/", ".")] = set(re.findall(r"^(?:public )?import (SKEFTHawking\.\S+)", text, re.M))
        elif m.name.endswith(".jsonl"): records += map(json.loads, text.splitlines())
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
    if len(sys.argv) > 3:
        with open(sys.argv[3], "w") as f:
            f.write("from\tto\tkind\tdeclarations\n")
            for a, b in bad:
                names = sorted(uses.get((a, b), ()))
                f.write(f"{new[a]}\t{new[b]}\t{'uses' if names else 'import'}\t{', '.join(names[:6])}{' ...' if len(names) > 6 else ''}\n")

if __name__ == "__main__": main()
