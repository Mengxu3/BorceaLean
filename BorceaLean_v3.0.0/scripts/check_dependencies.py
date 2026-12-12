#!/usr/bin/env python3
"""Check the complete Lean source closure and its independent two-file interface."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PUBLIC = {
    "Borcea.MainDefinitions": set(),
    "Borcea.MainStatements": {"Borcea.MainDefinitions"},
}
SOURCE = re.compile(r"^[ \t]*(?:(?:public|private|meta)[ \t]+)*import[ \t]+(\S+)", re.M)
FORBIDDEN = re.compile(r"\bnative_decide\b|decide\s+\+native|Lean\.(?:ofReduceBool|trustCompiler)\b|\b(?:sorry|admit)\b|^\s*(?:private\s+)?axiom\b",re.M)

def graph(root=ROOT):
    if any(p.parent != root/"Borcea" for p in (root/"Borcea").rglob("*.lean")):
        raise ValueError("Place project modules directly in Borcea/")
    paths = {"Borcea."+p.stem:p for p in (root/"Borcea").glob("*.lean")}
    paths["Borcea"] = root/"Borcea.lean"
    deps = {}
    for m,p in paths.items():
        s = p.read_text(encoding="utf-8")
        # Fast source lint. The Lean environment and axiom checks are authoritative.
        s = re.sub(r"/-.*?-/|--[^\n]*", " ", s, flags=re.S)
        imports = set(SOURCE.findall(s))
        if FORBIDDEN.search(s):
            raise ValueError("Forbidden proof construct in "+m)
        deps[m] = {a for a in imports if a == "Borcea" or a.startswith("Borcea.")}
        if m in PUBLIC:
            if m == "Borcea.MainStatements" and imports != PUBLIC[m]:
                raise ValueError("MainStatements must import only MainDefinitions")
            if deps[m] != PUBLIC[m] or any(not x.startswith("Mathlib.") for x in imports-deps[m]):
                raise ValueError("Invalid statement dependency in "+m)
            if re.search(r"^\s*(?:(?:private|protected)\s+)?(?:theorem|lemma|example|opaque|axiom|instance|run_cmd)\b",s,re.M):
                raise ValueError("Proof or additional assumption in "+m)
        if deps[m]-paths.keys():
            raise ValueError(f"Missing imports in {m} {deps[m]-paths.keys()}")
    if not set(PUBLIC) <= paths.keys():
        raise ValueError("The two public files are required")
    seen,active,order = set(),set(),[]
    def visit(m):
        if m in active:
            raise ValueError("Cyclic import of "+m)
        if m in seen:
            return
        active.add(m)
        for name in sorted(deps[m]):
            visit(name)
        active.remove(m)
        seen.add(m)
        order.append(m)
    visit("Borcea")
    if paths.keys()-seen:
        raise ValueError(f"Unreachable Lean modules {paths.keys()-seen}")
    return paths,deps,order

if __name__=="__main__":
    paths,deps,order = graph()
    print(f"PASS — {len(paths)} modules, no unused modules, all imports resolved.")
    print("MainDefinitions imports only Mathlib. MainStatements depends only on MainDefinitions.")
