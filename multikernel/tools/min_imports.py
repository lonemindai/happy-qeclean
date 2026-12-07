#!/usr/bin/env python3
"""min_imports.py SRCROOT... < DEPS-lines > deps.tsv
Read `DEPS<TAB>name<TAB>own<TAB>[m1, m2, ...]<TAB>levels` lines (tools/lean/StmtDeps.lean) and replace each module
list by its minimal subset under the transitive import relation: a module is dropped when another module of the
list already imports it (directly or transitively). The import graph is read from the `import` lines of the
sources under the given roots (project, .lake/packages/*, the toolchain's src/lean)."""
import os, re, sys, functools
roots = sys.argv[1:]
def path_of(mod):
    rel = mod.replace(".", "/") + ".lean"
    for r in roots:
        p = os.path.join(r, rel)
        if os.path.exists(p): return p
    return None
@functools.lru_cache(maxsize=None)
def direct(mod):
    p = path_of(mod)
    if not p: return ()
    out = []
    for l in open(p, encoding="utf-8", errors="replace"):
        m = re.match(r"^\s*(?:public\s+|private\s+)?(?:meta\s+)?import\s+(?:all\s+)?(\S+)", l)
        if m: out.append(m.group(1))
        elif l.strip() and not l.lstrip().startswith(("--", "/-", "module", "prelude", "public", "import")) and out: break
    return tuple(out)
CL = {}
def closure(mod):
    """transitive imports of mod, iterative (memoised; tolerant of parse artefacts that look like cycles)"""
    if mod in CL: return CL[mod]
    seen = set(); stack = list(direct(mod))
    while stack:
        d = stack.pop()
        if d in seen or d == mod: continue
        seen.add(d)
        if d in CL: seen |= CL[d]
        else: stack.extend(direct(d))
    CL[mod] = frozenset(seen); return CL[mod]
sys.setrecursionlimit(100000)
for line in sys.stdin:
    if not line.startswith("DEPS"): continue
    _, n, own, mods, lv = line.rstrip("\n").split("\t")
    ms = [m.strip() for m in mods.strip("[]").split(",") if m.strip()]
    keep = [m for m in ms if not any(m in closure(o) for o in ms if o != m)]
    unresolved = [m for m in ms if path_of(m) is None]
    print("\t".join(["DEPS", n, own, "[" + ", ".join(keep) + "]", lv] + (["UNRESOLVED:" + ",".join(unresolved)] if unresolved else [])))
