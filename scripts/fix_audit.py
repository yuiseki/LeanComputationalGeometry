#!/usr/bin/env python3
"""Pin each failing `#print axioms` expectation in Axioms.lean to the actual message, but only
when the actual axioms are a subset of Lean's standard three. Reads `lake build` output on stdin."""
import re, sys
STD = {"propext", "Classical.choice", "Quot.sound"}
path = "LeanComputationalGeometry/Axioms.lean"
s = open(path).read()
inp = sys.stdin.read()
for m in re.finditer(r"^\+ info: '([^']+)' depends on axioms: \[([^\]]*)\]", inp, re.M):
    name, axs = m.group(1), m.group(2)
    if not set(a.strip() for a in axs.split(",") if a.strip()) <= STD:
        sys.exit(f"non-standard axioms for {name}: {axs}")
    s = re.sub(r"(/-- info: '" + re.escape(name) + r"' depends on axioms: )\[[^\]]*\]",
               lambda mm: mm.group(1) + "[" + axs + "]", s)
for m in re.finditer(r"^\+ info: '([^']+)' does not depend on any axioms", inp, re.M):
    name = m.group(1)
    s = re.sub(r"/-- info: '" + re.escape(name) + r"' depends on axioms: \[[^\]]*\] -/",
               "/-- info: '" + name + "' does not depend on any axioms -/", s)
open(path, "w").write(s)
