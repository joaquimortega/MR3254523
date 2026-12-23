#!/usr/bin/env python3
"""List the declarations of RandomZeros/ with more than 100 lines, and the files with more than 1500."""
import glob, re, sys
limit = int(sys.argv[1]) if len(sys.argv) > 1 else 100
PAT = re.compile(r"^(?:@\[[^\]]*\] *)?(?:private |noncomputable |public |protected )*"
                 r"(theorem|lemma|def|structure|end|namespace|section|variable|open|/--|/-!)(?: |$)(\S*)")
for f in sorted(glob.glob("RandomZeros/**/*.lean", recursive=True)):
    lines = open(f, encoding="utf-8").read().split("\n")
    if len(lines) > 1500:
        print(f"{f}: {len(lines)} lines")
    start = name = None
    for i, line in enumerate(lines + ["end"]):
        if m := PAT.match(line):
            last = i
            while last and not lines[last - 1].strip():
                last -= 1
            if name and last - start > limit:
                print(f"{f}:{start + 1}: {name}: {last - start} lines")
            start, name = i, m[2] if m[1] in ("theorem", "lemma", "def") else None
