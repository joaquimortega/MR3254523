#!/usr/bin/env python3
"""Flag big-operator binders whose body swallows a trailing `+`/`-` term.

In Mathlib, `∫ x, a + b`, `∫⁻ x, a + b`, `⨆ i, a + b`, `⨅ i, a + b` (and `⋃`, `⋂` with `∪`, `∩`,
`\\`) parse as `∫ x, (a + b)`: their body has precedence 60, so it extends over `+`/`-` (65).
(`∑`/`∏` have body precedence 67 and stop before `+`/`-`: not flagged.)  This is usually unintended when the binder is not
enclosed in parentheses and the `+` term does not mention the bound variable.  The script scans
every `theorem`/`lemma`/`def`/`abbrev`/`structure` header (and `structure` fields) and prints each
binder whose body contains a top-level `+`/`-` outside parentheses and norms, for manual review.
A body terminated by `∂μ` is closed there.  Usage: scripts/check_binders.py [dir ...]
"""
import pathlib, re, sys

BINDER = re.compile(r'(∫⁻?|⨆|⨅|⋃|⋂)\s')
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*'
                  r'(theorem|lemma|def|abbrev|structure) (\S+)(.*?)(?=^\S|\Z)', re.M | re.S)
STOP = ('≤', '<', '=', '≥', '>', '→', '∧', '∨', '↔', ':=', '≠')

def scan(text):
    for m in DECL.finditer(text):
        kind, name, body = m.groups()
        if kind in ('theorem', 'lemma'):       # statement only
            cut = re.search(r':=|\bwhere\n', body)
            body = body[:cut.start()] if cut else body
        elif kind in ('def', 'abbrev'):        # the defining term (up to the first blank line)
            body = body.split('\n\n')[0]
        for b in BINDER.finditer(body):
            i, depth, innorm, comma = b.end(), 0, False, False
            while i < len(body):
                c = body[i]
                if c in '‖|':
                    innorm = not innorm
                elif comma and depth == 0 and not innorm and BINDER.match(body, i):
                    break                      # nested binder: checked on its own
                elif innorm:
                    pass
                elif c in '([{⟨':
                    depth += 1
                elif c in ')]}⟩':
                    if depth == 0:
                        break
                    depth -= 1
                elif depth == 0:
                    if comma and c == '∂':
                        break
                    if c == ',' and not comma:
                        comma = True
                    elif c in ',\n' and comma and re.match(r'\n\s*\n', body[i:]):
                        break
                    elif c == ',' or any(body.startswith(s, i) for s in STOP):
                        break
                    elif comma and c.isspace() and re.match(r'\s+[-+∪∩\\]\s', body[i:]):
                        line = text[:m.start()].count('\n') + body[:i].count('\n') + 1
                        yield line, name, body[b.start():i + 40].replace('\n', ' ')
                        break
                i += 1

def main(dirs):
    n = 0
    for d in dirs:
        for f in sorted(pathlib.Path(d).rglob('*.lean')):
            for line, name, ctx in scan(f.read_text()):
                print(f'{f}:{line}: {name}: {ctx}')
                n += 1
    print(f'{n} binder(s) to review')

if __name__ == '__main__':
    main(sys.argv[1:] or ['WeightedFock'])
