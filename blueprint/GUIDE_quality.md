# Quality pass (Tau Ceti filters): instructions

You did not write these proofs. Improve the code without changing what is proved.
Fixed: `RandomZeros/Defs.lean`, `RandomZeros/Main.lean`, and every statement and name of the reviewed scaffold: before every commit `python3 scripts/check_statements.py scaffold-reviewed .` must print `OK: no statement changed`. (Other agents are still using these statements.) Lemmas that are not in the scaffold may be changed, moved, generalized, or made private if nothing outside the file uses them (grep first). If a scaffold statement has an unused hypothesis or could be better, do not change it: say so in the final message.

The folders `WeightedFock/` and `MarcoMassanedaOrtega/` are copies from other projects: do not edit them.

Work only in your worktree and only on your files. `cd` to it in every command. Builds: `scripts/lbuild RandomZeros.<Module>` (only the module build shows all warnings), small experiments `scripts/lbuild --file scratch/x.lean`. One build at a time, in the foreground, timeout 600000 ms. Never run lake directly; never `lake update/clean/exe cache get`.

* **Q1, library duplicates.** For every auxiliary lemma: is it in Mathlib, Tau Ceti (`.lake/packages/TauCeti/TauCeti`) or AnalysisToolkit (`/data/lean/papers-lean/toolkit-releases/v0.3.0/INDEX.md`)? Search by name and keyword, try `exact?` for the short ones. Replace.
* **Q2, project duplicates.** The same fact proved twice in your files or in another file of the project: keep one copy (the file that comes first in the imports), not private.
* **Q3, hypotheses and imports.** Unused `have`s, hypotheses, variables, imports: remove.
* **Q4, proofs.** *This is most of the work:* `python3 scripts/long_proofs.py` lists the proofs with more than 100 lines. No non-terminal `simp` (use `simp only` or `rw`), no proof longer than 100 lines (split in lemmas with a meaning), no file longer than 1500 lines. No `set_option`, `nolint`, `native_decide`. Shorter proofs where it is easy.
* **Q5, names and docstrings.** Mathlib names; a docstring for every declaration, private ones included, in plain mathematical English that says what is proved. The module docstring describes the proof as it is now, and names the deviations from the paper.
* **Q6, candidates for a common library.** List (name, file, statement in one line) the general lemmas that are not in the libraries.

Temporary files: only in `scratch/` of your worktree (the scratchpad and `/tmp` are shared with other agents). `Aux.lean` is not a valid file name for Lake. A new file must be imported by the module that uses it.

`#lint`: put at the end of a scratch file `import RandomZeros.<Module>` and `#lint in RandomZeros.<Module>`… if it is cheap; the coordinator runs it on everything at the end.
Commit often (message + line `Co-Authored-By: Claude Sonnet 5.6 <noreply@anthropic.com>`). Do not write in `blueprint/`: put the results in the final message (at most 40 lines): for Q1–Q5 what changed and what was only looked at, and the list of Q6.
