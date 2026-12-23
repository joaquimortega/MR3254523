# Guide for independent referees
You did not write what you review. Find problems before the statements are frozen. The authoritative source is the PDF in `literature/` (not the TeX). For every declaration of your files check:
(1) truth as written in Lean (junk values: x/0, `arg 0`, `deriv` of a non-differentiable function, functions outside their domain, `n = 0`, `n = 1`, coincident roots, numerals or bounds read as `ℕ`); try to build counterexamples;
(2) faithfulness to the printed paper; (3) minimal and nonvacuous hypotheses; (4) completeness and correctness of the written proof in `blueprint/Mxx_*.md` for a literal implementer, and that the named library lemmas exist;
(5) interfaces between modules agree, no duplicates; (6) candidates for NOTEBOOK.md: mistakes, gaps or imprecisions of the paper, with page and fix, and simplifications.
Lean: only `scripts/lbuild --file scratch/rvN_x.lean` from the root of the project (memory-capped, one at a time; never plain `lake`, never `lake update/clean/cache`). Numerical checks with python/mpmath are welcome (under a minute each).
Do not change any file except your report and `scratch/rvN_*`. Write `reviews/rvN_….md`: verdict per module; numbered findings (declaration, blocker/major/minor, reason, exact proposed fix). Do not commit.
Final message: verdicts, blockers and majors, one line each.
