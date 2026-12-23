# Checking the main results with comparator

[comparator](https://github.com/leanprover/comparator) (`lake comparator`) checks for every theorem of `config.json` that it is stated in `RandomZerosSolution` exactly as in `RandomZerosChallenge`, with the same definitions, that it uses no axioms beyond `propext`, `Quot.sound` and
`Classical.choice`, and that the Lean kernel accepts it.

| File | Role |
|---|---|
| `../RandomZerosChallenge.lean` | **The self-contained file with the main results**: imports only `Mathlib`, contains the definitions and the 25 statements with `sorry`. Generated. |
| `../RandomZerosSolution.lean` | Imports the project. |
| `challenge.json` | Input of the generator. |
| `config.json`, `last_run.log` | Configuration (generated) and log of the last run. |

```sh
python3 scripts/make_challenge.py comparator/challenge.json
lake build RandomZerosChallenge RandomZerosSolution
scripts/check_constants.sh
scripts/run_comparator.sh
```

The third command is a quick comparison of the constants of the two files. The last one runs all the theorems together. `scripts/KernelProfile.lean` finds the proofs that are expensive for the kernel.
`lake comparator` needs `bubblewrap`; the wrapper `scripts/bwrap-pkgs` is only needed when `.lake/packages` has symbolic links to directories outside the project.
