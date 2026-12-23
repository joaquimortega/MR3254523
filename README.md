# Formalization of Buckley, Massaneda and Ortega-Cerdà, *Inhomogeneous random zero sets* (2014)

A Lean 4 / Mathlib formalization of

> J. Buckley, X. Massaneda, J. Ortega-Cerdà, *Inhomogeneous random zero sets*, Indiana Univ. Math. J. **63** (2014), 739–781. MR3254523.

Page numbers are those of the journal. The formalization was directed by one of the authors.

Let `μ` be a doubling measure in the plane and `φ` a subharmonic function with `Δφ = μ`. The paper studies the zeros of the random entire functions `∑ aₙ uₙ`, with `aₙ` independent standard complex Gaussian variables and `(uₙ)` an orthonormal basis of the Fock space of the weight `Lφ`,
or a frame of normalized reproducing kernels of this space. As `L → ∞` the zeros, divided by `L`, approach `μ/2π`. The theorems give the mean and the variance of the smooth linear statistics, large deviations, asymptotic normality, and the probability that a given open set has no zeros.

## What is proved

All the main theorems of the paper (some of them corrected, see below), with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**. The results that the paper quotes and uses are proved too: the estimates of the Bergman kernel for a doubling weight, the existence of sampling sequences,
the Edelman–Kostlan formula, the covariance of `log|ξ|` and `log|η|` for Gaussian variables, and the case used here of the central limit theorem of Sodin and Tsirelson.

Not included: the remarks of the introduction that are not used in the theorems, that is, the precise asymptotics of the hole probability for `|z|²/2` and `|z|^α/2` quoted from Nishry (pp. 745–746), the examples `|Re z|^α + |Im z|^β` and polynomials (p. 740), the polynomial decay in `L` of the variance for a general `μ` (remark after Theorem 1.3), an explicit value of the exponent `τ` of Theorem 1.9, and Theorem 2.11, which is not used.

| Paper | Lean (namespace `RandomZeros`) | Proof |
|---|---|---|
| The Fock space, its kernel and its bases | `existsUnique_isFockKernel`, `exists_isFockBasis`, `isFockKernel_covKernel` | `Kernel/`, `Frames.lean` |
| Proposition 2.9: estimates of the Bergman kernel | `proposition2_9` | `Kernel/`, `System.lean` |
| Propositions 2.12, 2.13, and Remark 1 after them: frames | `proposition2_12`, `proposition2_13`, `exists_isSamplingWith` | `Frames.lean`, `System.lean` |
| The random functions: convergence, covariance, simple zeros | `ae_gaf_entire`, `integral_gaf_mul_conj` | `GAF/` |
| Theorem 1.2, Theorem 1.5 (a): mean, almost sure convergence | `theorem1_2a`, `theorem1_2b` | `MeanVariance.lean`, `LogCovariance.lean` |
| Theorem 1.3, and the remark after it for locally flat measures: variance | `theorem1_3_upper`, `theorem1_3_lower`, `variance_of_isLocallyFlat` | `MeanVariance.lean`, `VarianceLower.lean`, `VarianceLower/` |
| Theorem 1.5 (b), Corollary 1.6 and the remark after it: large deviations | `theorem1_5b`, `corollary1_6a`, `corollary1_6b`, `ae_tendsto_zeroMeasure` | `LargeDeviations.lean`, `LargeDeviations/` |
| Theorem 1.7: asymptotic normality | `theorem1_7` | `Normality.lean`, `CLT.lean` |
| Theorem 4.1, corrected | `tendstoInDistribution_integral_log` | `CLT.lean`, `CLT/` |
| Theorem 1.8, Theorem 1.9: hole probability | `theorem1_8`, `theorem1_9a`, `theorem1_9b` | `LargeDeviations.lean`, `HoleFrames.lean` |
| Appendix A: the weights `\|z\|^α/2` | `isDoublingWeight_rpow_div_two`, `hasFastDecay_rpow`, `isFockBasis_rpow` | `PowerWeights.lean`, `PowerWeights/` |

The statements, except Theorem 4.1, are in [`RandomZeros/Main.lean`](RandomZeros/Main.lean) and the definitions in [`RandomZeros/Defs.lean`](RandomZeros/Defs.lean).

## Statements

- The theorems hold for both constructions, bases and frames (`IsFockSystem`), except Theorem 1.9, which is about frames. In particular the large deviations of Theorem 1.5 (b) and Corollary 1.6 are proved for bases too; the paper leaves this open and has a separate argument for Theorem 1.8 (NOTEBOOK E1).
- **Corollary 1.6 needs `μ(∂U) = 0`** (NOTEBOOK A1), and Theorem 1.5 (b) needs `∫ψ dμ ≠ 0` (A2).
- **Theorem 4.1 is false as printed**; the condition on the kernel must be that of Sodin and Tsirelson (A3). Theorem 1.7 is not affected.
- **The lower bound of Theorem 1.3** is for `L ≥ L₀(φ, ψ)`, and its proof is new: the one in the paper is complete only for locally flat measures (A9, B1).
- In Definition 2.14 `R` may depend on the centre `z₀` (A4): Theorem 1.9 (b) is stronger with this weaker condition, and the Appendix proves it.
- The sampling constants of the frames must be uniform in `L` (A8).
- The probability space is arbitrary, and in Theorem 1.2 (b) so is the relation between the random functions of different `L`.

## Repository

| Path | Content |
|---|---|
| `RandomZeros/` | the formalization |
| `WeightedFock/`, `MarcoMassanedaOrtega/` | files copied from the formalizations of MR2538941 and MR2006561, see `VENDORED*.md` there |
| `RandomZerosChallenge.lean`, `RandomZerosSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and proof documents, and the report of the quality pass (`QUALITY_PASS.md`) |
| `reviews/` | independent reviews of the definitions, statements and proof documents, and of the final state |
| `NOTEBOOK.md` | errors, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build RandomZeros`: no `sorry`, no warning with the Mathlib standard linter set. `#lint`: 0 errors in 640 declarations.
- The 25 theorems of `RandomZeros/Main.lean` and the corrected Theorem 4.1 use only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 25 theorems of `Main.lean` ([`comparator/last_run.log`](comparator/last_run.log)): their statements are those of [`RandomZerosChallenge.lean`](RandomZerosChallenge.lean), which imports only Mathlib, and the kernel accepts the proofs. The corrected Theorem 4.1 is not in this list.
- The definitions, the statements and the proof documents were reviewed by four independent agents before the implementation, and the statements, the notebook and the corrected paper by a fifth one at the end ([`reviews/`](reviews)).

## Building

Lean `v4.37.0-rc2`; Mathlib and [Tau Ceti](https://github.com/TauCetiProject/TauCeti) come through AnalysisToolkit `v0.3.0`, a private library of the same author.

```sh
lake exe cache get
lake build RandomZeros
```
