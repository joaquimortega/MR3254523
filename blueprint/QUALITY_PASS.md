# Quality pass (Tau Ceti filters)

2026-12-23, by six agents that had not written the proofs, one for each group of modules, and a last step by the coordinator for the lemmas shared between groups. The instructions are in `GUIDE_quality.md`. The definitions and the statements of the main theorems were not edited.

## Mechanical checks on the final tree
* `lake build RandomZeros`: no warning with the Mathlib standard linter set; no `set_option`, `nolint`, `sorry`, `native_decide` in `RandomZeros/`.
* `#lint in RandomZeros`: 0 errors in 640 declarations with 14 linters.
* `scripts/long_proofs.py`: no proof has more than 100 lines, no file more than 1500.
* Axioms, constants of the challenge file and comparator: see README.md.

## Q1–Q6
* **Q1, library duplicates: changed.** Lemmas of Mathlib, Tau Ceti and AnalysisToolkit replace hand proofs: discreteness of zeros, `∫Δψ = 0`, Schur powers of positive semidefinite matrices, square root of a positive semidefinite matrix, sums over coverings of bounded multiplicity, volumes and integrability on balls, mean value of `Re H`, Cauchy–Schwarz, the Lévy–Ottaviani inequality.
  The search was by name and keyword; `exact?` was not used systematically.
* **Q2, project duplicates: changed.** One copy of: positivity of `K(z,z)`, symmetry, continuity and integrability of the correlation (`Correlation.lean`), the splitting of a quadratic form, facts on the standard complex Gaussian (`GAF/Law`), positivity of the covariance matrix of a pair, integrals in the Fock space (`Kernel/Basic`). Left: two private lemmas on `∫·dσ` (`Kernel/Basic`, `PowerWeights/Norms`).
* **Q3, hypotheses and imports: changed.** Unused hypotheses, `have`s and arguments removed. Three auxiliary statements lost a hypothesis that their proofs did not use (`integral_ae_eq_condExp`, `le_integral_mul_corr_pow`, `abs_deriv_charFun_add_le`). Some direct imports that are redundant by transitivity remain.
* **Q4, proofs: changed.** The proofs with more than 100 lines (38, up to 200 lines) are split into lemmas with a meaning.
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included. The module docstrings describe the final proofs and the deviations from the paper.
* **Q6, candidates for a common library**: below.

The folders `WeightedFock/` and `MarcoMassanedaOrtega/` are copies of finished projects and were not edited.

## Candidates for the library
(p) marks private lemmas. That they are missing from Mathlib, Tau Ceti and AnalysisToolkit was only checked by name and keyword.

| Name | File | Statement |
|---|---|---|
| `integral_Ioi_rpow_mul_exp_neg_le`, `rpow_div_Gamma_le`, `tsum_rpow_div_Gamma_le` | `PowerWeights/Gamma` | `∫_X^∞ u^s e^{-u} ≤ 2^{s+1}e^{-X/2}Γ(s+1)`; `x^s ≤ e^x Γ(s+1)`; `∑ x^{βn}/Γ(βn+1) ≤ C e^{2x}` |
| `Gamma_le_integral_Ioi_one` | `PowerWeights/Gamma` | `Γ(s+1) ≤ (1+e²)∫_1^∞ u^s e^{-u}` for `s ≥ 0` |
| `map_mul_volume` (p), `lintegral_comp_mul` (p) | `PowerWeights/Scaling` | image of Lebesgue measure on `ℂ` under `z ↦ cz` |
| `ae_cauchySeq_sum_of_lintegral_norm_sq_le` (p) | `GAF/Law` | independent variables whose blocks beyond `m` have second moment `≤ τ m → 0` have almost surely Cauchy partial sums (values in a normed space) |
| `lintegral_norm_sq_sum` (p) | `GAF/Law` | `E‖∑ aₙcₙ‖² = ∑‖cₙ‖²` for independent standard complex Gaussian `aₙ` |
| `countable_setOf_double_zero` (p) | `GAF/Zeros` | for entire `g`, `v`, only countably many `y` give `g+yv` a double zero outside the zeros of `v` |
| `integral_frul` (p), `integral_log_mul_log_of_laplace` (p) | `LogCovariance` | Frullani's formula for `log r`; the covariance of `log R`, `log S` from the Laplace transforms |
| `memLp_log_norm_stdComplexGaussian`, `integral_log_norm_stdComplexGaussian` | `LogCovariance` | `log|ζ|` is in every `Lᵖ`, with mean `-γ/2` |
| `laplacian_log_norm_sq`, `dz_inner`, `dbar_inner` | `System/Hilbert` | `Δ log‖A‖² = 4(‖A‖²‖A'‖² - |⟨A,A'⟩|²)/‖A‖⁴` for a holomorphic Hilbert space valued `A` |
| `extremal_le`, `extremal_exists` | `System/Hilbert` | `max |⟨c,x⟩|²` over `‖c‖ ≤ 1`, `c ⟂ a` |
| `differentiable_kernelVec`, `hasDerivAt_tsum_mul` | `System/Vector` | if `∑|uₙ|²` is locally bounded and `uₙ` entire, `z ↦ (uₙ(z))` is a holomorphic map into `ℓ²` |
| `IsFrame.exists_operators` | `Frames/Tools` | inverse of the frame operator, the two expansions and the `ℓ²` bounds, for a frame of a Hilbert space |
| `tsum_exp_phiDist_le`, `tsum_exp_phiDist_tail_le`, `exists_separated_covering` | `Frames` | sums of `e^{-d_μ^ε}` over separated sequences; separated coverings by discs of mass one |
| `integral_prod_nonneg_of_sum_nonneg` (p) | `VarianceLower/Positivity` | a bounded kernel with `∑∑ f(tᵢ,tⱼ) ≥ 0` for finite families has `∬ f dν dν ≥ 0`, `ν` a probability |
| `pi_mul_norm_le_integral_abs_apply_exp` | `VarianceLower/Taylor` | `π‖L‖ ≤ ∫_{-π}^{π}|L(e^{it})|dt` for a real linear form `L` on `ℂ` |
| `abs_sub_sq_le_of_taylor` | `VarianceLower/Taylor` | `(h(z)-h(w))² ≤ C|z-w|²r⁻²(r⁻²∫_{D(z,r/2)}h² + M²r^{2k})` for `|z-w| < r/4` and `‖Dᵏh‖ ≤ M` |
| `contDiff_laplacian`, `laplacian_ne_zero` (p) | `VarianceLower`, `Normality` | the Laplacian of a smooth function is smooth; it is not zero for a nonzero function with compact support |
| `massRadius_scaled_bounds`, `massRadius_scaled_of_isLocallyFlat` | `VarianceLower/Radius`, `Normality` | the radius of mass one of `Lμ` |
| `exists_finset_cover`, `exists_measure_ball_le` | `LargeDeviations/Basic` | a disc of radius `R` is covered by at most `(8R/r+5)²` discs of radius `r`; small discs have small mass for a doubling measure |
| `integrableOn_circleAverage`, `setIntegral_le_sum_of_subset` | `LargeDeviations/Basic` | circle averages of an integrable function are integrable; `∫_A F ≤ ∑∫_{Bᵢ}F` if `A ⊆ ⋃Bᵢ` |
| `lintegral_le_of_le_laverage` (p), `ofReal_exp_integral_le` (p) | `LargeDeviations/Maximum` | mean of a random average; Jensen's inequality for `exp` and a finite measure |
| `measure_lt_norm_sub_le` (p), `measure_forall_notMem_inter_biInter` (p) | `HoleFrames/CoefficientTail`, `/Events` | tail of a shifted complex Gaussian; independence of the events with indices outside and inside a set |
| `map_add_prod_gaussian`, `indepFun_zero_succ_gaussian`, `exists_mul_conjTranspose_eq` | `CLT/Gaussian` | sums of independent proper complex Gaussian vectors; independence for a block diagonal covariance; a positive semidefinite matrix is `L Lᴴ` |
| `integral_ae_eq_condExp` | `CLT/CondExp` | an integral of functions measurable for a σ-algebra `𝒢` is almost surely measurable for `𝒢` |
| `integral_mul_norm_pow_nonneg` | `CLT/Positivity` | `∬|Ξ|^{2n}Θ(t)Θ(s) ≥ 0` for a positive semidefinite kernel `Ξ` |
| `variance_integral_of_bound` | `CLT/CharFun` | the variance of `∫G(·,t)dν(t)` is the double integral of the covariances |
| `norm_charFun_sub_le`, `norm_sub_exp_neg_sq_le` | `CLT/Limit` | `|φ_X(x) - φ_Y(x)| ≤ |x| E|X-Y|`; from `ψ' + xψ = O(a|x| + bx²)`, `ψ(0) = 1` to `ψ ≈ e^{-x²/2}` |
| `tendstoInDistribution_integral_log` | `CLT` | central limit theorem of Sodin and Tsirelson for `∫log|F|Θdν`, `F` a normalized complex Gaussian process |
| `covariance_log_norm` | `LogCovariance` | `Cov(log|ξ|, log|η|) = ¼Li₂(|θ|²)` for a normalized complex Gaussian pair with correlation `θ` |
