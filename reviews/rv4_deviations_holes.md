# rv4: `LargeDeviations`, `HoleFrames`, M08, M09

**Verdict.** M08: statements correct, proofs correct; minor edits. M09: statements correct, proofs correct; minor edits. No blocker, no major.
All 18 declarations (12 + 6) are true as written, and the seven theorems of `Main` follow from them.

How it was checked: by hand against the PDF (§§1, 5, 6, 7) and against the signatures of the vendored and library lemmas. Nothing numerical was run. Two assemblies were compiled
(no errors; they rest on the `sorry`s of the modules):
* `scratch/rv4_main.lean`: `theorem1_5b` and `theorem1_8`, complete, from `measure_abs_integral_zeroMeasure_sub_gt_le` and `measure_abs_zeroMeasure_sub_gt_le`.
* `scratch/rv4_hole.lean`: the assembly of `theorem1_9a` from the lemmas of `HoleFrames`, up to the final numerical estimate of `½(c(η/4M)²/(n+1))ⁿ`.

`corollary1_6a`, `corollary1_6b`, `theorem1_2b` and `theorem1_9b` were checked by hand only.

## Verdict per declaration

| Declaration | Statement | Written proof |
|---|---|---|
| `log_norm_le_average` | true | ok (F1) |
| `average_weight_le` | true | ok (F2) |
| `integral_abs_log_sub_weight_le` | true | ok |
| `measure_exists_large_le` | true, every system | ok (F3) |
| `measure_exists_gt_le` | true, every system | ok (F4) |
| `measure_forall_norm_le_le` | true, also for `ι` empty | ok (F5) |
| `exists_almost_independent_points` | true | right after the "use instead"; incomplete on `N` (F6) |
| `measure_forall_le_le` | true | ok |
| `measure_integral_abs_log_gt_le` | true, also `R ≤ 0` | ok |
| `measure_abs_integral_zeroMeasure_sub_gt_le` | true | ok |
| `exists_smooth_approx` | true, also `U = ∅` | wrong library name (F7) |
| `measure_abs_zeroMeasure_sub_gt_le` | true, also `U = ∅` | ok |
| `exists_nonvanishing` | true, also `R < 0` | ok (F8) |
| `le_stdComplexGaussian_closedBall` | true (vacuous for `B < 0`) | ok |
| `le_measure_forall_ne_zero` | true, constants exact | ok (F9) |
| `tsum_measure_far_le` | true | ok |
| `tsum_far_le` | true, `β = β(Cd)` | ok |
| `tsum_far_le_of_hasFastDecay` | true | gap for `C₀ ≤ -2`; overlap not justified (F10, F11) |
| Main `theorem1_5b`, `corollary1_6b`, `theorem1_8`, `theorem1_2b` | follow | ok (F12) |
| Main `corollary1_6a` | follows | use the second route only (F13) |
| Main `theorem1_9a`, `theorem1_9b` | follow | ok, details missing (F14) |

## The points to verify independently

**(i) Upper bound of Lemma 5.2 for every system: correct.** Independent derivation. Let `z ∈ D^1(z₀)`.
1. `ρ` is 1-Lipschitz, so `D^1(z) ⊂ D^3(z₀)`. `lemma19a_pow` (`p = 2`, `f` entire a.s.) gives `|f(z)|²e^{-2φ(z)} ≤ C₁Y`, `Y = ∫_{D^3(z₀)}|f|²e^{-2φ}dσ`.
2. `m = σ(D^3(z₀))` lies between two constants of `Cd` (`sigma_rhoBall_bounds`). `|f(w)|²e^{-2φ(w)} = X_w²K(w,w)e^{-2φ(w)} ≤ CX_w²`, `X_w² ~ Exp(1)`, `E e^{X_w²/2} = 2`.
3. Jensen on `σ/m`, Fubini and `λ = 1/(2mC)` give `E e^{λY} ≤ 2`, so `P(C₁Y > t²) ≤ 2e^{-λt²/C₁}`.

Only the diagonal bound `K(w,w) ≤ Ce^{2φ(w)}` and entirety are used: no decay, no property of the individual `uₙ`. With `t = e^{δL}` and at most `C(1+L^{2γ'})` discs, the union bound is doubly exponentially small.
Why the authors missed it: in Lemma 6.1 they apply Lemma 6.2 on a *fixed* disc, where `φ_L` oscillates by `≃ L`, and this gives only `e^{CL}`. At the scale `ρ_L` the oscillation of `φ_L`, up to a harmonic function, is `O(1)`.
Consistency: for `φ = |z|²/2` and the monomial basis, the resulting estimate (`e^{-cL²}` with `L = R²`, i.e. `e^{-cR⁴}`) is the known theorem of Sodin and Tsirelson for the Gaussian entire function.
The lower bound of Lemma 5.2 uses only the decay of `θ`, which bases have. Hence Theorem 1.5 (b), Corollary 1.6 (b) and Theorem 1.8 hold for bases, and §6 is not needed. Theorem 1.8 does not need `U` bounded.

**(ii)** Mean over the disc: `(πs²)⁻¹∫_Dφ - φ(ζ) = ∫_D g(|z-ζ|)dμ`, `g(t) = (2π)⁻¹(log(s/t) - ½(1-t²/s²))`, recomputed; for `φ = |z|²` both sides are `s²/2`. `lemma5a` then gives `C = C(Cd)`.
The second lemma: `|v| = 2v⁺ - v`, total `πs²(3A + Cμ(B))`. The zeros of `g` (`log 0 = 0`) are a null set.

**(iii)** Gershgorin gives eigenvalues `≥ ½`, `det S ≥ 2^{-N}`; density `≤ (2/π)^N`, volume `(πη²)^N`, product `(2η²)^N`. The Tau Ceti density (`properComplexGaussianMeasure_eq_withDensity`) is `exp(-…)/(π^N det)` for product Lebesgue measure on `ι → ℂ`: same normalization.

**(iv)** With `|z-w| ≥ R₁max(ρ_L(z),ρ_L(w))`: `D(z₀,r/2) ⊂ ⋃_{z∈S}D_L^{R₂}(z)`, `R₂ = AR₁^{1+γ}`, so `#S ≥ Lμ(D(z₀,r/2))/C(R₂)`. `R₂` and `C(R₂)` do not depend on `L`. Correct.

**(v)** Correct. `L₀ = max(1,δ₀)` is enough: `N = ⌈L/δ₀⌉ ≤ 2L/δ₀`, so `δ = L/N ∈ [δ₀/2,δ₀]`. `Lμ = N·(δμ)` gives `ρ_L ≥ (AN)^{-1/γ₀}ρ_{δμ}` everywhere, so `‖k_δ^N‖² ≤ C₂^{2N}(AN)^{2/γ₀}C ≤ e^{C₃L}`.

**(vi)** Correct. `s = η/(4M√(N+1)) ≤ 1` gives `cs² = c(η/4M)²/(N+1)`, exactly the base in the statement; on `E₁∩E₂` the error is `≤ sM√N + η/2 < ¾η`; `P(E₁) ≥ ½`, and `E₁`, `E₂` are independent.

**(vii)** Correct. `β = max(0, 1/(δε) - γ)`, with `δ` (`lemma2_6_far`), `ε` (`norm_normalizedKernel_le`), `γ` (`massRadius_scaled_bounds`) all chosen from `Cd` before the weight. `τ = 2 + bβ`, `b = 1/γ₀(Cd)` from `measure_rhoBall_bounds`. In `tsum_far_le` only `C₁`, `L₀` depend on `φ, μ, N, R, C₀`, and in `theorem1_9a` only `C`, `L₀` on `Cs`, `U`.

**(viii)** Correct with the weak definition (`R` depending on `z₀`): only `z₀ = 0` is used, and the radius `R'` does not depend on `L`. The kernel argument that is integrated is the second one, as in the definition; `|K(z,ζ)| = |K(ζ,z)|` is needed for `lemma19a_pow`. See F10, F11.

## Findings
There is no blocker and no major finding.

**F1 (minor), `log_norm_le_average`.** Name the lemmas: `AnalysisToolkit` `sum_log_div_norm_add_le_circleAverage` with `Z = ∅` (or Mathlib `AnalyticOnNhd.circleAverage_log_norm`) and `setIntegral_ball_eq_intervalIntegral_circleAverage` (`Complex/Polar.lean`).

**F2 (minor), `average_weight_le`.** M08 offers three routes, and the file `Weights/Averages.lean` treats kernels given by an `IsRadialProfile`, not directly the mean over a disc. Fix: keep one route. Use `lemma13_decomposition` with `K = 2s/ρ(ζ)`, which is pointwise, so there is no a.e. problem at `ζ`:
`φ(w) - φ(ζ) = Re H(w) + p(w) - p(ζ)`, `p(w) ≤ (2π)⁻¹log(4s)μ(D(ζ,2s))`, the mean of `Re H` over `D(ζ,s)` is `Re H(ζ) = 0`, and `lemma5a` with radius `2s` bounds `(2π)⁻¹∫log(4s/|ζ-η|)dμ`; then doubling.

**F3 (minor), `measure_exists_large_le`, `exists_almost_independent_points`, and all lemmas with `C c ε` quantified before the system.** The constants are arbitrary reals when the lemma chooses `c'`, `L₀`. Fix: say at the start of M08 "`by_cases 1 ≤ C ∧ 0 < c ∧ 0 < ε`; otherwise `HasKernelEstimates` is false and any constants work". In `measure_exists_large_le`: write `R = 3`, and cite `lemma19a_pow`, not `lemma19a` (which has `eLpNorm`).

**F4 (minor), `measure_exists_gt_le`.** Say that the centres `z_j` are taken in `closedBall 0 R` (where the lower bound for `ρ_L` holds), that the discs have the common radius `C⁻¹L^{-γ'}`, and that `L₀ ≥ 1` (needed by `massRadius_scaled_bounds`).

**F5 (minor), `measure_forall_norm_le_le`.** Name `properComplexGaussianMeasure_eq_withDensity` and `properComplexGaussianPDFReal_of_posDef`.

**F6 (minor), `exists_almost_independent_points`.** The text first gives a condition that does not work, and then "use instead". It also takes `R₁` from the tail lemma with `N = 1` and later says that the count is an absolute `N(Cd)`; `N` has to be fixed before `R₁`. Fix: delete the first attempt and write:
"Let `A` be the constant of `corollary3`, `R` that of `tsum_exp_phiDist_tail_le` for `N = 1`, `k = 0`, `η = 1/(2C)`, and `R₁ = max(R, 2A)`. `S` is a maximal subset of `D(z₀,r/2)` with `|z-w| ≥ R₁max(ρ_L(z),ρ_L(w))`. Then `HasBoundedCount (scaled L μ) S 1`: if `z ≠ w` were in `D^1(ζ)`, then `|z-w| < 2ρ(ζ) ≤ 2Aρ(z) ≤ R₁ρ(z)`."
`R₁ ≥ 2` also gives the disjointness of the discs `D_L^1(z)`, which the text claims for `R₁ ≥ 1`.

**F7 (minor), `exists_smooth_approx`.** `exists_smooth_zero_one_of_isClosed` does not exist in this Mathlib; the name is `exists_contMDiffMap_zero_one_of_isClosed`. `exists_contDiff_tsupport_subset` is for one point only. Simplest: apply the first with `(s,t) = (Uᶜ, K)` and `(Vᶜ, closure U)`; the supports are compact because `U`, `V` are bounded, and "support in `U`" is not needed.

**F8 (minor), `exists_nonvanishing`.** It cites Proposition 2.9, which is a theorem of `Main`. Fix: cite `existsUnique_isFockKernel'`, `exists_isFockBasis'`, `IsFockBasis.isFockExpansion`, `IsFockBasis.covKernel_eq`, `covKernel_self_bounds` and `le_norm_covKernel` with `B = 1`, and `norm_normalizedKernel_le`. Replace "`L₀ = 2δ₀`-ish" by `L₀ = max(1, δ₀)`, `δ₀ = (2μ(D(0,s)))⁻¹`, `s = |R|/r₀ + 1`.

**F9 (minor), `le_measure_forall_ne_zero`.** `iIndepFun.indepFun_finset` does not apply, since `Sᶜ` is infinite. Keep only `indep_iSup_of_disjoint`, after replacing `a` by the measurable version of `IsGaussianSeq.exists_measurable`.

**F10 (minor), `tsum_far_le_of_hasFastDecay`.** `HasFastDecay` requires a positive constant, but `2C₀+4 ≤ 0` for `C₀ ≤ -2`, which the statement allows. Fix: first replace `C₀` by `max C₀ 0` (the right-hand side decreases). The radius `r` must also be positive: `r = |R|/ρ(0) + 1`.

**F11 (minor), the same lemma.** The overlap of the discs `D_L^1(pₙ)` and the inequality `ρ_L(p) ≤ |p|/2` are left open among several alternatives. Fix: use `lemma19a_pow` with the radius `s = min(1/A, 1/4)`, `A` from `corollary3`. Then `w ∈ D^s(p)` implies `p ∈ D^1(w)`, so the overlap is `≤ N`; and `sρ_L(p) ≤ (ρ_L(0)+|p|)/4 ≤ |p|/2` as soon as `ρ_L(0) ≤ 1 ≤ |p|`. So `C₁ = max(1, 2R'ρ(0))` is enough, and `massRadius_comparison` is not needed.

**F12 (minor), "In Main", `theorem1_8`.** Name the lemma for "all but countably many `r`": Mathlib `exists_null_frontier_thickening` with `s = {z₁}` and `thickening_singleton`. See `scratch/rv4_main.lean`.

**F13 (minor), "In Main", `corollary1_6a`.** The first route ("plus uniform integrability") is not proved anywhere. Delete it; the route with `ψ₁`, `ψ₂` and Theorem 1.2 (a) is complete, with `aemeasurable_zeroMeasure` for the integrability of `n(U)`.

**F14 (minor), "In Main", `theorem1_9a`, `theorem1_9b`.** Add: (1) `tsum_measure_far_le` is applied with `r = C₁`, and `n ∉ S` implies `|pₙ| ≥ C₁L^β ≥ C₁`; (2) `encard_mem_ball_le` needs `ρ_L(0) ≤ C₁L^β`, true for `L` large;
(3) in the last estimate bound `log(#S+1) ≤ CL`, not `log(#S+1) ≤ #S`, which would spoil the exponent (it would give more than `2` in (b)).

**F15 (minor), interface.** `IsDoublingWeight.const_mul` returns the measure `ENNReal.ofReal L • μ`, not `scaled L μ`. They are defeq, but `linarith` and `rw` fail on the mixture (this happened in `scratch/rv4_hole.lean`). Fix: add `IsDoublingWeight.scaled` (and the same for `IsDoublingWith`) once, in `Kernel/Basic`, or state the type with `have … : IsDoublingWeight _ (scaled L μ)`.

## For NOTEBOOK.md
* p. 767 (start of §6): the exact analogue of Lemma 5.2 for bases, which the authors say they cannot prove, is true; proof in (i). §6 can be omitted, and Theorem 1.5 (b), Corollary 1.6 hold for bases.
* p. 775, proof of Theorem 1.9 (b): the integral must be `∫|K_L(z,ζ)|²e^{-2φ_L(ζ)}dm(ζ)/ρ_L(ζ)²`; the square is missing and the measure is printed in the variable `z`.
* p. 772: "we can always find a disc contained in `U`" is right for upper bounds; for the lower bounds of Theorem 1.9 the disc must contain `U` (already in `ANALYSIS.md`).
* p. 773: the factor `C^{2N}` is missing in the estimate of `‖k_δ^N‖²`; harmless (already in M09).
