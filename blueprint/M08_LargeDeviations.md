# M08. Large deviations
File `RandomZeros/LargeDeviations.lean`. Theorem 1.5 (b), Corollary 1.6 (b), Theorem 1.8.

**Degenerate constants.** In every lemma `C c ε` are arbitrary reals quantified before the system. Start with `by_cases h : 1 ≤ C ∧ 0 < c ∧ 0 < ε`; if it fails, `HasKernelEstimates` is false and any constants work. (The same in M05–M07.)

## Potential
* `log_norm_le_average`: Jensen on each circle `|z-ζ| = t` (library `sum_log_div_norm_add_le_circleAverage` with `Z = ∅`, or Mathlib `AnalyticOnNhd.circleAverage_log_norm`), then `setIntegral_ball_eq_intervalIntegral_circleAverage` (`AnalysisToolkit/Complex/Polar`), `∫_0^s 2t dt = s²`. Integrability: `locallyIntegrable_log_norm`.
* `average_weight_le`: `lemma13_decomposition` with `z = ζ`, `K = 2s/ρ(ζ)`: `φ(w) - φ(ζ) = Re H(w) + p(w) - p(ζ)` on `D(ζ,2s)`, `H(ζ) = 0`, `p = localPotential`. `p(w) ≤ (2π)⁻¹log(4s)μ(D(ζ,2s))`, the mean of `Re H` over `D(ζ,s)` is 0, and `lemma5a` with radius `2s` bounds `(2π)⁻¹∫_{D(ζ,2s)}log(4s/|ζ-η|)dμ(η) ≤ Cμ(D(ζ,2s)) ≤ C Cd μ(D(ζ,s))`.
* `integral_abs_log_sub_weight_le`: `v = log|g| - φ`, `B = D(ζ,s)`. `|v| = 2v⁺ - v`, `v⁺ ≤ A`, mean of `v` `≥ log|g(ζ)| - φ(ζ) - Cμ(B) ≥ -A - Cμ(B)`. So `∫_B|v| ≤ πs²(3A + Cμ(B))`.

## The maximum
* `measure_exists_large_le`. For `z ∈ D^1(z₀)`, `|f(z)|²e^{-2φ(z)} ≤ C∫_{D^1(z)}|f|²e^{-2φ}dσ ≤ C Y`, `Y = ∫_{D^{R}(z₀)}|f|²e^{-2φ}dσ`, `R = 3` (`lemma19a_pow`, `p = 2`; `ρ` is 1-Lipschitz). `m = σ(D^R(z₀)) ≤ C`. `|f(w)|²e^{-2φ(w)} = X_w²·K(w,w)e^{-2φ(w)} ≤ C X_w²`, `X_w = |f̂(w)|`, `X_w² ~ Exp(1)`, `E e^{X_w²/2} = 2`.
  Jensen: `E exp(λY) ≤ m⁻¹∫E exp(λm|f(w)|²e^{-2φ(w)})dσ(w) ≤ 2` for `λ = 1/(2mC)`; markov: `P(CY > t²) ≤ 2e^{-λt²/C}`. For `m` use its bounds from above and below (`sigma_rhoBall_bounds`) so that `λ` depends only on the constants.
* `measure_exists_gt_le`: `closedBall 0 R` is covered by at most `C(1+L^{2γ'})` discs `D(z_j, ρ_L(z_j))`, since `ρ_L ≥ C⁻¹L^{-γ'}` (`massRadius_scaled_bounds`, so take `L₀ ≥ 1`; the centres are in `closedBall 0 R` and the discs have the common radius `C⁻¹L^{-γ'}`; a grid or a maximal separated set). Union bound: `C(1+L^{2γ'})·2exp(-c'e^{2δL}) ≤ e^{-L²}` for `L` large.
* `measure_forall_norm_le_le`: Gershgorin (`eigenvalue_mem_ball`): the eigenvalues of `S` are `≥ ½`; so `S` is positive definite, `det S ≥ 2^{-N}`. The density of the law is `π^{-N}(det S)⁻¹exp(-…) ≤ (2/π)^N`; the volume of the polydisc is `(πη²)^N`. (`properComplexGaussianMeasure_eq_withDensity`, `properComplexGaussianPDFReal_of_posDef`.)
* `exists_almost_independent_points`. Let `A` be the constant of `corollary3` (`r = 1`), `R` that of `tsum_exp_phiDist_tail_le` for `N = 1`, `k = 0`, `η = 1/(2C)`, and `R₁ = max(R, 2A)`. `S` is a maximal subset of `D(z₀,r/2)` with `|z-w| ≥ R₁max(ρ_L(z),ρ_L(w))` for `z ≠ w`. Then `S` has bounded count with `N = 1`: if `z ≠ w` were in `D_L^1(ζ)`, then
  `|z-w| < 2ρ_L(ζ) ≤ 2Aρ_L(z) ≤ R₁ρ_L(z)`. Finite: the discs `D_L^1(z)`, `z ∈ S`, are disjoint (`R₁ ≥ 2`), have `μ_L`-mass 1 and lie in `D(z₀,r)` (`ρ_L ≤ r/2` there for `L` large).
  Count: if `w ∈ D(z₀,r/2)`, by maximality there is `z ∈ S` with `|z-w| < R₁ρ_L(z)` or `|z-w| < R₁ρ_L(w)`; in the second case `ρ_L(w) ≤ AR₁^{γ}ρ_L(z)` (`corollary3`). So `D(z₀,r/2) ⊂ ⋃_{z∈S}D_L^{R₂}(z)`, `R₂ = AR₁^{1+γ}`, and `Lμ(D(z₀,r/2)) ≤ #S·C(R₂)`; `R₂`, `C(R₂)` do not depend on `L`.
  `∑_{w∈S∖z}|θ(z,w)| ≤ C∑_{w∈S, |w-z|≥R₁ρ_L(z)}e^{-cd_L(z,w)^ε} ≤ ½`.
* `measure_forall_le_le`: `|f(z)| ≤ e^{Lφ(z)-δL}` gives `|f̂(z)| ≤ √C e^{-δL}`. With `S` as above, `#S ≥ c'L`: `P ≤ (2Ce^{-2δL})^{#S} ≤ e^{-δL·c'L}` when `2Ce^{-δL} ≤ 1`.
* `measure_integral_abs_log_gt_le`. Fix `s ∈ (0,1]` and `A' > 0` small. Cover `D(0,R)` by discs `D(z_j,s)`, `j ≤ J ≤ C(R+1)²/s²`, `z_j ∈ D(0,R)`. Outside an event of probability `≤ J e^{-c_sL²} + e^{-L²}`: for each `j` there is `ζ_j ∈ D(z_j,s)` with `|f(ζ_j)| > e^{Lφ(ζ_j)-A'L}`, and `|f| ≤ e^{Lφ+A'L}` on `D(0,R+3)`.
  `integral_abs_log_sub_weight_le` for `(φ_L, μ_L)`, the disc `D(ζ_j,2s) ⊃ D(z_j,s)`, `A = A'L`: `∫ ≤ Cs²L(A' + μ(D(z_j,3s)))`. Sum: `≤ C(R+1)²L(A' + sup_jμ(D(z_j,3s)))`. `μ(D(z,3s)) → 0` uniformly for `|z| ≤ R` as `s → 0` (`measure_rhoBall_bounds`). Choose `s`, `A'`.
  The final probability `J e^{-cL²}+e^{-L²} ≤ e^{-c'L²}` for `L` large.
* `measure_abs_integral_zeroMeasure_sub_gt_le`: a.s. `linStat - (2π)⁻¹∫ψdμ = (2πL)⁻¹∫Δψ(log|f| - Lφ)`, so `|…| ≤ (2πL)⁻¹‖Δψ‖_∞∫_{D(0,R)}|log|f|-Lφ|`.
* `exists_smooth_approx`: `K ⊂ U` compact with `μ(U∖K) < δ`, `ψ₁ = 1` on `K`, support in `U`; `V ⊃ closure U` open bounded with `μ(V∖closure U) < δ` (outer regularity), `ψ₂ = 1` on `closure U`, support in `V`; `μ(closure U) = μ(U)`. (Mathlib `exists_contMDiffMap_zero_one_of_isClosed` with `(s,t) = (Uᶜ, K)` and `(Vᶜ, closure U)`; the supports are compact because `U`, `V` are bounded.)
* `measure_abs_zeroMeasure_sub_gt_le`: `L⁻¹∫ψ₁dn ≤ L⁻¹n(U) ≤ L⁻¹∫ψ₂dn`, with `δ/2` for the approximation and `δ/2` for the deviations.

## In Main
* `theorem1_5b`: divide by `(2π)⁻¹∫ψdμ`. `corollary1_6b`: `μ(U) > 0`. `theorem1_8`: `U ⊃ D(z₁,r)`; choose `r` with `μ(∂D(z₁,r)) = 0` (Mathlib `exists_null_frontier_thickening` with `s = {z₁}`, `thickening_singleton`; see `scratch/rv4_main.lean`); no zeros in `U` implies `n(D(z₁,r)) = 0`, a deviation of size `(2π)⁻¹μ(D) > δ`.
* `corollary1_6a`: as in the paper, with `ψ₁`, `ψ₂` of `exists_smooth_approx` and Theorem 1.2 (a); integrability of `n(U)` from `aemeasurable_zeroMeasure` and `0 ≤ n(U) ≤ ∫ψ₂dn`.
* `theorem1_2b`: `∑_L Var(n(ψ,L)) < ∞`: `L^{-2}∫(Δψ)²ρ_L² ≤ CL^{-2}` (`ρ_L ≤ ρ`), and the means converge by (a); `∑E(n(ψ,L)-En(ψ,L))² < ∞` implies `n(ψ,L)-En(ψ,L) → 0` a.s. (monotone convergence).

## Implementation notes
The written proofs were followed; no statement was changed. All 12 declarations are proved.
* Files: `LargeDeviations/Basic` (polar coordinates, grid covering, sums of tails, small discs), `LargeDeviations/Maximum` (`maximum_tail`, the proof of `measure_exists_large_le`),
  `LargeDeviations/Points` (`almost_independent_points`), and `LargeDeviations`.
* `log_norm_le_average`: `∫_D F = ∫₀ˢ 2πr (circle average of F) dr`; the integrability of the circle average comes from Fubini in polar coordinates. The same formula gives the mean value property of `Re H` in `average_weight_le`.
* `average_weight_le`: the bound of `p(w) - p(ζ)` also uses that a doubling measure has no atoms (`η ≠ w`, `η ≠ ζ` a.e.).
* Coverings are square grids, with at most `(8R/r + 5)²` discs. The maximal separated set is one of maximal cardinality.
* `ρ_L ≤ r/2` (`exists_almost_independent_points`) and the lower bound of `ρ` used for `μ(D(z,3s)) → 0` come from `massRadius_scaled_bounds` (the second with `L = 1`).
