# M08. Large deviations
File `RandomZeros/LargeDeviations.lean`. Theorem 1.5 (b), Corollary 1.6 (b), Theorem 1.8.

## Potential
* `log_norm_le_average`: Jensen's inequality on each circle `|z-ζ| = t` (`log|g(ζ)| ≤ circleAverage (log|g|) ζ t`, Mathlib Jensen formula), then polar coordinates (library), `∫_0^s 2t dt = s²`. Integrability: `locallyIntegrable_log_norm`.
* `average_weight_le`: Riesz decomposition on `B = D(ζ,2s)`… simplest: the test-function identity. Let `v(z) = (2π)⁻¹log⁺(s/|z-ζ|)`-type potential: for the mean over the disc, `(πs²)⁻¹∫_{D(ζ,s)}φ - φ(ζ) = ∫_{D(ζ,s)}g(|z-ζ|)dμ(z)` with `g(t) = (2π)⁻¹(log(s/t) - ½(1-t²/s²)) ≤ (2π)⁻¹log(2s/t)`; it follows from the library
  (`Weights/Averages.lean`, or circle means of a subharmonic weight: `circleAverage φ ζ t - φ(ζ) = (2π)⁻¹∫log⁺(t/|z-ζ|)dμ`), or from `lemma13_decomposition`/`IsSubharmonicWeight.exists_harmonicOnNhd_sub_ae_eq` on `D(ζ,2s)`: `φ = H + (2π)⁻¹∫log(|z-w|/4s)dμ(w)`, where the potential is `≤ 0`, so the mean of `φ` is `≤ H(ζ)`, and `H(ζ) - φ(ζ) = (2π)⁻¹∫_{D(ζ,2s)}log(4s/|ζ-w|)dμ ≤ Cμ(D(ζ,2s)) ≤ C Cd μ(D(ζ,s))`
  by `lemma5a` (the decomposition holds a.e.; at the point `ζ` use the continuity of the potential, `MMO.localPotential`). 
* `integral_abs_log_sub_weight_le`: `v = log|g| - φ`, `B = D(ζ,s)`. `|v| = 2v⁺ - v`, `v⁺ ≤ A`, mean of `v` `≥ log|g(ζ)| - φ(ζ) - Cμ(B) ≥ -A - Cμ(B)`. So `∫_B|v| ≤ πs²(3A + Cμ(B))`.

## The maximum
* `measure_exists_large_le`. For `z ∈ D^1(z₀)`, `|f(z)|²e^{-2φ(z)} ≤ C∫_{D^1(z)}|f|²e^{-2φ}dσ ≤ C Y`, `Y = ∫_{D^{R}(z₀)}|f|²e^{-2φ}dσ`, `R = R(Cd)` (`lemma19a`, `p = 2`). `m = σ(D^R(z₀)) ≤ C`. `|f(w)|²e^{-2φ(w)} = X_w²·K(w,w)e^{-2φ(w)} ≤ C X_w²`, `X_w = |f̂(w)|`, `X_w² ~ Exp(1)`, `E e^{X_w²/2} = 2`.
  Jensen: `E exp(λY) ≤ m⁻¹∫E exp(λm|f(w)|²e^{-2φ(w)})dσ(w) ≤ 2` for `λ = 1/(2mC)`; markov: `P(CY > t²) ≤ 2e^{-λt²/C}`. For `m` use its bounds from above and below (`sigma_rhoBall_bounds`) so that `λ` depends only on the constants.
* `measure_exists_gt_le`: `closedBall 0 R` is covered by at most `C(1+L^{2γ'})` discs `D(z_j, ρ_L(z_j))`, since `ρ_L ≥ C⁻¹L^{-γ'}` (`massRadius_scaled_bounds`; a grid). Union bound: `C(1+L^{2γ'})·2exp(-c'e^{2δL}) ≤ e^{-L²}` for `L` large.
* `measure_forall_norm_le_le`: Gershgorin (`eigenvalue_mem_ball`): the eigenvalues of `S` are `≥ ½`; so `S` is positive definite, `det S ≥ 2^{-N}`. The density of the law is `π^{-N}(det S)⁻¹exp(-…) ≤ (2/π)^N`; the volume of the polydisc is `(πη²)^N`.
* `exists_almost_independent_points`. `R₁` from `tsum_exp_phiDist_tail_le` with `N = 1`…: Let `R₁ ≥ 1` be large. `S` = maximal subset of `D(z₀,r/2)` with `|z-w| ≥ R₁(ρ_L(z)+ρ_L(w))` for `z ≠ w`. Finite, because the discs `D_L^{1}(z)`, `z ∈ S`, are disjoint and have `μ_L`-mass 1 in `D(z₀,r)` (if `ρ_L ≤ r/2` there).
  Count: every `w ∈ D(z₀,r/2)` satisfies `|z-w| < R₁(ρ_L(z)+ρ_L(w))` for some `z ∈ S`. With `ρ_L(w) ≤ ρ_L(z)+|z-w|` this does not bound `|z-w|` when `R₁ ≥ 1`. **Use instead** the condition `|z-w| ≥ R₁max(ρ_L(z),ρ_L(w))`; if it fails for `w` and `z ∈ S`, then `|z-w| < R₁ρ_L(z)` or `|z-w| < R₁ρ_L(w)`, and in the second case `ρ_L(w) ≤ AR₁^{γ}ρ_L(z)` (`corollary3`); so
  `D(z₀,r/2) ⊂ ⋃_{z∈S}D_L^{R₂}(z)`, `R₂ = AR₁^{1+γ}`, and `Lμ(D(z₀,r/2)) ≤ #S·C(R₂)`. The points `S` have bounded count with an absolute `N(Cd)`; `∑_{w∈S∖z}|θ(z,w)| ≤ C∑_{w∈S, |w-z|≥R₁ρ_L(z)}e^{-cd_L(z,w)^ε} ≤ ½` by `tsum_exp_phiDist_tail_le` with `η = 1/(2C)`.
* `measure_forall_le_le`: `|f(z)| ≤ e^{Lφ(z)-δL}` gives `|f̂(z)| ≤ √C e^{-δL}`. With `S` as above, `#S ≥ c'L`: `P ≤ (2Ce^{-2δL})^{#S} ≤ e^{-δL·c'L}` when `2Ce^{-δL} ≤ 1`.
* `measure_integral_abs_log_gt_le`. Fix `s ∈ (0,1]` and `A' > 0` small. Cover `D(0,R)` by discs `D(z_j,s)`, `j ≤ J ≤ C(R+1)²/s²`, `z_j ∈ D(0,R)`. Outside an event of probability `≤ J e^{-c_sL²} + e^{-L²}`: for each `j` there is `ζ_j ∈ D(z_j,s)` with `|f(ζ_j)| > e^{Lφ(ζ_j)-A'L}`, and `|f| ≤ e^{Lφ+A'L}` on `D(0,R+3)`.
  `integral_abs_log_sub_weight_le` for `(φ_L, μ_L)`, the disc `D(ζ_j,2s) ⊃ D(z_j,s)`, `A = A'L`: `∫ ≤ Cs²L(A' + μ(D(z_j,3s)))`. Sum: `≤ C(R+1)²L(A' + sup_jμ(D(z_j,3s)))`. `μ(D(z,3s)) → 0` uniformly for `|z| ≤ R` as `s → 0` (`measure_rhoBall_bounds`). Choose `s`, `A'`.
  The final probability `J e^{-cL²}+e^{-L²} ≤ e^{-c'L²}` for `L` large.
* `measure_abs_integral_zeroMeasure_sub_gt_le`: a.s. `linStat - (2π)⁻¹∫ψdμ = (2πL)⁻¹∫Δψ(log|f| - Lφ)`, so `|…| ≤ (2πL)⁻¹‖Δψ‖_∞∫_{D(0,R)}|log|f|-Lφ|`.
* `exists_smooth_approx`: `K ⊂ U` compact with `μ(U∖K) < δ`, `ψ₁ = 1` on `K`, support in `U`; `V ⊃ closure U` open bounded with `μ(V∖closure U) < δ` (outer regularity), `ψ₂ = 1` on `closure U`, support in `V`; `μ(closure U) = μ(U)`. (`exists_contDiff_tsupport_subset`/`exists_smooth_zero_one_of_isClosed`.)
* `measure_abs_zeroMeasure_sub_gt_le`: `L⁻¹∫ψ₁dn ≤ L⁻¹n(U) ≤ L⁻¹∫ψ₂dn`, with `δ/2` for the approximation and `δ/2` for the deviations.

## In Main
* `theorem1_5b`: divide by `(2π)⁻¹∫ψdμ`. `corollary1_6b`: `μ(U) > 0`. `theorem1_8`: `U ⊃ D(z₁,r)`; choose `r` with `μ(∂D(z₁,r)) = 0` (all but countably many `r`); no zeros in `U` implies `n(D(z₁,r)) = 0`, a deviation of size `(2π)⁻¹μ(D) > δ`.
* `corollary1_6a`: `measure_abs_zeroMeasure_sub_gt_le` plus uniform integrability, or directly with `ψ₁`, `ψ₂` and Theorem 1.2 (a) (as in the paper); integrability of `n(U)` from `0 ≤ n(U) ≤ ∫ψ₂dn`.
* `theorem1_2b`: `∑_L Var(n(ψ,L)) < ∞`: `L^{-2}∫(Δψ)²ρ_L² ≤ CL^{-2}` (`ρ_L ≤ ρ`), and the means converge by (a); `∑E(n(ψ,L)-En(ψ,L))² < ∞` implies `n(ψ,L)-En(ψ,L) → 0` a.s. (monotone convergence).
