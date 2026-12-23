# M02. Systems that expand the Fock space
File `RandomZeros/System.lean`.

## Algebra (`u z := (uₙ(z))ₙ ∈ ℓ²`)
Work in `ℓ² = lp (fun _ : ℕ ↦ ℂ) 2`. For `z ∈ ℂ` let `U z ∈ ℓ²` be `n ↦ conj (uₙ(z))`; then `K(z,w) = ⟪U z, U w⟫` (Mathlib's inner product is conjugate linear in the first variable: `⟪x,y⟫ = ∑ conj(xₙ) yₙ`), and for `b ∈ ℓ²`,
`∑ bₙuₙ(z) = ⟪U z, b⟫`. It is worth having these two facts as lemmas. **Complete Lean proofs** by the referee rv2 of most of this section: `scratch/rv2_l2.lean` (and `conj_covKernel`, `corr_self` in `scratch/rv2_basic.lean`), based on `U_diff`: `U` (without the conjugation) is holomorphic with values in `ℓ²`.
* `summable_mul_conj`: `|ab| ≤ (|a|²+|b|²)/2`. `covKernel_self`, `conj_covKernel`: termwise. `norm_corr_le_one`: Cauchy–Schwarz (if one of the diagonal values is 0, `corr = 0`).
* `posSemidef_covKernel`, `posSemidef_corr`: `∑ᵢⱼ x̄ᵢ θ(zᵢ,zⱼ) xⱼ = ‖∑ⱼ xⱼ U(zⱼ)/‖U(zⱼ)‖ ‖²`: a Gram matrix (`Matrix.PosSemidef` for gram matrices is in Mathlib), with `K(z,w)/√(K(z,z)K(w,w)) = ⟪U z/‖U z‖, U w/‖U w‖⟫`.
* `HasKernelEstimates.isGAFSystem`: `∑_{n∈s}|uₙ|² ≤ K(z,z) ≤ C e^{2φ}`, `φ` bounded on compact sets.
* `IsGAFSystem.summable`: `summable_of_sum_le`. `continuous_covKernel`: `z ↦ U z ∈ ℓ²` is continuous. Proof: `K_w(z) = ∑ uₙ(z) conj uₙ(w)`; by Cauchy's estimate for the holomorphic `ℓ²`-valued partial sums, `‖U z - U z'‖ ≤ (M/r)|z-z'|`:
  for finite `s`, `(∑_{n∈s}|uₙ(z)-uₙ(z')|²)^{1/2} = sup_{‖b‖≤1}|∑_{n∈s} bₙ(uₙ(z)-uₙ(z'))|`, and `F = ∑_{n∈s} bₙuₙ` is entire with `|F| ≤ √M` on the disc of radius `R+1`, so it is `2√M`-Lipschitz on that of radius `R`.
* `differentiable_covKernel`: locally uniform limit of entire functions (`TendstoLocallyUniformlyOn.differentiableOn`): the tail `|∑_{n≥N} uₙ(z)conj uₙ(w)| ≤ √M (∑_{n≥N}|uₙ(w)|²)^{1/2}` uniformly on discs.
* `norm_sq_le_mul_one_sub_corr`: `⟪U w, b⟫ = 0`. If `U w = 0`, `corr = 0` and it is Cauchy–Schwarz. Otherwise let `V = U z - (⟪U w, U z⟫/‖U w‖²) U w`; `⟪U z, b⟫ = ⟪V, b⟫` and `‖V‖² = ‖U z‖² - |⟪U w,U z⟫|²/‖U w‖² = K(z,z)(1-|θ|²)` (if `K(z,z) = 0` both are 0).
* `exists_mul_one_sub_corr`: `b = V/‖V‖` (or `0` if `V = 0`).
* `laplacian_log_covKernel`. With `U' z = (conj uₙ'(z))`: `K(ζ,ζ) = ‖U ζ‖²`. For `g = log‖U‖²`, `Δg = 4∂∂̄g = 4(‖U‖²‖U'‖² - |⟪U,U'⟫|²)/‖U‖⁴ = 4 dist(U', ℂU)²/‖U‖²`. The map `z ↦ (uₙ(z))ₙ ∈ ℓ²` is the locally uniform limit of its partial sums (equicontinuous by Cauchy's estimate, pointwise convergent), hence holomorphic, and `K(ζ,ζ) = ‖U ζ‖²` is smooth; the formula is `laplacian_log_norm_sq` in `scratch/rv2_l2.lean`.
  (An earlier version derived the smoothness from bounded sums `∑|D^k uₙ|²` and `contDiff_tsum`; that is not enough.)

## Estimates
* `memFockSpace_tsum`: the partial sums `S_N` are Cauchy in `F²` (`fockNormSq_sum_le` for `s = Ico`), hence converge in `F²` to some `g` with `‖g‖² ≤ B∑|bₙ|²`; by `norm_sq_le_fockNormSq` they converge to `g` pointwise. Unconditional summability at `z`: the Cauchy criterion for finite sets with the same two estimates.
  Completeness of `F²`: `WeightedFock/BergmanSpace.lean` for the weight `χ`; or directly: locally uniform convergence and Fatou.
* `covKernel_self_bounds`. Upper: for finite `s` and `bₙ = conj uₙ(z)`, `F = ∑_{n∈s} bₙuₙ` has `F(z) = S := ∑_{n∈s}|uₙ(z)|²`, `S² ≤ C₀e^{2φ(z)}‖F‖² ≤ C₀e^{2φ(z)}B S`, so `S ≤ C₀Be^{2φ(z)}`. Lower: the peak function `P` at `z` (`appendix_peak` with `δ = M` of `memFockSpace_of_decay`) has
  `P(z) = 1`, `‖P‖² ≤ C e^{-2φ(z)}`; expand `P = ∑bₙuₙ`: `1 ≤ (∑|bₙ|²)K(z,z) ≤ BCe^{-2φ(z)}K(z,z)`.
* `one_sub_corr_bounds`. `K(z,z)(1-|θ|²) = max{|f(z)|² : f = ∑bₙuₙ, ∑|bₙ|² ≤ 1, f(w) = 0}` by the two extremal lemmas.
  Lower: `m = max(ρ(z), |z-w|)`, `f(ζ) = P(ζ)(ζ-w)/m`, `P` the peak at `z` with exponent `M+1`: `|ζ-w|/m ≤ 1 + |ζ-z|/ρ(z)`, so `f` satisfies `memFockSpace_of_decay` with `B = Ce^{-φ(z)}`; `f(w) = 0`, `|f(z)| = |z-w|/m = min(1, q(z,w))` when `q ≤ 1`, and `1` otherwise. So `min(1,q)² ≤ B C e^{-2φ(z)}·K(z,z)(1-|θ|²)`, and `K(z,z) ≤ Ce^{2φ(z)}`.
  Upper: if `q ≥ 1/2` trivial with `C ≥ 4`. If `q < 1/2`: `f ∈ F²`, `‖f‖² ≤ B`, `f(w) = 0`. By `lemma13_holomorphic` (K = 1) there is `H` holomorphic on `D^1(z)` with `|φ - φ(z) - Re H| ≤ A`. `g = f e^{-H}` satisfies `|g| ≤ C e^{φ(z)}` on `D^1(z)`(`norm_sq_le_fockNormSq`), `g(w) = 0`; the derivative of `g` on `D^{1/2}(z)` is
  `≤ 2Ce^{φ(z)}/ρ(z)` (Cauchy), so `|f(z)| = |g(z)| = |g(z)-g(w)| ≤ 2Ce^{φ(z)}q`. Divide by `K(z,z) ≥ C⁻¹e^{2φ(z)}`.
* `laplacian_log_covKernel_bounds`. By `laplacian_log_covKernel`. Upper: `f(z) = 0`, `|f'(z)| = |g'(z)| ≤ Ce^{φ(z)}/ρ(z)`. Lower: the function `f` of `appendix_claim` at `η = z` with `f(z) = 0`, `f'(z) = 1`, `|f| ≤ Ce^{φ-φ(z)}(ρ(z)²/ρ(ζ))(1+q)^{-M'}`; by `corollary3`, `ρ(z)/ρ(ζ) ≤ A(1+q)^γ`, so with `M' = M+γ`
  `‖f‖² ≤ Cρ(z)²e^{-2φ(z)}`, and `f = ∑bₙuₙ` with `∑|bₙ|² ≤ BCρ(z)²e^{-2φ(z)}`; normalize. The derivative of the sum: `f'(z) = ∑bₙuₙ'(z)` (locally uniform convergence).
* `le_norm_covKernel`: `|θ|² ≥ 1 - Cr² ≥ 1/2` for `w ∈ D^r(z)`, `r² = 1/(2C)`; multiply by `√(K(z,z)K(w,w)) ≥ C⁻¹e^{φ(z)+φ(w)}`.
