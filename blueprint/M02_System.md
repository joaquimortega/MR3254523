# M02. Systems that expand the Fock space
File `RandomZeros/System.lean`.

## Algebra (`u z := (uₙ(z))ₙ ∈ ℓ²`)
Work in `ℓ² = lp (fun _ : ℕ ↦ ℂ) 2`. For `z ∈ ℂ` let `U z ∈ ℓ²` be `n ↦ conj (uₙ(z))`; then `K(z,w) = ⟪U z, U w⟫` (Mathlib's inner product is conjugate linear in the first variable: `⟪x,y⟫ = ∑ conj(xₙ) yₙ`), and for `b ∈ ℓ²`,
`∑ bₙuₙ(z) = ⟪U z, b⟫`. It is worth having these two facts as private lemmas.
* `summable_mul_conj`: `|ab| ≤ (|a|²+|b|²)/2`. `covKernel_self`, `conj_covKernel`: termwise. `norm_corr_le_one`: Cauchy–Schwarz (if one of the diagonal values is 0, `corr = 0`).
* `posSemidef_corr`: `∑ᵢⱼ x̄ᵢ θ(zᵢ,zⱼ) xⱼ = ‖∑ⱼ xⱼ U(zⱼ)/‖U(zⱼ)‖ ‖²`: a Gram matrix (`Matrix.PosSemidef` for gram matrices is in Mathlib), with `K(z,w)/√(K(z,z)K(w,w)) = ⟪U z/‖U z‖, U w/‖U w‖⟫`.
* `HasKernelEstimates.isGAFSystem`: `∑_{n∈s}|uₙ|² ≤ K(z,z) ≤ C e^{2φ}`, `φ` bounded on compact sets.
* `IsGAFSystem.summable`: `summable_of_sum_le`. `continuous_covKernel`: `z ↦ U z ∈ ℓ²` is continuous. Proof: `K_w(z) = ∑ uₙ(z) conj uₙ(w)`; by Cauchy's estimate for the holomorphic `ℓ²`-valued partial sums, `‖U z - U z'‖ ≤ (M/r)|z-z'|`:
  for finite `s`, `(∑_{n∈s}|uₙ(z)-uₙ(z')|²)^{1/2} = sup_{‖b‖≤1}|∑_{n∈s} bₙ(uₙ(z)-uₙ(z'))|`, and `F = ∑_{n∈s} bₙuₙ` is entire with `|F| ≤ √M` on the disc of radius `R+1`, so it is `2√M`-Lipschitz on that of radius `R`.
* `differentiable_covKernel`: locally uniform limit of entire functions (`TendstoLocallyUniformlyOn.differentiableOn`): the tail `|∑_{n≥N} uₙ(z)conj uₙ(w)| ≤ √M (∑_{n≥N}|uₙ(w)|²)^{1/2}` uniformly on discs.
* `norm_sq_le_mul_one_sub_corr`: `⟪U w, b⟫ = 0`. If `U w = 0`, `corr = 0` and it is Cauchy–Schwarz. Otherwise let `V = U z - (⟪U w, U z⟫/‖U w‖²) U w`; `⟪U z, b⟫ = ⟪V, b⟫` and `‖V‖² = ‖U z‖² - |⟪U w,U z⟫|²/‖U w‖² = K(z,z)(1-|θ|²)` (if `K(z,z) = 0` both are 0).
* `exists_mul_one_sub_corr`: `b = V/‖V‖` (or `0` if `V = 0`).
* `laplacian_log_covKernel`. With `U' z = (conj uₙ'(z))`: `K(ζ,ζ) = ‖U ζ‖²`. For `g = log‖U‖²`, `Δg = 4∂∂̄g = 4(‖U‖²‖U'‖² - |⟪U,U'⟫|²)/‖U‖⁴ = 4 dist(U', ℂU)²/‖U‖²`. To avoid derivatives in `ℓ²`: fix `z`, put `V₁ = U z/‖U z‖`, `V₂` the normalized component of `U' z`
  orthogonal to `U z` (0 if it vanishes). `h₁ = ⟪V̄…⟫`: `K(ζ,ζ) = |F₁(ζ)|² + |F₂(ζ)|² + T(ζ)` where `Fᵢ(ζ) = ⟪U ζ, Vᵢ⟫` are entire and `T(ζ) = ‖(1-Π)U ζ‖² ≤ C|ζ-z|⁴`, because `(1-Π)U` vanishes to second order at `z`.
  `F₁(z) = ‖U z‖ ≠ 0`, `F₂(z) = 0`. `T` is smooth (it is `K - |F₁|²-|F₂|²`, and `K(ζ,ζ)` is smooth as the restriction to the diagonal of a function analytic in `(ζ, w̄)`), so its derivatives of order ≤ 3 vanish at `z`, and
  `Δ log K(z) = Δ log(|F₁|²+|F₂|²)(z) = Δ log|F₁|² + Δ log(1+|F₂/F₁|²) = 0 + 4|F₂'(z)|²/|F₁(z)|²` . `|F₂'(z)|² = dist(U', ℂU)² = max{|⟪U',b⟫|² : ⟪U,b⟫=0, ‖b‖≤1}`.
  Any other proof is welcome, e.g. termwise differentiation: `∑|uₙ'|²` and `∑|uₙ''|²` are also bounded on compact sets by Cauchy's estimates.
  Smoothness of `K(ζ,ζ)`: `HasFPowerSeries` or `contDiff_tsum`-type lemmas, with `∑_n |D^k uₙ|²` bounded on compact sets. The Laplacian in Mathlib is `Laplacian.laplacian`; the library has Wirtinger calculus (`ddbar`, `dz`), and `MR2754834/FockHankel/Preliminaries.lean` treats a similar comparison.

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
