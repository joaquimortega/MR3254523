# M06. Lower bound for the variance
File `RandomZeros/VarianceLower.lean`. Put `κ = |θ(z,w)|²`, `a = h` (later `Δψ`), `ρ` the radius of the current measure.

**Gap in the paper** (p. 756). The proof shows that the error terms are `o(∫(Δψ)²ρ_L²)` by comparing `Δψ(z)²ρ_L(z)²` with `Δψ(w)²ρ_L(w)²` pointwise; but `ρ_L(z)/ρ_L(w)` is not bounded uniformly in `L` for `z, w ∈ supp ψ`, so where `Δψ` is small and `ρ_L` is large the error can dominate. The following proof is complete.

* `integral_mul_corr_pow_nonneg`: `κⁿ = θⁿ \bar θⁿ`. `θ(z,w) = ⟪V z, V w⟫` with `V z = U z/‖U z‖` (M02). `κⁿ(z,w)` is a positive semidefinite kernel (Schur product: `Matrix.PosSemidef.hadamard`), continuous where the diagonal is positive. The integral against `h(z)h(w)` is a limit of Riemann sums; or directly
  `κⁿ = ∑_I G_I(z)conj G_I(w)` with `G_I(z) = ∏_{j≤n}V_{i_j}(z)·∏_{j≤n}conj V_{i'_j}(z)`, `I ∈ ℕ^{2n}`, so that `∬hhκⁿ = ∑_I|∫hG_I|² ≥ 0` (Fubini–Tonelli: `∑_I|G_I(z)G_I(w)| ≤ 1`). A probabilistic proof: `κⁿ` is the covariance of … is also possible. If `K(z,z) = 0` somewhere, `V z = 0` there; measurability is enough.
* `le_integral_mul_corr_pow`. `∬aaκⁿ = ∫a²Iₙ - ½∬(a(z)-a(w))²κⁿ`, `Iₙ(z) = ∫κ(z,w)ⁿdw` (finite by `integral_norm_corr_le`).
  Lower bound `Iₙ ≥ c'ρ(z)²/n`: `κ ≥ 1 - Cq²` for `q = q(z,w)`; on `q² ≤ 1/(2Cn)`, `κⁿ ≥ 1 - nCq² ≥ ½` (Bernoulli), area `πρ²/(2Cn)`.
  Far part `|z-w| ≥ ρ(z)/4`: `κ ≤ 1 - 1/(16C) =: q₀ < 1`, `(a(z)-a(w))² ≤ 2a(z)²+2a(w)²`, `κⁿ ≤ q₀^{n-1}|θ|`, and `∫|θ(z,w)|dw ≤ C'ρ(z)²`, `∫|θ(z,w)|dz ≤ C'ρ(w)²`: total `≤ (2C'/q₀)q₀ⁿ∫a²ρ²`.
  Near part `|z-w| < ρ(z)/4`: `(a(z)-a(w))² ≤ A(z)²|z-w|²`, `κⁿ ≤ (1-q²/C)ⁿ ≤ e^{-nq²/C}`, `∫|z-w|²e^{-n|z-w|²/(Cρ²)}dw = πC²ρ⁴/n²`.
* `abs_sub_sq_le_of_taylor`. By translation and dilation `z = 0`, `r = 1` (`h̃(x) = h(z+rx)`, `M̃ = Mr^k`): for `|w| < 1/4`, `(h(0)-h(w))² ≤ C|w|²(∫_{D(0,1/2)}h² + M²)`. `h = T + E`, `T` the Taylor polynomial of degree `k-1` at 0; `|E| ≤ C_kM`, `|∇E| ≤ C_kM` on the disc `D(0,1/2)`.
  On the finite-dimensional space of polynomials of degree `< k`, `sup_{D(0,1/4)}|∇T| ≤ C_k‖T‖_{L²(D(0,1/2))}`, and `‖T‖² ≤ 2∫h²+2C_kM²`. So `|h(0)-h(w)| ≤ |w|(sup|∇T|+sup|∇E|)`.
  Without Taylor polynomials in the plane: iterate a one-variable interpolation inequality on segments, or argue by compactness: if the inequality failed, there would be `h_j` with `‖∇h_j‖_{sup D(0,1/4)} = 1`, `∫h_j² + ‖D^kh_j‖² → 0`; the first is the recommended one.
* `massRadius_scaled_bounds`. `γ₀, A` from `measure_rhoBall_bounds Cd`. `ρ(z)` is bounded above and below on `closedBall 0 R` (continuous, positive). `1 = Lμ(D(z,ρ_L))`; with `s = ρ_L/ρ ≤ 1` (L ≥ 1): `A⁻¹s^{1/γ₀} ≤ 1/L ≤ As^{γ₀}`, so `(AL)^{-1/γ₀} ≤ s ≤ (A/L)^{γ₀}`. `γ = γ₀`, `γ' = 1/γ₀`: only on `Cd`.
* `le_variance_integral_zeroMeasure`. `a = Δψ`. If `a = 0` both sides are 0. Every term of `dilog(κ) = ∑κⁿ/n²` contributes `≥ 0` (sum and integral interchange: `∑∬|aa|κⁿ/n² < ∞`), so `∬aa dilog(κ) ≥ n⁻²∬aaκⁿ` for each `n ≥ 1`.
  Let `γ, γ'` be as above (depending on `Cd`), choose `k ≥ 1` with `2kγ + 2γ > 2γ'`, `M = sup|D^kψ-derivatives|` a bound for `‖D^k a‖`. `A(z)² := C_k ρ_L(z)^{-2}(ρ_L(z)^{-2}∫_{D(z,ρ_L(z)/2)}a² + M²ρ_L(z)^{2k})` for `z` in the ball `B` of radius `R₀+1` (`supp ψ ⊂ D(0,R₀)`, `ρ_L ≤ 1`), `0` outside.
  `∫A²ρ_L⁴ ≤ C_k∫∫_{|ζ-z|<ρ_L(z)/2}a(ζ)²dζdz + C_kM²∫_Bρ_L^{2k+2}`; since `ρ_L` is 1-Lipschitz, `|ζ-z| < ρ_L(z)/2` implies `ρ_L(z) ≤ 2ρ_L(ζ)`: the first integral is `≤ π∫a²ρ_L²`. The second is `≤ C(ψ,μ)L^{-γ(2k+2)}`.
  `∫a²ρ_L² ≥ c(ψ,μ)L^{-2γ'}`. So for `L ≥ L₀(n)` the second is `≤ ∫a²ρ_L²`, and `∬aaκⁿ ≥ (c'/n - C'q₀ⁿ - C'(πC_k+1)/n²)∫a²ρ_L²`. Choose `n = n(Cd,C,c,ε)` with the bracket `≥ c'/(2n)`.
