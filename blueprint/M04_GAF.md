# M04. Gaussian analytic functions
Files `RandomZeros/GAF/{Law,Zeros}.lean`. Tau Ceti: `Probability/Distributions/Gaussian/ProperComplex/{Basic,Affine,Continuity,PDF,Moments,Modulus,Product,Transforms}` (namespace `TauCeti.Probability`), `Probability/IndependentSeries/{LevyOttaviani,PartialSum,TwoSeries}`.

## Law
* `stdComplexGaussian_eq`: `properComplexGaussianScalar_eq_withDensity`.
* `isProbabilityMeasure`: `ha.iIndepFun.isProbabilityMeasure`, or the law is a probability measure.
* `exists_measurable`: `a' n = (ha.hasLaw n).aemeasurable.mk`; `iIndepFun.congr`, `HasLaw.congr`, `ae_all_iff`.
* `ae_tendstoLocallyUniformly_gaf`. It is enough to show, for each `R ∈ ℕ`, that a.s. the partial sums `S_N(z) = ∑_{n<N}aₙuₙ(z)` are uniformly Cauchy on `closedBall 0 R`; then they converge locally uniformly, the limit is `limUnder` pointwise.
  Mean value: for `g` entire and `|z| ≤ R`, `|g(z)|² ≤ π⁻¹∫_{D(0,R+1)}|g|²dm`. So with `X_{m,n} = sup_{|z|≤R}|S_n-S_m|`, `E X_{m,n}² ≤ π⁻¹∫_{D(0,R+1)}∑_{m≤j<n}|u_j|² dm ≤ τ_m := π⁻¹∫_{D(0,R+1)}∑_{j≥m}|u_j|²dm → 0` (dominated convergence, bound `M`).
  Maximal inequality: `iIndepFun.mul_measureReal_exists_two_mul_lt_norm_partialSum_le` (Ottaviani) for the independent variables `X_j = a_j • u_j` in the Banach space `C(closedBall 0 R, ℂ)` (measurable: `a_j` times a fixed vector; the space is separable), shifted by `m`:
  if `τ_m ≤ s²/2`, `P(∃k∈[m,n], ‖S_k-S_m‖ > 2s) ≤ 2P(‖S_n-S_m‖ > s) ≤ 2τ_m/s²`. Let `n → ∞`. Hence `P(sup_{k≥m}‖S_k-S_m‖ > 2s) → 0` as `m → ∞` for every `s`, which gives the Cauchy property a.s.
  (A martingale proof with values in the Hilbert space `L²(D(0,R+1))` is also fine.)
* `ae_differentiable_gaf`: `TendstoLocallyUniformlyOn.differentiableOn`.
* `exists_measurable_gaf`: with `a'` measurable, `F ω z = limUnder` of `S_N` where the limit exists and `0` elsewhere: the set where a sequence of jointly measurable functions converges is measurable; simpler: `StronglyMeasurable.limUnder` gives the measurability of `limUnder` directly, without definition by cases.
* `hasLaw_gaf`. `S_N(z_i) = ∑_{n<N}uₙ(z_i)aₙ`: law of `(aₙ)_{n<N}` is `Measure.pi`, `map_mulVec_pi_properComplexGaussianScalar` gives `properComplexGaussianMeasure 0 (L Lᴴ)`, `(LLᴴ)ᵢⱼ = ∑_{n<N}uₙ(zᵢ)conj uₙ(zⱼ) → K(zᵢ,zⱼ)`. `continuous_properComplexGaussianMeasure` gives weak convergence of the laws;
  a.s. convergence implies convergence in distribution, and the limit law is unique.
* `hasLaw_normGaf`: `ProbabilityTheory.HasLaw.affine_properComplexGaussianMeasure` with the diagonal matrix. If `K(zᵢ,zᵢ) = 0` both sides are 0 (`x/0 = 0`). `hasLaw_normGaf_apply`: `ι = Unit`, `corr_self`.

## Zeros, deterministic
`f` entire, `f ≠ 0`. The zeros are isolated (`AnalyticOnNhd.eqOn_zero_or_eventually_ne_zero…`), the order at each point is finite; in a compact set there are finitely many. `zeroMeasure f S = ∑' z, ord·1_S(z)` for measurable `S` (`Measure.sum_apply`), and for any `S` monotone in `S ⊂ closedBall`.
* `zeroMeasure_eq_zero_iff`: a sum of nonnegative terms vanishes iff all do; `analyticOrderNatAt f z = 0 ↔ f z ≠ 0`.
* `integral_zeroMeasure`: `supp ψ ⊂ D = D(0,R)`. Factor `f(z) = ∏_j(z-z_j)^{m_j} g(z)`, the product over the zeros in `closedBall 0 (R+1)`, `g` entire and zero-free on that ball. `log|f| = ∑m_j log|z-z_j| + log|g|` off the zeros; `∫Δψ log|z-a| = 2πψ(a)`: library, `integral_log_norm_sub_mul_laplacian`;
  `log|g|` is harmonic near `supp ψ`, so `∫Δψ log|g| = 0` (library: weak harmonicity, Green). `locallyIntegrable_log_norm`: the same factorization, or `MeromorphicOn`/`circleIntegrable_log_norm`; look for Jensen's formula in the library (`AnalysisToolkit/Complex/…`), which already has such a factorization, and in `MR4929479`.

## Zeros, random
* `ae_gaf_ne_zero`: law of `f̂(z)` has a density. 
* `ae_integral_zeroMeasure_gaf`: `log|f| = log|f̂| + ½ log K(z,z)` where `f(z) ≠ 0` (a.e. `z`); `integral_zeroMeasure`; both terms integrable on `supp ψ` (`log K(z,z)` is continuous).
* `aemeasurable_integral_zeroMeasure`: from the previous formula, `exists_measurable_gaf` and `Measurable.integral_prod` (`StronglyMeasurable.integral_prod_right`).
* `aemeasurable_zeroMeasure`: `1_U = sup_k ψ_k` with `ψ_k` smooth, compactly supported, increasing (`exists_contDiff_tsupport_subset` on an exhaustion of `U`, or `ψ_k` = any smooth functions with `0≤ψ_k≤1_U`, `ψ_k = 1` on `K_k`, `K_k ↑ U`, then `lim ψ_k = 1_U`); a.s. `zeroMeasure f U = lim ofReal ∫ψ_k dn` (dominated convergence, `zeroMeasure f U < ∞`).
* `ae_deriv_ne_zero`. Replace `a` by a measurable version. For each `n` the zeros with `uₙ(z) ≠ 0`; for every `z` some `uₙ(z) ≠ 0` since `K(z,z) > 0`; so it is enough that for each `n` a.s. there is no `z` with `uₙ(z) ≠ 0`, `f(z) = f'(z) = 0`.
  `f = f₀ + aₙuₙ`, `f₀ = ∑_{m≠n}a_m u_m` is a function of `(a_m)_{m≠n}`, independent of `aₙ`. Let `W = f₀'uₙ - f₀uₙ'` (entire). At such a `z`: `f₀ = -aₙuₙ`, `f₀' = -aₙuₙ'`, so `W(z) = 0` and `aₙ = -f₀(z)/uₙ(z)`.
  Case `W ≢ 0`: its zeros form a countable set, so `aₙ` belongs to a countable set determined by `f₀`: probability 0 by independence and Fubini (the law of `aₙ` has no atoms).
  Case `W ≡ 0`: `(f₀/uₙ)' = 0` where `uₙ ≠ 0`, so `f₀ = c uₙ` with `c = f₀(z₁)/uₙ(z₁)` for a fixed `z₁` with `uₙ(z₁) ≠ 0`; then `aₙ = -c`, probability 0 again. (Only `K(z,z) > 0` is used. On `W ≡ 0`, `f₀ = c uₙ` near `z₁` and then everywhere by the identity theorem.)
  Independence of `aₙ` and `(a_m)_{m≠n}`: `iIndepFun.indepFun_set`-type lemmas. Measurability for Fubini: condition on `f₀`: the law of (coefficients `x = (a_m)_{m≠n}`, `y = aₙ`) is a product `P₀ × γ`. Let `F(x,y,z) = f₀(x,z)+y uₙ(z)`, `K_{j,k} = closedBall 0 j ∩ {|uₙ| ≥ 1/k}` (compact).
  `E = {(x,y) : ∃ z, uₙ(z) ≠ 0 ∧ F = 0 ∧ F' = 0} = ⋃_{j,k}{inf_{z∈K_{j,k}}(|F|+|F'|) = 0}`, and the infimum over a compact set of a function continuous in `z` is an infimum over a countable dense subset, so `E` is measurable. `(P₀×γ)(E) = ∫γ(E_x)dP₀(x) = 0`.

## Implementation notes
* The maximal inequality is Tau Ceti's Lévy–Ottaviani inequality (`IndependentSeries/LevyOttaviani`).
* SIMPLIFICATION: `Δ log|f| = 2π∑δ_a` is `AnalysisToolkit.isWeakLogModulus_log_norm`; no factorization of `f`.
* SIMPLIFICATION, `ae_deriv_ne_zero`: the measurable set that contains the bad pairs is described by the values on a countable dense set.
* `aemeasurable_zeroMeasure`: the cutoffs are `smoothTransition (k·φ)`, `φ` smooth with support exactly `U`.
