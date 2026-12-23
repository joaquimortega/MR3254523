# M05. Covariance of logarithms, mean and variance
Files `RandomZeros/{LogCovariance,MeanVariance}.lean`.

## LogCovariance
* `dilog_bounds`: `t ≤ ∑ t^{n+1}/(n+1)² ≤ t ∑1/(n+1)² = tπ²/6 ≤ 2t` (`hasSum_zeta_two`).
* `memLp_log_norm`: `|log s|^p ≤ C_p(s^{-1}+s)` for `s > 0`; `∫|z|^{-1}e^{-|z|²}dm < ∞` (`integral_norm_rpow_properComplexGaussianScalar` for `r = ±1`).
* `integral_log_norm`: `|z|² ~ Exp(1)`, `E log|z| = ½∫₀^∞ log r e^{-r}dr = -γ/2`. Mathlib: `Real.eulerMascheroniConstant` and the derivative of `Γ` at 1 (`Real.hasDerivAt_Gamma_one`), with differentiation under the integral; or `E|z|^s = Γ(1+s/2)` and differentiate at `s = 0`.
* `covariance_log_norm`. Let `t = |θ|²`.
  1. `t = 1`: `Y = \barθ X` a.s. (variance of `Y-\barθX` is 0), so `Cov = Var log|X| = ζ(2)/4`. `t = 0`: independence. Both also follow from the general formula by continuity: `G(t)` below is continuous on `[0,1]`, but it is simpler to treat `t<1` directly and get `t = 1` from the variance (step 4).
  2. `0 < t < 1`: `(ξ,η) = (ξ, \barθξ + √(1-t)ζ)`, `ζ` standard independent of `ξ` (the law of `(ξ,ζ)` is a product; `map_affine…`). Let `R = |ξ|²`, `S = |ζ|²`, independent `Exp(1)`.
     For fixed `ξ` and `|ζ|`, the argument of `ζ` is uniform: `(2π)⁻¹∫log|A + Be^{iα}|dα = log max(|A|,|B|)` (Mathlib: `circleAverage_log_norm_sub_const_eq_posLog`, for the unit circle; scale). Hence `E[log|η| | ξ] = ½E_S log max(tR, (1-t)S)`.
  3. `Cov(log|ξ|,log|η|) = ¼Cov(log R, log max(tR,(1-t)S)) = ¼Cov(log R, log max(R, cS))`, `c = (1-t)/t`. For `r > 0`: `E_S log max(r,cS) = log r + ∫_0^∞ P(cS > re^x)dx = log r + ∫_0^∞ e^{-(r/c)e^x}dx`.
     `E[log R e^{-sR}] - E log R·E e^{-sR} = (-γ-log(1+s))/(1+s) + γ/(1+s) = -log(1+s)/(1+s)` (scaling `R → R/(1+s)`).
     So `4Cov = Var(log R) - ∫_0^∞ log(1+e^x/c)/(1+e^x/c)dx`; with `v = 1/(1+e^x/c)`, `dx = -dv/(v(1-v))`, `v` from `1/(1+1/c) = c/(1+c) = 1-t` to `0`: the integral is `∫_0^{1-t} (-log v)/(1-v) dv`.
  4. `Var(log R) = Γ''(1)-Γ'(1)² = π²/6`. Without second derivatives of `Γ`: both sides of `4Cov(t) = Var(log R) - ∫_0^{1-t}(-log v)/(1-v)dv` tend to a limit as `t → 0+`: `Cov(t) → 0`? This needs continuity of the covariance at `θ = 0`, which follows from step 2 by dominated convergence. Then `Var(log R) = ∫_0^1(-log v)/(1-v)dv`.
     Then `4Cov = ∫_{1-t}^1(-log v)/(1-v)dv = ∫_0^t -log(1-s)/s ds = ∑tⁿ/n²` (power series of `log(1-s)`, `Real.hasSum_pow_div_log_of_abs_lt_one`, termwise integration of nonnegative terms). At `t = 1` this gives `Var(log R) = π²/6`, i.e. the case `t = 1` of the statement.
  Another way for the whole lemma, if shorter in Lean: expand `log|x|²` in Laguerre polynomials; not recommended.

## MeanVariance
* `integral_mul_log_normGaf`. `F` = jointly measurable version of `f̂`. `E∬|h(z)h(w)||log|f̂(z)||log|f̂(w)|| ≤ (∫|h|)²E(log|ξ|)² < ∞` (Cauchy–Schwarz and `hasLaw_normGaf_apply`), so Fubini (`integral_prod`, `MeasureTheory.integral_integral_swap`). `E(∫h log|f̂|)² = ∬h h E[log|f̂(z)|log|f̂(w)|]`; subtract `(E)²`;
  `covariance_log_norm` for the vector `(f̂(z), f̂(w))`, whose covariance matrix is `!![1, θ; conj θ, 1]` (`hasLaw_normGaf`, `corr_self`, `conj_covKernel`).
* `integral_integral_zeroMeasure`, `variance_integral_zeroMeasure`: `ae_integral_zeroMeasure_gaf` with `h = Δψ`; `∫Δψ dm = 0` (Green, compact support) kills the constant `-γ/2`; the second term is deterministic; `(2π)^{-2}·¼ = (16π²)^{-1}`.
* `abs_integral_integral_zeroMeasure_sub_le`: `(2π)⁻¹∫ψdμ = (2π)⁻¹∫φΔψ dm` (`weight.integral_mul_laplacian`); difference `= (4π)⁻¹∫Δψ(log K(z,z) - 2φ)`, and `|log K(z,z) - 2φ| ≤ log C`.
* `integral_norm_corr_le`: `|θ(z,w)| ≤ Ce^{-cd(z,w)^ε}`; `dm = ρ(w)²dσ`; `massRadius_rpow_mul_exp_le` with `s = 2`; `lemma2_7` with `k = 0`.
* `variance_integral_zeroMeasure_le`: `dilog(|θ|²) ≤ 2|θ|² ≤ 2|θ|`; `|a(z)a(w)| ≤ ½(a(z)²+a(w)²)` and symmetry: `Var ≤ (8π²)⁻¹∫a(z)²(∫|θ(z,w)|dm(w))dm(z) ≤ C∫a²ρ²`.

## Implementation notes
* SIMPLIFICATION, `covariance_log_norm`: Frullani's formula `log r = ∫₀^∞ (e^{-u} - e^{-ur}) du/u` (integrand of constant sign, so Fubini applies) and `E e^{-u|X|²-v|Y|²} = ((1+u)(1+v) - uv|θ|²)⁻¹`; the geometric series, integrated term by term, gives `∑|θ|^{2n}/n²`.
  No circle average, no `Var log|ξ|²`, no limit for `|θ| → 1`.
* `integral_log_norm_stdComplexGaussian`: derivative at 0 of `E|z|^s = Γ(1+s/2)`.
