# Referee report rv3: GAF, variance, CLT (M04–M07)
Files read: `GAF/{Law,Zeros}`, `LogCovariance`, `MeanVariance`, `VarianceLower`, `CLT`, `Normality`, `Defs`, `System`, `Main`, M02, M04–M07; paper §§3–4 (PDF).
Scratch: `scratch/rv3_pp.lean` (all statements with `pp.parens`), `rv3_parse.lean` (proof of B1/B2), `rv3_names.lean` (library names), `rv3_num.py`, `rv3_num2.py`.

**Summary.** The mathematics is right and the four claims (i)–(iv) are confirmed, (ii) with one precision. Two statements are wrong in Lean because `∫ z, f z + …` and `∫ z, f z - …` put everything after the integrand inside the integral. Three steps of M07 are missing.

## Verdict per declaration
| Module | Declarations | Statement | Written proof |
|---|---|---|---|
| GAF/Law | all 10 | true | complete (names: m7) |
| GAF/Zeros | `zeroMeasure_lt_top`, `zeroMeasure_eq_zero_iff`, `locallyIntegrable_log_norm`, `integral_zeroMeasure`, `ae_gaf_ne_zero`, `aemeasurable_integral_zeroMeasure`, `aemeasurable_zeroMeasure` | true | complete |
| | `ae_integral_zeroMeasure_gaf` | **FALSE as parsed (B1)** | right for the intended statement |
| | `ae_deriv_ne_zero` | true; `hu2` superfluous (m1) | right |
| LogCovariance | all 5 | true | right, every step checked; numerics agree |
| MeanVariance | all 6 | true | right, constants checked |
| VarianceLower | `integral_mul_corr_pow_nonneg` (also `n = 0`, also where `K(z,z) = 0`) | true | right |
| | `le_integral_mul_corr_pow` | **wrong parse, useless (B2)** | right for the intended statement |
| | `abs_sub_sq_le_of_taylor` | true | right, but no several-variable Taylor formula in the library (m3) |
| | `massRadius_scaled_bounds` | true; `γ, γ'` depend only on `Cd` | right |
| | `le_variance_integral_zeroMeasure` | true; order of the constants right | right, one omission (m2) |
| CLT | `contDiff_smoothLog`, `exists_bound_smoothLog`, `abs_covariance_log_sub_smoothLog_le`, `abs_covariance_le_sqrt` | true | right (m5) |
| | `abs_deriv_charFun_add_le` | true, all powers of `ε` checked | gap (M2), details (m5) |
| | `tendstoInDistribution_integral_log` | true, for every filter `l` | gaps (M1, M3) |
| Normality | all 3 | true | right |

Universe levels are fine: the `Type v` of the lemmas is that of the theorems. Degenerate cases checked: `ν = 0`, `T` empty, `l = ⊥`, `θ = 0`, `|θ| = 1`, `κ = 0`, coincident points, `C < 1` or `c, ε ≤ 0` (hypothesis empty). In the CLT `Ξ` is automatically positive semidefinite: otherwise the library measure is `dirac 0`, which contradicts the law of one point, of variance `Ξ t t = 1`.

## Blockers
**B1. `ae_integral_zeroMeasure_gaf` (Zeros.lean:66) — blocker.** The body of `∫ z, …` without `∂` is read at precedence 60, so it contains the following `+`. The statement is
`∫ψ dn = (2π)⁻¹ * ∫ z, (Δψ z * log‖f̂ z‖ + (4π)⁻¹ * ∫ w, Δψ w * log K(w,w))`.
The inner term is a constant; if it is not 0 the integrand is not integrable on `ℂ` (infinite area), so the right side is 0. `rv3_parse.lean` derives `∫ψ dn = 0` a.s. from the literal statement when `∫Δψ log K ≠ 0`. This is false, e.g. for `uₙ = zⁿ/√n!`, `ψ ≥ 0`, `ψ ≠ 0`: the mean is `π⁻¹∫ψ dm > 0`.
Fix (elaborated in `rv3_parse.lean`, parses as intended):
```lean
      (2 * Real.pi)⁻¹ * (∫ z, Δ ψ z * Real.log ‖normGaf u a ω z‖) +
        (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
```
**B2. `le_integral_mul_corr_pow` (VarianceLower.lean:42) — blocker.** Same defect with `-`: the left side is `(c'/n - C'qⁿ) * ∫ z, (h² ρ² - C'/n² * ∫ A² ρ⁴)`. If `∫A²ρ⁴ ≠ 0` it is `0 ≤ …`, which is true (`integral_mul_corr_pow_nonneg`) and useless, so `le_variance_integral_zeroMeasure` cannot be deduced from it.
Fix (elaborated):
```lean
      (c' / n - C' * q ^ n) * (∫ z, h z ^ 2 * massRadius μ z ^ 2) -
          C' / n ^ 2 * (∫ z, A z ^ 2 * massRadius μ z ^ 4) ≤
```
A text search of all `RandomZeros/**/*.lean` found no other occurrence. In my files I also checked every statement with `pp.parens`; the other modules should be printed in the same way before the freeze.

## Majors (gaps of the written proofs; the statements are true)
**M1. `tendstoInDistribution_integral_log`: Lévy's theorem is only for sequences.** `ProbabilityMeasure.tendsto_iff_tendsto_charFun` and `TendstoInDistribution.of_tendsto_charFun` have index `ℕ` and filter `atTop`; the statement has an arbitrary filter `l`, not even countably generated, and for nets pointwise convergence of characteristic functions does not imply weak convergence. Here it is true because the estimates depend only on `ε i`. Add to M07:
"Suppose not. There is a neighbourhood `U` of `N(0,1)` in `ProbabilityMeasure ℝ` such that `∃ᶠ i in l`, law `i ∉ U`. Together with `ε i < 1/(n+1)` and `hlow` (both eventual) choose `iₙ` with the three properties. The theorem for the sequence `n ↦ i n` (families `Ω (i n)`, `P (i n)`, …) contradicts law `iₙ ∉ U`." State the version for `ι = ℕ`, `l = atTop`, as a private theorem first.

**M2. `abs_deriv_charFun_add_le`: independence of `F t` and `Z^t`.** The finite-dimensional laws are enough, but M07 only asserts the decisive point, that `Z^t` is a.s. measurable for `𝒢 = σ(F^t(s) : s ∈ T)`; joint measurability of `F` does not give this directly, since `T` is an arbitrary measurable space. Replace the text by:
1. For `s₁,…,sₙ` the vector `(F t, F^t s₁, …, F^t sₙ)` is a linear image of `(F t, F s₁, …, F sₙ)`; its covariance is block diagonal, so the blocks are independent. By `IndepFun.process_indepFun` (Mathlib, `Probability/Independence/Process/Basic.lean`) `𝒢` and `F t` are independent.
2. Lemma: if `g : Ω × T → ℝ` is measurable, `∫∫|g| < ∞` and each `g(·,s)` is `𝒢`-measurable, then `Y = ∫g(·,s)dν(s)` satisfies `Y = E[Y|𝒢]` a.s. Proof: let `W = sign(Y - E[Y|𝒢])`, `V = W - E[W|𝒢]`. By Fubini `E[YV] = ∫E[g(·,s)V]dν(s) = ∫E[g(·,s)E[V|𝒢]]dν(s) = 0`; also `E[E[Y|𝒢]V] = 0` and `E[(Y - E[Y|𝒢])E[W|𝒢]] = 0`; so `E|Y - E[Y|𝒢]| = 0`.
3. Apply it to `g(ω,s) = h(F^t(s))Θ(s)`: `Z^t` is a.s. equal to a `𝒢`-measurable variable, so `E[h(F t)e^{isZ^t}] = E h(F t)·E e^{isZ^t} = 0`.

(Other route: `E[h(F t)(Z^t)^k] = 0` for all `k` by Fubini and finite-dimensional laws, then the power series of the exponential, with `E e^{λ|Z^t|} < ∞`.) Delete the abandoned sentence "to use only 4-dimensional laws, compute … by…".

**M3. `tendstoInDistribution_integral_log`: `∬|Ξ|^{2n}ΘΘ ≥ 0` for an abstract kernel has no proof.** M07 says "(positive kernels)"; the proof of M06 uses the `ℓ²` expansion of `θ`, which does not exist here, and no lemma is stated. The measurability of `Ξ` is not mentioned either. Add to CLT.lean:
```lean
theorem integral_mul_norm_pow_nonneg {Ξ : T → T → ℂ} (hm : Measurable (Function.uncurry Ξ))
    (hp : ∀ (n : ℕ) (t : Fin n → T), (Matrix.of fun j k ↦ Ξ (t j) (t k)).PosSemidef)
    (h1 : ∀ t, Ξ t t = 1) (hΘ : Measurable Θ) {M : ℝ} (hΘM : ∀ t, |Θ t| ≤ M) (n : ℕ) :
    0 ≤ ∫ t, ∫ s, ‖Ξ t s‖ ^ (2 * n) * Θ t * Θ s ∂ν ∂ν
```
Proof: by `Matrix.PosSemidef.hadamard` (or Tau Ceti `hadamard_pow`) for `Ξ` and `conj Ξ`, `∑_{i,j≤N}Θ(tᵢ)Θ(tⱼ)|Ξ(tᵢ,tⱼ)|^{2n} ≥ 0` for all `t ∈ T^N`. Integrate for `ν^N`: `N(N-1)ν(T)^{N-2}∬ + Nν(T)^{N-1}∫Θ² ≥ 0`; divide by `N²ν(T)^{N-2}`, `N → ∞` (`ν = 0` trivial).
`Ξ` is measurable because `Ξ(t,s) = E[F(t)conj F(s)]` (`integral_mul_conj_sub_properComplexGaussianMeasure`, joint measurability of `F`); positivity: see the remark under the table. The same measurability is needed for the Fubini arguments in `abs_deriv_charFun_add_le`.

## Minors
**m1. `ae_deriv_ne_zero`: remove `hu2`.** The proof (Wronskian `W = f₀'uₙ - f₀uₙ'`) uses only `hK` and `IsGAFSystem`. Checked in both cases; for `W ≡ 0`, `f₀ = c uₙ` near `z₁` and then everywhere by the identity theorem. `hK` cannot be omitted (`u₀ = z²`, the rest 0). M04: keep only the last version of the measurability argument, with `K_{j,k} = closedBall 0 j ∩ {|uₙ| ≥ 1/k}`; independence of `aₙ` and `(a_m)_{m≠n}`: `iIndepFun.indepFun_set`.
**m2. `le_variance_integral_zeroMeasure`: `A = 0` outside `B`.** The hypothesis on `A` must hold for all `z`, and `ρ_L(z)` is not bounded far away. Add: take `L` with `ρ_L ≤ 1` on `closedBall 0 (R₀+1)`. If `|z| > R₀+1` and `w ∈ supp ψ`, `|z-w| < ρ_L(z)/4`, then `ρ_L(z) ≤ ρ_L(w) + ρ_L(z)/4` (`massRadius_le_add_dist`), so `ρ_L(z) ≤ 4/3` and `|z-w| < 1/3`, a contradiction. (`L₀` does not depend on `n`.)
**m3. `abs_sub_sq_le_of_taylor`.** I found only one-variable Taylor formulas in Mathlib. A proof with these: `r = 1`, `|x| < 1/4`, `k ≥ 2` (`k = 1` is the mean value inequality). For a unit vector `e` let `p` be the Taylor polynomial of degree `k-1` at 0 of `s ↦ h(x+se)`; `|h(x+se)-p(s)| ≤ M`, and `|p'(0)| ≤ C_k∫₀^{1/4}|p(s)|s ds` (finite dimension). So `|∂_e h(x)| ≤ C_k(∫₀^{1/4}|h(x+se)|s ds + M)`. Integrate over `e` in the circle: `∫|∂_e h(x)|de = 4|∇h(x)|` and polar coordinates give `|∇h(x)| ≤ C_k(∫_{D(0,1/2)}|h| + M)`.
**m4. Description of the gap of Theorem 1.3 in M06.** The paper does not compare `Δψ(z)²ρ_L(z)²` with `Δψ(w)²ρ_L(w)²`. It uses `|I₂| = o(I₃)`, and this gives an error `∫|Δψ|·o(ρ_L²)`, not `o(∫|Δψ|²ρ_L²)`. ANALYSIS.md has the right explanation; copy it.
**m5. M07, details.** (a) `abs_covariance_log_sub_smoothLog_le`: say `δ ≤ 1`. (b) `abs_covariance_le_sqrt`: Cauchy–Schwarz needs moments of order 10, not 8. (c) `G/|ξ|`: treat `ξ = 0` apart (`G = 0`); the growth uses `|h(0)| ≤ M`, from `∫h dγ = 0`. (d) There is no lemma in `ProperComplex` for "block diagonal covariance ⇒ independent"; use `indepFun_sumEquivProd_multivariateGaussian_iff` or `IsGaussianProcess.indepFun_of_covariance_eq_zero` on real and imaginary parts, as one private lemma.
**m6. "Theorem 4.1 is false as printed" (M07, README, CLT.lean).** The paper says that `f_m` is a Gaussian *analytic* function with `Ξ_m(z,z) = 1`. Literally this forces `Ξ_m ≡ 1`, (4.2) never holds and the theorem is empty. What is false is the theorem for normalized functions `f/K^{1/2}`, which is how the paper uses it. Say so, and give the example with analytic functions: `g(z) = √η X + √(1-η) e^{-ℓ²z²/2}∑aₙ(ℓz)ⁿ/√n!`, `ℓ = η⁻³`, `ν` = length on `[0,1]`, `Θ = 1`. On `ℝ` `K(x,y) = η + (1-η)e^{-ℓ²(x-y)²/2}`, and `|Ξ(z,u)| ≤ η + e^{-ℓ²(Re z-u)²/2}` for `z ∈ ℂ`, `u ∈ ℝ`, so the suprema over `ℂ` are as claimed.
**m7. Names that do not exist.** `measurable_limUnder_of_exists_tendsto` (use `StronglyMeasurable.limUnder`, which makes the definition by cases unnecessary); `hasSum_log_one_sub…` for reals (use `Real.hasSum_pow_div_log_of_abs_lt_one`); `HasLaw.affine_properComplexGaussianMeasure` is in the namespace `ProbabilityTheory`. The circle average is `circleAverage_log_norm_sub_const_eq_posLog`, only for the unit circle: scale. The other names I looked up exist.

## The four questions
**Covariance formula.** Correct. Quadrature of `Cov(log R, log(tR)+E₁(tR/(1-t)))/4` against `Li₂(t)/4`: equal to 12 digits for `t = .05, .3, .6, .9, .99`; Monte Carlo with `|θ| = .3, .7, 1`: 0.02320, 0.14197, 0.41124 against 0.02303, 0.14211, 0.41123 (standard error about 1.5e-4), also with complex `θ` and the convention `E ξη̄ = θ`.
**(i)** The gap is real. For `μ = |z|^{12}dm` and `|Δψ| ≈ |z|` near 0, the paper's bound of the error divided by the main term is 0.80, 0.78, 0.77 for `L = 10², 10⁴, 10⁶`: it does not tend to 0. (If `μ` is locally flat the paper's argument works.) The proof of M06 is right. Constants: `γ, γ'` and so `k`, `C_k` depend on `Cd`; `c', C', q` on `Cd, C, c, ε`; then `n`; the final constant is `c'/(2n³)`. `M`, `R₀`, `∫a²` enter only in `L₀`.
**(ii)** The counterexample is right. For `η = .2, .1, .05`: ratio of (4.1) as printed ≥ .998, Sodin–Tsirelson ratio .26, .12, .054 (→ 0), part of `Var Z` due to `X` .66, .80, .89 (→ 1), skewness of `E[Z|X]` 1.47, 1.72, 1.86 (→ 2, centred exponential). The corrected theorem and its proof are right, up to M1–M3. Powers: `|Z-Z^t| ≤ M²ε|F t|`; `Var T ≤ Cε²·ε^{1/2}`, for each of the four cross terms by `|Ξ(t,s)| = |Ξ(s,t)|`; so `E[e^{isZ}T] = σ²φ + O(ε^{5/4})`; dividing by `σ² ≥ cε`: `|x|ε^{1/4}`; remainder `x²ε²/σ³ ≤ Cx²ε^{1/2}`. In `abs_covariance_le_sqrt`: `‖Γ‖ ≤ 2κ`, `[[2κI,Γ],[Γᴴ,2κI]] ≥ 0`, noise of size `√(2κ)`: the bound is `C√κ`.
**(iii)** Right; `hu2` can be removed (m1).
**(iv)** Yes, all finite-dimensional laws together with joint measurability are enough; the argument to write is in M2.

## For NOTEBOOK.md
* p. 756: gap in the lower bound of Theorem 1.3 (example above). p. 757–758: (4.1) with `|Ξ|²` in the denominator is not equivalent to Sodin–Tsirelson's condition; the remark "it is easy to verify" is wrong; `Ξ(z,z) = 1` refers to the normalized function.
* p. 759, (∗): Cauchy–Schwarz gives only `sup∫|Ξ_L|dν ≲ L^{-1/2}`. With the right denominator one needs `≲ L^{-1}`, which follows from the off-diagonal decay and (2.8).
