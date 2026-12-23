/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.LogCovariance

/-!
# A central limit theorem for `∫ log |F| Θ dν`

A corrected form of Theorem 4.1 of the paper (M. Sodin and B. Tsirelson, *Random complex zeroes I*,
Theorem 2.2): the denominator of (4.1) must be `sup ∫ |Ξ| dν`; with `sup ∫ |Ξ|² dν`, as printed, the
theorem fails for the normalized functions `f / K^{1/2}` to which it is applied.  The proof is a
direct one, by a differential equation for the characteristic function.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Laplacian

public section

namespace RandomZeros

universe v

/-- Regularization of `log |x|` at the scale `δ`: `½ log s` for `s = |x|² ≥ δ²` and its second
Taylor polynomial at `δ²` for `s < δ²`. -/
@[expose] noncomputable def smoothLog (δ : ℝ) (x : ℂ) : ℝ :=
  if δ ^ 2 ≤ ‖x‖ ^ 2 then Real.log ‖x‖
  else Real.log δ + (‖x‖ ^ 2 - δ ^ 2) / (2 * δ ^ 2) - (‖x‖ ^ 2 - δ ^ 2) ^ 2 / (4 * δ ^ 4)

theorem contDiff_smoothLog {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 2 (smoothLog δ) := by
  sorry

theorem exists_bound_smoothLog {δ : ℝ} (hδ : 0 < δ) : ∃ M : ℝ, ∀ x : ℂ,
    ‖fderiv ℝ (smoothLog δ) x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 (smoothLog δ) x‖ ≤ M := by
  sorry

/-- The error `r_δ = log |x| - smoothLog δ x` has small covariances, linearly in `|θ|`. -/
theorem abs_covariance_log_sub_smoothLog_le {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Fin 2 → ℂ) (θ : ℂ), ‖θ‖ ≤ 1 →
      HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P →
      |covariance (fun ω ↦ Real.log ‖X ω 0‖ - smoothLog δ (X ω 0))
        (fun ω ↦ Real.log ‖X ω 1‖ - smoothLog δ (X ω 1)) P| ≤ η * ‖θ‖ := by
  sorry

/-- Functions of two almost independent pairs of Gaussian variables are almost uncorrelated.  Here
`κ` bounds the four covariances between the pairs `(X 0, X 1)` and `(X 2, X 3)`. -/
theorem abs_covariance_le_sqrt : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → Fin 4 → ℂ)
      (S : Matrix (Fin 4) (Fin 4) ℂ), S.PosSemidef → (∀ i, S i i = 1) →
      HasLaw X (properComplexGaussianMeasure 0 S) P →
    ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → ‖S 0 2‖ ≤ κ → ‖S 0 3‖ ≤ κ → ‖S 1 2‖ ≤ κ → ‖S 1 3‖ ≤ κ →
    ∀ G H : ℂ × ℂ → ℝ,
      (∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |G 0| ≤ 1 →
      (∀ x y, |H x - H y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |H 0| ≤ 1 →
      |covariance (fun ω ↦ G (X ω 0, X ω 1)) (fun ω ↦ H (X ω 2, X ω 3)) P| ≤ C * √κ := by
  sorry

section Limit

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν] {Θ : T → ℝ}

/-- The covariance function of a jointly measurable Gaussian family is measurable. -/
theorem measurable_covariance_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {F : Ω → T → ℂ} {Ξ : T → T → ℂ} (hF : Measurable (Function.uncurry F))
    (hΞ : ∀ t, Ξ t t = 1) (hlaw : ∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
      (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P) :
    Measurable (Function.uncurry Ξ) := by
  sorry

/-- The even powers of the modulus of a positive semidefinite kernel give nonnegative quadratic
forms. -/
theorem integral_mul_norm_pow_nonneg {Ξ : T → T → ℂ} (hm : Measurable (Function.uncurry Ξ))
    (hp : ∀ (n : ℕ) (t : Fin n → T), (Matrix.of fun j k ↦ Ξ (t j) (t k)).PosSemidef)
    (h1 : ∀ t, Ξ t t = 1) (hΘ : Measurable Θ) {M : ℝ} (hΘM : ∀ t, |Θ t| ≤ M) (n : ℕ) :
    0 ≤ ∫ t, ∫ s, ‖Ξ t s‖ ^ (2 * n) * Θ t * Θ s ∂ν ∂ν := by
  sorry

/-- An integral `∫ g(·, s) dν(s)` of functions measurable for a σ-algebra `𝒢` is almost surely
measurable for `𝒢`, without joint measurability with respect to `𝒢`. -/
theorem integral_ae_eq_condExp {Ω : Type*} {𝒢 mΩ : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {P : Measure Ω} [IsProbabilityMeasure P] {g : Ω → T → ℝ}
    (hg : Measurable (Function.uncurry g)) (hgi : Integrable (Function.uncurry g) (P.prod ν))
    (hg𝒢 : ∀ s, Measurable[𝒢] fun ω ↦ g ω s) :
    (fun ω ↦ ∫ s, g ω s ∂ν) =ᵐ[P] P[fun ω ↦ ∫ s, g ω s ∂ν | 𝒢] := by
  sorry

/-- The central limit theorem for a smooth function `h` in place of `log |x|`. -/
theorem abs_deriv_charFun_add_le {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) {M : ℝ}
    (hM : ∀ x, ‖fderiv ℝ h x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ M)
    (hh0 : ∫ x, h x ∂stdComplexGaussian = 0) (hΘ : Measurable Θ) (hΘM : ∀ t, |Θ t| ≤ M) {c : ℝ}
    (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → T → ℂ) (Ξ : T → T → ℂ) (ε : ℝ),
      Measurable (Function.uncurry F) → (∀ t, Ξ t t = 1) →
      (∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
        (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P) →
      0 < ε → ε ≤ 1 → (∀ t, ∫⁻ s, ENNReal.ofReal ‖Ξ t s‖ ∂ν ≤ ENNReal.ofReal ε) →
      ∀ σ : ℝ, 0 < σ → σ ^ 2 = variance (fun ω ↦ ∫ t, h (F ω t) * Θ t ∂ν) P → c * ε ≤ σ ^ 2 →
      ∀ x : ℝ, ‖deriv (charFun (P.map fun ω ↦ (∫ t, h (F ω t) * Θ t ∂ν) / σ)) x +
          x * charFun (P.map fun ω ↦ (∫ t, h (F ω t) * Θ t ∂ν) / σ) x‖ ≤
        C * (|x| * ε ^ (1 / 4 : ℝ) + x ^ 2 * ε ^ (1 / 2 : ℝ)) := by
  sorry

/-- **Theorem 4.1**, corrected. -/
theorem tendstoInDistribution_integral_log (hΘ : Measurable Θ) {M : ℝ} (hΘM : ∀ t, |Θ t| ≤ M)
    {ι : Type*} {l : Filter ι} {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)]
    {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)] {F : ∀ i, Ω i → T → ℂ}
    (hF : ∀ i, Measurable (Function.uncurry (F i))) {Ξ : ι → T → T → ℂ} (hΞ : ∀ i t, Ξ i t t = 1)
    (hlaw : ∀ i (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F i ω (t j))
      (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ i (t j) (t k))) (P i))
    {ε : ι → ℝ} (hε0 : ∀ i, 0 < ε i) (hε : Tendsto ε l (𝓝 0))
    (hsup : ∀ i t, ∫⁻ s, ENNReal.ofReal ‖Ξ i t s‖ ∂ν ≤ ENNReal.ofReal (ε i)) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ᶠ i in l, c * ε i ≤ ∫ t, ∫ s, ‖Ξ i t s‖ ^ 2 * Θ t * Θ s ∂ν ∂ν) :
    TendstoInDistribution
      (fun i ω ↦ ((∫ t, Real.log ‖F i ω t‖ * Θ t ∂ν) -
          ∫ ω', (∫ t, Real.log ‖F i ω' t‖ * Θ t ∂ν) ∂P i) /
        √(variance (fun ω' ↦ ∫ t, Real.log ‖F i ω' t‖ * Θ t ∂ν) (P i)))
      l id P (gaussianReal 0 1) := by
  sorry

end Limit

end RandomZeros
