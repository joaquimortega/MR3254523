/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT.CharFun

/-!
# The expansion of `E[Z e^{isZ}]`

For `Z = ∫ h(F t) Θ(t) dν(t)` the increments `D t = Z - Z^t`, with `Z^t` independent of `F t`,
give `E[Z e^{isZ}] = i s E[e^{isZ} Q] + O(s² ε²)`, where `E Q = E[Z²]`.
-/

open MeasureTheory ProbabilityTheory Complex Filter Topology
open TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

public section

namespace RandomZeros

variable {T : Type*} [MeasurableSpace T] (ν : Measure T) (Θ : T → ℝ) (h : ℂ → ℝ)
  {Ω : Type*} [MeasurableSpace Ω] (F : Ω → T → ℂ) (Ξ : T → T → ℂ)

/-- The observable `Z = ∫ h(F t) Θ(t) dν(t)`. -/
@[expose] noncomputable def fieldIntegral (ω : Ω) : ℝ := ∫ t, h (F ω t) * Θ t ∂ν

/-- The increment `Z - Z^t`, where `Z^t` is built on the residual field `F s - Ξ(s,t) F t`. -/
@[expose] noncomputable def fieldIncrement (t : T) (ω : Ω) : ℝ :=
  ∫ s, (h (F ω s) - h (F ω s - Ξ s t * F ω t)) * Θ s ∂ν

/-- The double integral `Q = ∫∫ Θ Θ h(F t) (h(F s) - h(F s - Ξ(s,t) F t))`. -/
@[expose] noncomputable def fieldDouble (ω : Ω) : ℝ :=
  ∫ p : T × T, Θ p.1 * Θ p.2 *
    (h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1))) ∂(ν.prod ν)

/-- The assumptions on the observable and on the Gaussian field. -/
structure FieldSetup (ν : Measure T) (Θ : T → ℝ) (h : ℂ → ℝ) (M : ℝ) (P : Measure Ω)
    (F : Ω → T → ℂ) (Ξ : T → T → ℂ) (ε : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 h
  bound : ∀ x, ‖fderiv ℝ h x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ M
  mean : ∫ x, h x ∂stdComplexGaussian = 0
  meas_weight : Measurable Θ
  weight : ∀ t, |Θ t| ≤ M
  meas_field : Measurable (Function.uncurry F)
  diag : ∀ t, Ξ t t = 1
  law : ∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
    (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P
  meas_cov : Measurable (Function.uncurry Ξ)
  pos : 0 < ε
  small : ∀ t, ∫⁻ s, ENNReal.ofReal ‖Ξ t s‖ ∂ν ≤ ENNReal.ofReal ε

variable {ν Θ h F Ξ} [IsFiniteMeasure ν] {M ε : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

namespace FieldSetup

variable (H : FieldSetup ν Θ h M P F Ξ ε)
include H

omit [IsFiniteMeasure ν] [IsProbabilityMeasure P] in
/-- The covariance kernel is bounded by one. -/
theorem norm_cov_le_one (t s : T) : ‖Ξ t s‖ ≤ 1 :=
  norm_le_one_of_posSemidef H.diag (posSemidef_of_hasLaw H.diag H.law) t s

omit [IsFiniteMeasure ν] [IsProbabilityMeasure P] in
/-- The modulus of the covariance kernel is symmetric. -/
theorem norm_cov_comm (x y : T) : ‖Ξ x y‖ = ‖Ξ y x‖ := by
  rw [conj_of_posSemidef (posSemidef_of_hasLaw H.diag H.law) x y, Complex.norm_conj]

omit [IsProbabilityMeasure P] in
/-- The rows of the covariance kernel are integrable. -/
theorem integrable_norm_cov (t : T) : Integrable (fun s ↦ ‖Ξ t s‖) ν := by
  have hm : Measurable fun s ↦ Ξ t s := H.meas_cov.comp (measurable_const.prodMk measurable_id)
  refine Integrable.of_bound hm.norm.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ ?_)
  rw [norm_norm]
  exact H.norm_cov_le_one _ _

omit [IsProbabilityMeasure P] in
/-- The rows of the covariance kernel have integral at most `ε`. -/
theorem integral_norm_cov_le (t : T) : ∫ s, ‖Ξ t s‖ ∂ν ≤ ε := by
  rw [← ENNReal.ofReal_le_ofReal_iff H.pos.le, ofReal_integral_eq_lintegral_ofReal
    (H.integrable_norm_cov t) (ae_of_all _ fun _ ↦ norm_nonneg _)]
  exact H.small t

omit [IsFiniteMeasure ν] in
/-- `h(F t)` is square integrable. -/
theorem memLp_apply (t : T) : MemLp (fun ω ↦ h (F ω t)) 2 P := by
  obtain ⟨hh, hM, hh0, -, -, hF, hΞ, hlaw, -, -, -⟩ := id H
  have hFs : ∀ s, Measurable fun ω ↦ F ω s := fun s ↦
    hF.comp (measurable_id.prodMk measurable_const)
  have hhm := hh.continuous.measurable
  have : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  revert t
  have hhF : ∀ t, MemLp (fun ω ↦ h (F ω t)) 2 P := fun t ↦ by
    have hm : AEStronglyMeasurable (fun ω ↦ h (F ω t)) P :=
      (hhm.comp (hFs t)).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 ?_
    have i1 : Integrable (fun ω ↦ ‖F ω t‖) P := by
      simpa using integrable_norm_apply_pow hΞ hlaw t 1
    refine ((((integrable_const 1).add (i1.const_mul 2)).add
      (integrable_norm_apply_pow hΞ hlaw t 2)).const_mul (M ^ 2)).mono'
      (hm.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [norm_pow, Real.norm_eq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _)
      (abs_le_of_integral_eq_zero hh hM hh0 _) 2).trans_eq ?_
    simp only [Pi.add_apply]
    ring
  exact hhF

omit [IsProbabilityMeasure P] in
/-- `Z` is measurable. -/
theorem measurable_fieldIntegral : Measurable (fieldIntegral ν Θ h F) := by
  have hgm : Measurable (Function.uncurry fun ω s ↦ h (F ω s) * Θ s) :=
    (H.contDiff.continuous.measurable.comp H.meas_field).mul
      (H.meas_weight.comp measurable_snd)
  exact hgm.stronglyMeasurable.integral_prod_right'.measurable

/-- `Z` is square integrable. -/
theorem memLp_fieldIntegral : MemLp (fieldIntegral ν Θ h F) 2 P := by
  obtain ⟨hh, hM, hh0, hΘ, hΘM, hF, hΞ, hlaw, -, -, -⟩ := id H
  have hZm := H.measurable_fieldIntegral
  obtain ⟨hgi, hg2⟩ := integrable_observable (ν := ν) (P := P) hΘ hh hM hh0 hΘM hF hΞ hlaw
  refine (memLp_two_iff_integrable_sq hZm.aestronglyMeasurable).2 ?_
  refine (hg2.integral_prod_left.const_mul (ν.real Set.univ)).mono'
    (hZm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hgi.prod_right_ae, hg2.prod_right_ae] with ω h1 h2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le_measureReal_mul h1 h2

/-- `Z` is centred. -/
theorem integral_fieldIntegral : ∫ ω, fieldIntegral ν Θ h F ω ∂P = 0 := by
  obtain ⟨hh, hM, hh0, hΘ, hΘM, hF, hΞ, hlaw, -, -, -⟩ := id H
  obtain ⟨hgi, -⟩ := integrable_observable (ν := ν) (P := P) hΘ hh hM hh0 hΘM hF hΞ hlaw
  change ∫ ω, ∫ t, h (F ω t) * Θ t ∂ν ∂P = 0
  rw [integral_integral_swap hgi]
  refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
  have hEh : ∫ ω, h (F ω t) ∂P = 0 :=
    ((hasLaw_apply_stdComplexGaussian hΞ hlaw t).integral_comp
      hh.continuous.aestronglyMeasurable).trans hh0
  simp only [integral_mul_const, hEh, zero_mul, Pi.zero_apply]

omit [IsProbabilityMeasure P] in
/-- The increments are jointly measurable. -/
theorem measurable_fieldIncrement :
    Measurable fun p : Ω × T ↦ fieldIncrement ν Θ h F Ξ p.2 p.1 := by
  obtain ⟨hh, -, -, hΘ, -, hF, -, -, hΞm, -, -⟩ := id H
  have hhm := hh.continuous.measurable
  have hDm : Measurable fun p : Ω × T ↦ fieldIncrement ν Θ h F Ξ p.2 p.1 := by
    have h1 : Measurable fun q : (Ω × T) × T ↦ F q.1.1 q.2 :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    have h2 : Measurable fun q : (Ω × T) × T ↦ F q.1.1 q.1.2 :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst))
    have h3 : Measurable fun q : (Ω × T) × T ↦ Ξ q.2 q.1.2 :=
      hΞm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    have h4 : Measurable fun q : (Ω × T) × T ↦
        (h (F q.1.1 q.2) - h (F q.1.1 q.2 - Ξ q.2 q.1.2 * F q.1.1 q.1.2)) * Θ q.2 :=
      ((hhm.comp h1).sub (hhm.comp (h1.sub (h3.mul h2)))).mul (hΘ.comp measurable_snd)
    exact h4.stronglyMeasurable.integral_prod_right'.measurable
  exact hDm

omit [IsFiniteMeasure ν] in
omit [IsProbabilityMeasure P] in
/-- The integrand of the increment is small. -/
theorem norm_increment_le (t : T) (ω : Ω) (s : T) :
    ‖(h (F ω s) - h (F ω s - Ξ s t * F ω t)) * Θ s‖ ≤ M ^ 2 * ‖F ω t‖ * ‖Ξ t s‖ := by
  rw [Real.norm_eq_abs, abs_mul]
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (H.bound 0).1
  have h1 : |h (F ω s) - h (F ω s - Ξ s t * F ω t)| ≤ M * (‖Ξ t s‖ * ‖F ω t‖) := by
    refine (abs_sub_le_of_bound H.contDiff H.bound _ _).trans ?_
    rw [sub_sub_cancel, norm_mul, H.norm_cov_comm]
  refine (mul_le_mul h1 (H.weight s) (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

omit [IsProbabilityMeasure P] in
/-- The increment `D t` is at most `M² ε |F t|`. -/
theorem abs_fieldIncrement_le (t : T) (ω : Ω) :
    |fieldIncrement ν Θ h F Ξ t ω| ≤ M ^ 2 * ε * ‖F ω t‖ := by
  have : 0 ≤ M := (norm_nonneg _).trans (H.bound 0).1
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((H.integrable_norm_cov t).const_mul _)
    (ae_of_all _ (H.norm_increment_le t ω))).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (H.integral_norm_cov_le t) (by positivity)).trans_eq ?_
  ring

/-- `h(F t)` is uncorrelated with every function of `Z - D t`. -/
theorem integral_apply_mul_sub_increment (t : T) (q : ℝ → ℂ) (hq : Measurable q) :
    ∫ ω, (h (F ω t) : ℂ) * q (fieldIntegral ν Θ h F ω - fieldIncrement ν Θ h F Ξ t ω) ∂P = 0 := by
  obtain ⟨hh, hM, hh0, hΘ, hΘM, hF, hΞ, hlaw, hΞm, -, -⟩ := id H
  have : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have := posSemidef_of_hasLaw hΞ hlaw
  have := H.norm_cov_le_one
  have := H.norm_cov_comm
  have hΞi := H.integrable_norm_cov
  have := H.integral_norm_cov_le
  have : ∀ s, Measurable fun ω ↦ F ω s := fun s ↦
    hF.comp (measurable_id.prodMk measurable_const)
  have hhm := hh.continuous.measurable
  set g : Ω → T → ℝ := fun ω s ↦ h (F ω s) * Θ s
  set Z : Ω → ℝ := fieldIntegral ν Θ h F
  obtain ⟨hgi, -⟩ := integrable_observable (ν := ν) (P := P) hΘ hh hM hh0 hΘM hF hΞ hlaw
  have hgm : Measurable (Function.uncurry g) :=
    (hhm.comp hF).mul (hΘ.comp measurable_snd)
  have : Measurable Z := hgm.stronglyMeasurable.integral_prod_right'.measurable
  have hFn := integrable_norm_pow_prod (ν := ν) hF hΞ hlaw
  have hFae : ∀ᵐ ω ∂P, Integrable (fun s ↦ ‖F ω s‖) ν ∧ Integrable (fun s ↦ ‖F ω s‖ ^ 2) ν := by
    filter_upwards [(hFn 1).prod_right_ae, (hFn 2).prod_right_ae] with ω h1 h2
    exact ⟨by simpa using h1, h2⟩
  set D : T → Ω → ℝ := fieldIncrement ν Θ h F Ξ
  have hdiff := H.norm_increment_le
  have hZD : ∀ᵐ ω ∂P, ∀ t,
      (∫ s, h (F ω s - Ξ s t * F ω t) * Θ s ∂ν) = Z ω - D t ω := by
    filter_upwards [hFae, hgi.prod_right_ae] with ω _ h2 t
    have hm : Measurable fun s ↦ (h (F ω s) - h (F ω s - Ξ s t * F ω t)) * Θ s := by
      have hF' : Measurable fun s ↦ F ω s := hF.comp (measurable_const.prodMk measurable_id)
      have hΞ' : Measurable fun s ↦ Ξ s t := hΞm.comp (measurable_id.prodMk measurable_const)
      exact ((hhm.comp hF').sub (hhm.comp (hF'.sub (hΞ'.mul_const _)))).mul hΘ
    have i1 : Integrable (fun s ↦ (h (F ω s) - h (F ω s - Ξ s t * F ω t)) * Θ s) ν :=
      ((hΞi t).const_mul _).mono' hm.aestronglyMeasurable (ae_of_all _ (hdiff t ω))
    have i2 : Integrable (fun s ↦ h (F ω s) * Θ s) ν := h2
    change _ = (∫ s, h (F ω s) * Θ s ∂ν) - ∫ s, (h (F ω s) - h (F ω s - Ξ s t * F ω t)) * Θ s ∂ν
    rw [← integral_sub i2 i1]
    exact integral_congr_ae (ae_of_all _ fun s ↦ by ring)
  have h1 := integral_apply_mul_residual (ν := ν) hΘ hh hM hh0 hΘM hF hΞ hlaw hΞm t q hq
  refine (integral_congr_ae ?_).trans h1
  filter_upwards [hZD] with ω hω
  rw [hω t]

/-- `Q` is the integral of `Θ(t) h(F t) D t`, and `E Q = E[Z²]`. -/
theorem fieldDouble_spec :
    Integrable (Function.uncurry fun ω t ↦
        Θ t * h (F ω t) * fieldIncrement ν Θ h F Ξ t ω) (P.prod ν) ∧
      (∀ᵐ ω ∂P, fieldDouble ν Θ h F Ξ ω =
        ∫ t, Θ t * h (F ω t) * fieldIncrement ν Θ h F Ξ t ω ∂ν) ∧
      ∫ ω, fieldDouble ν Θ h F Ξ ω ∂P = ∫ ω, fieldIntegral ν Θ h F ω ^ 2 ∂P := by
  obtain ⟨hh, hM, hh0, hΘ, hΘM, hF, hΞ, hlaw, hΞm, -, -⟩ := id H
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have := posSemidef_of_hasLaw hΞ hlaw
  have hk1 := H.norm_cov_le_one
  have := H.norm_cov_comm
  have := H.integrable_norm_cov
  have := H.integral_norm_cov_le
  have : ∀ s, Measurable fun ω ↦ F ω s := fun s ↦
    hF.comp (measurable_id.prodMk measurable_const)
  have hhm := hh.continuous.measurable
  set g : Ω → T → ℝ := fun ω s ↦ h (F ω s) * Θ s with hg
  set Z : Ω → ℝ := fieldIntegral ν Θ h F
  obtain ⟨hgi, hg2⟩ := integrable_observable (ν := ν) (P := P) hΘ hh hM hh0 hΘM hF hΞ hlaw
  have hgm : Measurable (Function.uncurry g) :=
    (hhm.comp hF).mul (hΘ.comp measurable_snd)
  have hZm : Measurable Z := hgm.stronglyMeasurable.integral_prod_right'.measurable
  have hFn := integrable_norm_pow_prod (ν := ν) hF hΞ hlaw
  have hFae : ∀ᵐ ω ∂P, Integrable (fun s ↦ ‖F ω s‖) ν ∧ Integrable (fun s ↦ ‖F ω s‖ ^ 2) ν := by
    filter_upwards [(hFn 1).prod_right_ae, (hFn 2).prod_right_ae] with ω h1 h2
    exact ⟨by simpa using h1, h2⟩
  have hZ2 : MemLp Z 2 P := H.memLp_fieldIntegral
  have hhF := H.memLp_apply
  set D : T → Ω → ℝ := fieldIncrement ν Θ h F Ξ
  set Q : Ω → ℝ := fieldDouble ν Θ h F Ξ
  have hDm : Measurable fun p : Ω × T ↦ D p.2 p.1 := H.measurable_fieldIncrement
  have hDb := H.abs_fieldIncrement_le
  have hdec0 := H.integral_apply_mul_sub_increment
  set G : Ω → T → ℝ := fun ω t ↦ Θ t * h (F ω t) * D t ω with hG
  have hGm : Measurable (Function.uncurry G) :=
    ((hΘ.comp measurable_snd).mul (hhm.comp hF)).mul hDm
  have hGb : ∀ ω t, |G ω t| ≤ M ^ 4 * ε * (‖F ω t‖ + ‖F ω t‖ ^ 2) := by
    intro ω t
    simp only [hG, abs_mul]
    refine (mul_le_mul (mul_le_mul (hΘM t) (abs_le_of_integral_eq_zero hh hM hh0 (F ω t))
      (abs_nonneg _) hM0) (hDb t ω) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hGi : Integrable (Function.uncurry G) (P.prod ν) := by
    have i1 : Integrable (fun p : Ω × T ↦ ‖F p.1 p.2‖) (P.prod ν) := by simpa using hFn 1
    refine ((i1.add (hFn 2)).const_mul (M ^ 4 * ε)).mono' hGm.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    exact hGb p.1 p.2
  have hQG : ∀ᵐ ω ∂P, Q ω = ∫ t, G ω t ∂ν := by
    filter_upwards [hFae] with ω hω
    have hm : Measurable fun p : T × T ↦ Θ p.1 * Θ p.2 *
        (h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1))) := by
      have hF' : Measurable fun s ↦ F ω s := hF.comp (measurable_const.prodMk measurable_id)
      have h1 : Measurable fun p : T × T ↦ F ω p.1 := hF'.comp measurable_fst
      have h2 : Measurable fun p : T × T ↦ F ω p.2 := hF'.comp measurable_snd
      have h3 : Measurable fun p : T × T ↦ Ξ p.2 p.1 := hΞm.comp measurable_swap
      exact ((hΘ.comp measurable_fst).mul (hΘ.comp measurable_snd)).mul
        ((hhm.comp h1).mul ((hhm.comp h2).sub (hhm.comp (h2.sub (h3.mul h1)))))
    have i1 : Integrable (fun p : T × T ↦ M ^ 4 * ((‖F ω p.1‖ + ‖F ω p.1‖ ^ 2) * 1))
        (ν.prod ν) :=
      ((hω.1.add hω.2).mul_prod (integrable_const 1)).const_mul _
    have i2 : Integrable (fun p : T × T ↦ Θ p.1 * Θ p.2 *
        (h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1)))) (ν.prod ν) := by
      refine i1.mono' hm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
      have h1 : |h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1))| ≤
          M ^ 2 * (‖F ω p.1‖ * (1 + ‖F ω p.1‖)) := by
        refine (abs_increment_product_le hh hM hh0 _ _ _).trans ?_
        gcongr
        exact mul_le_of_le_one_right (by positivity) (hk1 _ _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul (Θ p.1)]
      refine (mul_le_mul (mul_le_mul (hΘM _) (hΘM _) (abs_nonneg _) hM0) h1 (abs_nonneg _)
        (by positivity)).trans_eq ?_
      ring
    change (∫ p : T × T, _ ∂(ν.prod ν)) = _
    rw [integral_prod _ i2]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    change _ = Θ t * h (F ω t) * ∫ s, (h (F ω s) - h (F ω s - Ξ s t * F ω t)) * Θ s ∂ν
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by ring)
  refine ⟨hGi, hQG, ?_⟩
  have h1 : ∫ ω, Q ω ∂P = ∫ t, ∫ ω, G ω t ∂P ∂ν :=
    (integral_congr_ae hQG).trans (integral_integral_swap hGi)
  have hgZ : Integrable (Function.uncurry fun ω t ↦ g ω t * Z ω) (P.prod ν) := by
    have i2 : Integrable (fun p : Ω × T ↦ Z p.1 ^ 2) (P.prod ν) :=
      hZ2.integrable_sq.comp_fst ν
    refine (hg2.add i2).mono' (hgm.mul (hZm.comp measurable_fst)).aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    change ‖g p.1 p.2 * Z p.1‖ ≤ g p.1 p.2 ^ 2 + Z p.1 ^ 2
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (g p.1 p.2), sq_abs (Z p.1), sq_nonneg (|g p.1 p.2| - |Z p.1|),
      abs_nonneg (g p.1 p.2), abs_nonneg (Z p.1)]
  have h2 : ∫ ω, Z ω ^ 2 ∂P = ∫ t, ∫ ω, g ω t * Z ω ∂P ∂ν := by
    rw [← integral_integral_swap hgZ]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change Z ω ^ 2 = ∫ t, g ω t * Z ω ∂ν
    rw [integral_mul_const, sq]
    rfl
  rw [h1, h2]
  refine integral_congr_ae ?_
  filter_upwards [hgi.prod_left_ae, hGi.prod_left_ae] with t _ i2
  have i3 : Integrable (fun ω ↦ g ω t * Z ω) P := by
    have := (hhF t).integrable_mul hZ2
    refine (this.mul_const (Θ t)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.mul_apply, hg]
    ring
  have h3 : ∫ ω, g ω t * Z ω - G ω t ∂P = 0 := by
    have h4 := hdec0 t (fun y ↦ (y : ℂ)) Complex.measurable_ofReal
    have e : ∀ ω, ((g ω t * Z ω - G ω t : ℝ) : ℂ) =
        (Θ t : ℂ) * ((h (F ω t) : ℂ) * ((Z ω - D t ω : ℝ) : ℂ)) := fun ω ↦ by
      simp only [hg, hG]
      push_cast
      ring
    have h5 : ((∫ ω, g ω t * Z ω - G ω t ∂P : ℝ) : ℂ) = 0 := by
      rw [← integral_complex_ofReal]
      simp_rw [e]
      rw [integral_const_mul, h4, mul_zero]
    exact_mod_cast h5
  have i2' : Integrable (fun ω ↦ G ω t) P := i2
  rw [integral_sub i3 i2'] at h3
  linarith

/-- The expansion of `E[Z e^{isZ}]`. -/
theorem integral_fieldIntegral_mul_exp (s : ℝ) : ∃ r : ℂ,
    ‖r‖ ≤ ν.real Set.univ * (3 * M ^ 6 * ((∫ w, ‖w‖ ^ 2 ∂stdComplexGaussian) +
        ∫ w, ‖w‖ ^ 3 ∂stdComplexGaussian)) * s ^ 2 * ε ^ 2 ∧
      ∫ ω, (fieldIntegral ν Θ h F ω : ℂ) *
          Complex.exp ((s * fieldIntegral ν Θ h F ω : ℝ) * I) ∂P =
        s * I * (∫ ω, Complex.exp ((s * fieldIntegral ν Θ h F ω : ℝ) * I) *
          (fieldDouble ν Θ h F Ξ ω : ℂ) ∂P) - r := by
  obtain ⟨hh, hM, hh0, hΘ, hΘM, hF, hΞ, hlaw, -, -, -⟩ := id H
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have := posSemidef_of_hasLaw hΞ hlaw
  have := H.norm_cov_le_one
  have := H.norm_cov_comm
  have := H.integrable_norm_cov
  have := H.integral_norm_cov_le
  have : ∀ s, Measurable fun ω ↦ F ω s := fun s ↦
    hF.comp (measurable_id.prodMk measurable_const)
  have hhm := hh.continuous.measurable
  set g : Ω → T → ℝ := fun ω s ↦ h (F ω s) * Θ s with hg
  set Z : Ω → ℝ := fieldIntegral ν Θ h F
  obtain ⟨hgi, -⟩ := integrable_observable (ν := ν) (P := P) hΘ hh hM hh0 hΘM hF hΞ hlaw
  have hgm : Measurable (Function.uncurry g) :=
    (hhm.comp hF).mul (hΘ.comp measurable_snd)
  have hZm : Measurable Z := hgm.stronglyMeasurable.integral_prod_right'.measurable
  have hFn := integrable_norm_pow_prod (ν := ν) hF hΞ hlaw
  have : ∀ᵐ ω ∂P, Integrable (fun s ↦ ‖F ω s‖) ν ∧ Integrable (fun s ↦ ‖F ω s‖ ^ 2) ν := by
    filter_upwards [(hFn 1).prod_right_ae, (hFn 2).prod_right_ae] with ω h1 h2
    exact ⟨by simpa using h1, h2⟩
  set D : T → Ω → ℝ := fieldIncrement ν Θ h F Ξ
  set Q : Ω → ℝ := fieldDouble ν Θ h F Ξ
  have hDm : Measurable fun p : Ω × T ↦ D p.2 p.1 := H.measurable_fieldIncrement
  have hDb := H.abs_fieldIncrement_le
  have hdec0 := H.integral_apply_mul_sub_increment
  set E : Ω → ℂ := fun ω ↦ Complex.exp ((s * Z ω : ℝ) * I) with hE
  have hEm : Measurable E := by fun_prop
  have hEn : ∀ ω, ‖E ω‖ = 1 := fun ω ↦ norm_exp_ofReal_mul_I _
  set G : Ω → T → ℝ := fun ω t ↦ Θ t * h (F ω t) * D t ω with hG
  obtain ⟨hGi', hQG', -⟩ := H.fieldDouble_spec
  have hGi : Integrable (Function.uncurry G) (P.prod ν) := hGi'
  have hQG : ∀ᵐ ω ∂P, Q ω = ∫ t, G ω t ∂ν := hQG'
  set m₂ := ∫ w, ‖w‖ ^ 2 ∂stdComplexGaussian
  set m₃ := ∫ w, ‖w‖ ^ 3 ∂stdComplexGaussian
  set R : Ω → T → ℂ := fun ω t ↦ (Θ t * h (F ω t) : ℝ) * E ω *
    (Complex.exp ((-(s * D t ω) : ℝ) * I) - 1 - (-(s * D t ω) : ℝ) * I) with hR
  have hRm : Measurable (Function.uncurry R) := by
    have h1 : Measurable fun p : Ω × T ↦ Θ p.2 * h (F p.1 p.2) :=
      (hΘ.comp measurable_snd).mul (hhm.comp hF)
    have h2 : Measurable fun p : Ω × T ↦ -(s * D p.2 p.1) := (hDm.const_mul s).neg
    have h3 : Measurable fun p : Ω × T ↦ ((-(s * D p.2 p.1) : ℝ) : ℂ) * I :=
      (Complex.measurable_ofReal.comp h2).mul_const _
    exact ((Complex.measurable_ofReal.comp h1).mul (hEm.comp measurable_fst)).mul
      (((Complex.measurable_exp.comp h3).sub_const _).sub h3)
  set Rb : Ω → T → ℝ := fun ω t ↦ 3 * M ^ 6 * s ^ 2 * ε ^ 2 * (‖F ω t‖ ^ 2 + ‖F ω t‖ ^ 3)
    with hRb
  have hRbb : ∀ ω t, ‖R ω t‖ ≤ Rb ω t := by
    intro ω t
    simp only [hR, norm_mul, hEn, mul_one, Complex.norm_real, Real.norm_eq_abs, hRb]
    have h1 : |Θ t| * |h (F ω t)| ≤ M * (M * (1 + ‖F ω t‖)) :=
      mul_le_mul (hΘM t) (abs_le_of_integral_eq_zero hh hM hh0 _) (abs_nonneg _) hM0
    have h2 := norm_exp_mul_I_sub_le (-(s * D t ω))
    have h3 : (-(s * D t ω)) ^ 2 ≤ s ^ 2 * (M ^ 2 * ε * ‖F ω t‖) ^ 2 := by
      rw [neg_sq, mul_pow, ← sq_abs (D t ω)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hDb t ω) 2)
        (sq_nonneg _)
    refine (mul_le_mul h1 (h2.trans (mul_le_mul_of_nonneg_left h3 (by norm_num)))
      (norm_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hRbi : Integrable (Function.uncurry Rb) (P.prod ν) :=
    ((hFn 2).add (hFn 3)).const_mul _
  have hRi : Integrable (Function.uncurry R) (P.prod ν) :=
    hRbi.mono' hRm.aestronglyMeasurable (ae_of_all _ fun p ↦ hRbb p.1 p.2)
  set r : ℂ := ∫ ω, ∫ t, R ω t ∂ν ∂P with hr
  have hrb : ‖r‖ ≤ ν.real Set.univ * (3 * M ^ 6 * (m₂ + m₃)) * s ^ 2 * ε ^ 2 := by
    have h1 : r = ∫ t, ∫ ω, R ω t ∂P ∂ν := integral_integral_swap hRi
    have h2 : ∀ t, ‖∫ ω, R ω t ∂P‖ ≤ 3 * M ^ 6 * s ^ 2 * ε ^ 2 * (m₂ + m₃) := by
      intro t
      have i := ((integrable_norm_apply_pow hΞ hlaw t 2).add
        (integrable_norm_apply_pow hΞ hlaw t 3)).const_mul (3 * M ^ 6 * s ^ 2 * ε ^ 2)
      refine (norm_integral_le_of_norm_le i (ae_of_all _ fun ω ↦ hRbb ω t)).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add (integrable_norm_apply_pow hΞ hlaw t 2)
        (integrable_norm_apply_pow hΞ hlaw t 3), integral_norm_apply_pow hΞ hlaw,
        integral_norm_apply_pow hΞ hlaw]
    rw [h1]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ h2)).trans_eq ?_
    ring
  refine ⟨r, hrb, ?_⟩
  change ∫ ω, (Z ω : ℂ) * E ω ∂P = s * I * (∫ ω, E ω * (Q ω : ℂ) ∂P) - r
  set W : Ω → T → ℂ := fun ω t ↦ (g ω t : ℂ) * E ω with hW
  have hWi : Integrable (Function.uncurry W) (P.prod ν) :=
    hgi.ofReal.mul_bdd (c := 1) (hEm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ (hEn p.1).le)
  set J : Ω → T → ℂ := fun ω t ↦ (s : ℂ) * I * (E ω * (G ω t : ℂ)) with hJ
  have hJi : Integrable (Function.uncurry J) (P.prod ν) :=
    (hGi.ofReal.bdd_mul (c := 1) (hEm.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p ↦ (hEn p.1).le)).const_mul _
  have h1 : ∫ ω, (Z ω : ℂ) * E ω ∂P = ∫ ω, ∫ t, W ω t ∂ν ∂P := by
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    change (Z ω : ℂ) * E ω = ∫ t, (g ω t : ℂ) * E ω ∂ν
    rw [integral_mul_const, integral_complex_ofReal]
    rfl
  have h2 : ∫ ω, ∫ t, W ω t ∂ν ∂P = ∫ ω, ∫ t, J ω t - R ω t ∂ν ∂P := by
    have hJR : Integrable (Function.uncurry fun ω t ↦ J ω t - R ω t) (P.prod ν) := hJi.sub hRi
    rw [integral_integral_swap hWi, integral_integral_swap hJR]
    refine integral_congr_ae ?_
    filter_upwards [hWi.prod_left_ae, hJi.prod_left_ae, hRi.prod_left_ae] with t i1 i2 i3
    have h4 := hdec0 t (fun y ↦ Complex.exp ((s * y : ℝ) * I)) (by fun_prop)
    have e : ∀ ω, W ω t - (J ω t - R ω t) = (Θ t : ℂ) *
        ((h (F ω t) : ℂ) * Complex.exp ((s * (Z ω - D t ω) : ℝ) * I)) := fun ω ↦ by
      have e1 : Complex.exp ((s * (Z ω - D t ω) : ℝ) * I) =
          E ω * Complex.exp ((-(s * D t ω) : ℝ) * I) := by
        simp only [hE]
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [e1]
      simp only [hW, hJ, hR, hg, hG]
      push_cast
      ring
    have i4 : Integrable (fun ω ↦ J ω t - R ω t) P := i2.sub i3
    have h5 : ∫ ω, W ω t - (J ω t - R ω t) ∂P = 0 := by
      simp_rw [e]
      rw [integral_const_mul, h4, mul_zero]
    have i1' : Integrable (fun ω ↦ W ω t) P := i1
    rw [integral_sub i1' i4, sub_eq_zero] at h5
    exact h5
  have h3 : ∫ ω, ∫ t, J ω t - R ω t ∂ν ∂P = (∫ ω, ∫ t, J ω t ∂ν ∂P) - r := by
    have i1 : Integrable (fun ω ↦ ∫ t, J ω t ∂ν) P := hJi.integral_prod_left
    have i2 : Integrable (fun ω ↦ ∫ t, R ω t ∂ν) P := hRi.integral_prod_left
    rw [hr, ← integral_sub i1 i2]
    refine integral_congr_ae ?_
    filter_upwards [hJi.prod_right_ae, hRi.prod_right_ae] with ω j1 j2
    exact integral_sub j1 j2
  have h4 : ∫ ω, ∫ t, J ω t ∂ν ∂P = (s : ℂ) * I * ∫ ω, E ω * (Q ω : ℂ) ∂P := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hQG] with ω hω
    simp only [hJ]
    rw [integral_const_mul, integral_const_mul, integral_complex_ofReal, ← hω]
  rw [h1, h2, h3, h4]

end FieldSetup

end RandomZeros
