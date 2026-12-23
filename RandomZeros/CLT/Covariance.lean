/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT.Gaussian

/-!
# Covariances of functions of a normalized Gaussian pair

A function of the two coordinates of a normalized Gaussian pair with correlation `θ`, supported
in the unit disc, has covariance `O(|θ|)`: for `|θ| < 1/2` the two densities are compared on the
unit polydisc, and for `|θ| ≥ 1/2` the covariance is bounded by the second moments.
-/

open MeasureTheory ProbabilityTheory Complex Filter Topology
open TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

public section

namespace RandomZeros

/-- The covariance is at most the mean of the second moments. -/
theorem abs_covariance_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Ω → ℝ} (hA : MemLp A 2 P) (hB : MemLp B 2 P) :
    |covariance A B P| ≤ ((∫ ω, A ω ^ 2 ∂P) + ∫ ω, B ω ^ 2 ∂P) / 2 := by
  have hvar : ∀ {C : Ω → ℝ}, MemLp C 2 P → variance C P ≤ ∫ ω, C ω ^ 2 ∂P := fun hC ↦
    variance_le_expectation_sq hC.aestronglyMeasurable
  have h1 := variance_add hA hB
  have h2 := variance_sub hA hB
  have h3 := variance_nonneg (A + B) P
  have h4 := variance_nonneg (A - B) P
  have h5 := hvar hA
  have h6 := hvar hB
  rw [abs_le]
  constructor <;> linarith

/-- The covariance matrix of a normalized Gaussian pair is positive semidefinite. -/
theorem posSemidef_two {θ : ℂ} (hθ : ‖θ‖ ≤ 1) :
    (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  have h0 : 0 ≤ 1 - ‖θ‖ ^ 2 := by
    nlinarith [norm_nonneg θ]
  have e : (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ) =
      !![1, 0; conj θ, (√(1 - ‖θ‖ ^ 2) : ℂ)] * !![1, 0; conj θ, (√(1 - ‖θ‖ ^ 2) : ℂ)]ᴴ := by
    have h1 : conj θ * θ + (√(1 - ‖θ‖ ^ 2) : ℂ) * (√(1 - ‖θ‖ ^ 2) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0, Complex.conj_mul']
      push_cast
      ring
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h1]
  rw [e]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- The determinant of the covariance matrix of a normalized Gaussian pair. -/
private lemma det_two (θ : ℂ) :
    (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = ((1 - ‖θ‖ ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two_of, Complex.mul_conj']
  push_cast
  ring

/-- If `a < 1/2` and `|d| ≤ 4a`, then `e^{-d} / (1 - a²)` differs from one by at most `50 a`. -/
private lemma abs_density_ratio_sub_one_le {t a d : ℝ} (ha0 : 0 ≤ a) (ha : a < 1 / 2)
    (ht : t = a ^ 2) (hd : |d| ≤ 4 * a) : |Real.exp (-d) / (1 - t) - 1| ≤ 50 * a := by
  have ht4 : t ≤ a / 2 := by nlinarith
  have ht0 : 0 ≤ t := by nlinarith
  have h1t : 0 < 1 - t := by linarith
  have he : |Real.exp (-d) - 1| ≤ 4 * a * 8 := by
    have hd2 : |(-d)| ≤ 2 := by
      rw [abs_neg]
      linarith
    have h : |Real.exp (-d) - 1| ≤ |(-d)| * Real.exp |(-d)| := by
      have h' := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-d : ℝ) : ℂ) 1
      simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Complex.norm_real, Real.norm_eq_abs] at h'
      rwa [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at h'
    refine h.trans ?_
    have h2 : Real.exp |(-d)| ≤ 8 := by
      refine (Real.exp_le_exp.2 hd2).trans ?_
      have : Real.exp 2 = Real.exp 1 ^ 2 := by
        rw [← Real.exp_natCast_mul]
        norm_num
      rw [this]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    rw [abs_neg] at h2 ⊢
    exact mul_le_mul hd h2 (Real.exp_pos _).le (by positivity)
  have e : Real.exp (-d) / (1 - t) - 1 = (Real.exp (-d) - 1 + t) / (1 - t) := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos h1t, div_le_iff₀ h1t]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg ht0]
  nlinarith

/-- The covariance matrix of a normalized Gaussian pair with correlation of modulus less than one
is positive definite. -/
private lemma posDef_two {θ : ℂ} (hθ : ‖θ‖ < 1) :
    (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  have h1t : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  refine (posSemidef_two hθ.le).posDef_iff_det_ne_zero.2 ?_
  rw [det_two]
  exact_mod_cast h1t.ne'

/-- The density of a Gaussian pair with correlation `θ`, `|θ| < 1/2`, is close to the density of
an independent pair on the unit polydisc. -/
private lemma abs_pdf_two_sub_pdf_one_le {θ : ℂ} (h : ‖θ‖ < 1 / 2) {z : Fin 2 → ℂ}
    (hx1 : ‖z 0‖ ≤ 1) (hy1 : ‖z 1‖ ≤ 1) :
    |properComplexGaussianPDFReal 0 !![1, θ; conj θ, 1] z - properComplexGaussianPDFReal 0 1 z| ≤
      50 * ‖θ‖ * properComplexGaussianPDFReal 0 1 z := by
  have hPD := posDef_two (θ := θ) (by linarith)
  have hdet := det_two θ
  have h1t : 0 < 1 - ‖θ‖ ^ 2 := by nlinarith [norm_nonneg θ]
  have hinv : (!![1, θ; conj θ, 1] : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ =
      ((1 - ‖θ‖ ^ 2 : ℝ) : ℂ)⁻¹ • !![1, -θ; -conj θ, 1] := by
    rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv', Matrix.adjugate_fin_two_of]
  set p := properComplexGaussianPDFReal (0 : Fin 2 → ℂ) !![1, θ; conj θ, 1] with hp
  set p₁ := properComplexGaussianPDFReal (0 : Fin 2 → ℂ) 1 with hp₁
  have hp₁0 : 0 ≤ p₁ z := properComplexGaussianPDFReal_nonneg _ _ z
  set x := z 0 with hx
  set y := z 1 with hy
  set c := (conj x * θ * y).re with hc
  set d := (‖θ‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) - 2 * c) / (1 - ‖θ‖ ^ 2) with hd
  have hcb : |c| ≤ ‖θ‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_conj]
    calc ‖x‖ * ‖θ‖ * ‖y‖ ≤ 1 * ‖θ‖ * 1 := by gcongr
      _ = ‖θ‖ := by ring
  have hdb : |d| ≤ 4 * ‖θ‖ := by
    rw [hd, abs_div, abs_of_pos h1t, div_le_iff₀ h1t]
    have h2 : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 := by
      nlinarith [norm_nonneg x, norm_nonneg y]
    have h3 : ‖θ‖ ^ 2 ≤ ‖θ‖ / 2 := by nlinarith [norm_nonneg θ]
    have h4 : ‖θ‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) ≤ ‖θ‖ := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖θ‖)]
    have h5 : 0 ≤ ‖θ‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by positivity
    have h6 : |‖θ‖ ^ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) - 2 * c| ≤ 3 * ‖θ‖ := by
      rw [abs_le] at hcb ⊢
      constructor <;> linarith [hcb.1, hcb.2]
    refine h6.trans ?_
    nlinarith [norm_nonneg θ]
  have hpz : p z = Real.exp (-d) / (1 - ‖θ‖ ^ 2) * p₁ z := by
    rw [hp, hp₁, properComplexGaussianPDFReal_of_posDef _ _ hPD,
      properComplexGaussianPDFReal_one, hinv, hdet, Complex.ofReal_re]
    have hq : (star (z - 0) ⬝ᵥ (((1 - ‖θ‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        !![1, -θ; -conj θ, 1]).mulVec (z - 0)).re = (‖x‖ ^ 2 + ‖y‖ ^ 2) + d := by
      have e : star z ⬝ᵥ !![1, -θ; -conj θ, 1].mulVec z =
          ((‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * c : ℝ) : ℂ) := by
        have h2c : ((2 * c : ℝ) : ℂ) = conj x * θ * y + conj (conj x * θ * y) := by
          rw [Complex.add_conj, hc]
        rw [Complex.ofReal_sub, h2c]
        push_cast
        rw [← Complex.conj_mul' x, ← Complex.conj_mul' y]
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ← hx, ← hy]
        ring
      rw [sub_zero, Matrix.smul_mulVec, dotProduct_smul, e, smul_eq_mul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re, hd]
      have := h1t.ne'
      field_simp
      ring
    rw [hq]
    simp only [Pi.zero_apply, sub_zero, Fin.sum_univ_two, ← hx, ← hy, Fintype.card_fin]
    rw [neg_add, Real.exp_add]
    field_simp
  have hratio := abs_density_ratio_sub_one_le (norm_nonneg θ) h rfl hdb
  have e : p z - p₁ z = (Real.exp (-d) / (1 - ‖θ‖ ^ 2) - 1) * p₁ z := by
    rw [hpz]
    ring
  rw [e, abs_mul, abs_of_nonneg hp₁0]
  exact mul_le_mul_of_nonneg_right hratio hp₁0

/-- An integral against a nondegenerate proper Gaussian is an integral against its density. -/
private lemma integral_gaussian_eq_integral_pdf_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℂ} (hC : C.PosDef) (g : (ι → ℂ) → ℝ) :
    ∫ z, g z ∂properComplexGaussianMeasure 0 C =
      ∫ z, properComplexGaussianPDFReal 0 C z * g z := by
  rw [properComplexGaussianMeasure_eq_withDensity 0 hC,
    integral_withDensity_eq_integral_toReal_smul (measurable_properComplexGaussianPDF 0 C)
      (ae_of_all _ fun z ↦ (properComplexGaussianPDF_ne_top 0 C z).lt_top)]
  simp [toReal_properComplexGaussianPDF]

/-- The product of the density and an integrable function of a nondegenerate proper Gaussian is
integrable. -/
private lemma integrable_pdf_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ}
    (hC : C.PosDef) {g : (ι → ℂ) → ℝ} (hg : Integrable g (properComplexGaussianMeasure 0 C)) :
    Integrable fun z ↦ properComplexGaussianPDFReal 0 C z * g z := by
  rw [properComplexGaussianMeasure_eq_withDensity 0 hC,
    integrable_withDensity_iff_integrable_smul' (measurable_properComplexGaussianPDF 0 C)
      (ae_of_all _ fun z ↦ (properComplexGaussianPDF_ne_top 0 C z).lt_top)] at hg
  simpa [toReal_properComplexGaussianPDF] using hg

/-- The standard Gaussian of `ℂ²` is the product of two standard complex Gaussians. -/
private lemma gaussian_one_eq_pi :
    properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1 = Measure.pi fun _ ↦ stdComplexGaussian := by
  rw [properComplexGaussianMeasure_zero_one_eq_pi, stdComplexGaussian_eq]

/-- The mean of `g(z₀) g(z₁)` for an independent standard pair. -/
private lemma integral_mul_eval_gaussian_one (g : ℂ → ℝ) :
    ∫ z : Fin 2 → ℂ, g (z 0) * g (z 1) ∂properComplexGaussianMeasure 0 1 =
      (∫ w, g w ∂stdComplexGaussian) ^ 2 := by
  rw [gaussian_one_eq_pi]
  have h := integral_fintype_prod_eq_pow (ι := Fin 2) g (μ := stdComplexGaussian)
  simpa [Fin.prod_univ_two] using h

/-- Integrability of `g(z₀) g(z₁)` for an independent standard pair. -/
private lemma integrable_mul_eval_gaussian_one {g : ℂ → ℝ}
    (hg : Integrable g stdComplexGaussian) :
    Integrable (fun z : Fin 2 → ℂ ↦ g (z 0) * g (z 1)) (properComplexGaussianMeasure 0 1) := by
  rw [gaussian_one_eq_pi]
  have h := Integrable.fintype_prod (ι := Fin 2) (μ := fun _ ↦ stdComplexGaussian)
    (f := fun _ ↦ g) fun _ ↦ hg
  simpa [Fin.prod_univ_two] using h

/-- The covariance of a function of the two coordinates of a Gaussian pair, for a function
supported in the unit disc, is linearly small in the correlation. -/
theorem abs_covariance_le_of_support {r : ℂ → ℝ} (hrm : Measurable r)
    (hr : MemLp r 2 stdComplexGaussian) (hr0 : ∀ x : ℂ, 1 ≤ ‖x‖ → r x = 0) {θ : ℂ} (hθ : ‖θ‖ ≤ 1)
    {μ : Measure (Fin 2 → ℂ)} (hμ : μ = properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) :
    |covariance (fun x ↦ r (x 0)) (fun x ↦ r (x 1)) μ| ≤
      50 * ‖θ‖ * ∫ x, r x ^ 2 ∂stdComplexGaussian := by
  have hS := posSemidef_two hθ
  have hprob : IsProbabilityMeasure μ := hμ ▸ inferInstance
  have hlaw : ∀ i : Fin 2, HasLaw (fun x : Fin 2 → ℂ ↦ x i) stdComplexGaussian μ := fun i ↦ by
    rw [hμ]
    exact hasLaw_eval_gaussian hS (by fin_cases i <;> simp)
  have hL : ∀ i : Fin 2, MemLp (fun x : Fin 2 → ℂ ↦ r (x i)) 2 μ := fun i ↦
    hr.comp_measurePreserving ⟨measurable_pi_apply i, (hlaw i).map_eq⟩
  have hint : ∀ (i : Fin 2) (g : ℂ → ℝ), Measurable g →
      ∫ x, g (x i) ∂μ = ∫ w, g w ∂stdComplexGaussian := fun i g hg ↦
    (hlaw i).integral_comp hg.aestronglyMeasurable
  set E := ∫ x, r x ^ 2 ∂stdComplexGaussian with hE
  have hE0 : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
  rcases le_or_gt (1 / 2) ‖θ‖ with h | h
  · refine (abs_covariance_le_integral_sq (hL 0) (hL 1)).trans ?_
    rw [hint 0 (fun w ↦ r w ^ 2) (hrm.pow_const 2),
      hint 1 (fun w ↦ r w ^ 2) (hrm.pow_const 2), ← hE]
    nlinarith
  have hPD := posDef_two (θ := θ) (by linarith)
  set m := ∫ w, r w ∂stdComplexGaussian with hm
  set p := properComplexGaussianPDFReal (0 : Fin 2 → ℂ) !![1, θ; conj θ, 1]
  set p₁ := properComplexGaussianPDFReal (0 : Fin 2 → ℂ) 1
  have hp₁0 : ∀ z, 0 ≤ p₁ z := fun z ↦ properComplexGaussianPDFReal_nonneg _ _ z
  have hrint : Integrable r stdComplexGaussian := hr.integrable one_le_two
  have h01 : Integrable (fun x : Fin 2 → ℂ ↦ r (x 0) * r (x 1)) μ :=
    (hL 0).integrable_mul (hL 1)
  have hI := integrable_pdf_mul hPD (hμ ▸ h01)
  have hI1 := integrable_pdf_mul Matrix.PosDef.one (integrable_mul_eval_gaussian_one hrint)
  have hIabs := integrable_pdf_mul Matrix.PosDef.one
    (integrable_mul_eval_gaussian_one hrint.abs)
  have hcov : covariance (fun x ↦ r (x 0)) (fun x ↦ r (x 1)) μ =
      ∫ z, (p z - p₁ z) * (r (z 0) * r (z 1)) := by
    rw [covariance_eq_sub (hL 0) (hL 1), hint 0 _ hrm,
      hint 1 _ hrm, ← hm]
    simp only [Pi.mul_apply, sub_mul]
    rw [integral_sub hI hI1, ← integral_gaussian_eq_integral_pdf_mul hPD,
      ← integral_gaussian_eq_integral_pdf_mul Matrix.PosDef.one, integral_mul_eval_gaussian_one,
      ← hm, ← hμ]
    ring
  have hbound : ∀ z : Fin 2 → ℂ, ‖(p z - p₁ z) * (r (z 0) * r (z 1))‖ ≤
      50 * ‖θ‖ * (p₁ z * (|r (z 0)| * |r (z 1)|)) := by
    intro z
    by_cases hz : 1 ≤ ‖z 0‖ ∨ 1 ≤ ‖z 1‖
    · have : r (z 0) * r (z 1) = 0 := by
        rcases hz with hz | hz
        · rw [hr0 _ hz, zero_mul]
        · rw [hr0 _ hz, mul_zero]
      rw [this, mul_zero, norm_zero]
      have := hp₁0 z
      positivity
    push Not at hz
    rw [norm_mul, norm_mul (r (z 0)), Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      ← mul_assoc (50 * ‖θ‖)]
    exact mul_le_mul_of_nonneg_right (abs_pdf_two_sub_pdf_one_le h hz.1.le hz.2.le)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsq : (∫ w, |r w| ∂stdComplexGaussian) ^ 2 ≤ E := by
    have h := variance_nonneg (fun w ↦ |r w|) stdComplexGaussian
    have hr' : MemLp (fun w ↦ |r w|) 2 stdComplexGaussian := hr.abs
    rw [variance_eq_sub hr'] at h
    simp only [Pi.pow_apply, sq_abs] at h
    linarith
  rw [hcov, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hIabs.const_mul _) (ae_of_all _ hbound)).trans ?_
  rw [integral_const_mul, ← integral_gaussian_eq_integral_pdf_mul Matrix.PosDef.one
    (fun z ↦ |r (z 0)| * |r (z 1)|), integral_mul_eval_gaussian_one fun w ↦ |r w|]
  exact mul_le_mul_of_nonneg_left hsq (by positivity)

end RandomZeros
