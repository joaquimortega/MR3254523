/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Zeros
public import RandomZeros.System

/-!
# Large deviations: the maximum on a disc of radius ρ

The Gaussian tail of the maximum of `|f| e^{-φ}` on `D^1(z₀)`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian ComplexOrder

public section

namespace RandomZeros

universe v

/-- `E exp(X/2) ≤ 2` for `X` of law `Exp(1)`. -/
private theorem lintegral_exp_half_expMeasure :
    ∫⁻ x, ENNReal.ofReal (Real.exp (x / 2)) ∂expMeasure 1 ≤ 2 := by
  have hm : Measurable (gammaPDF 1 1) := (measurable_gammaPDFReal 1 1).ennreal_ofReal
  rw [expMeasure, gammaMeasure, lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  have h : ∀ x : ℝ, (gammaPDF 1 1 * fun x ↦ ENNReal.ofReal (Real.exp (x / 2))) x =
      (Ici (0 : ℝ)).indicator (fun x ↦ ENNReal.ofReal (Real.exp (-(1 / 2) * x))) x := by
    intro x
    rw [Pi.mul_apply, gammaPDF_eq]
    by_cases hx : 0 ≤ x
    · have h0 : (0 : ℝ) ≤ 1 ^ (1 : ℝ) / Real.Gamma 1 * x ^ ((1 : ℝ) - 1) *
          Real.exp (-(1 * x)) := by
        rw [Real.one_rpow, Real.Gamma_one, sub_self, Real.rpow_zero]
        positivity
      rw [indicator_of_mem (mem_Ici.2 hx), ite_eq_left hx, ← ENNReal.ofReal_mul h0]
      congr 1
      simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one,
        one_mul]
      rw [← Real.exp_add]
      congr 1
      ring
    · rw [indicator_of_notMem (by simpa using hx), ite_eq_right hx, ENNReal.ofReal_zero, zero_mul]
  rw [lintegral_congr h, lintegral_indicator measurableSet_Ici,
    setLIntegral_congr Ioi_ae_eq_Ici.symm,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (by norm_num) 0)
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
    integral_exp_mul_Ioi (by norm_num) 0]
  norm_num

/-- `E exp(|f̂(z)|²/2) ≤ 2`. -/
private theorem lintegral_exp_normGaf_le {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) {z : ℂ}
    (hz : 0 < (covKernel u z z).re) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (‖normGaf u a ω z‖ ^ 2 / 2)) ∂P ≤ 2 := by
  have h := hasLaw_normGaf_apply hu ha hz
  have h1 : ∫⁻ ω, ENNReal.ofReal (Real.exp (‖normGaf u a ω z‖ ^ 2 / 2)) ∂P =
      ∫⁻ w, ENNReal.ofReal (Real.exp (‖w‖ ^ 2 / 2)) ∂stdComplexGaussian :=
    h.lintegral_comp (f := fun w ↦ ENNReal.ofReal (Real.exp (‖w‖ ^ 2 / 2))) (by fun_prop)
  rw [h1, stdComplexGaussian_eq,
    ← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (x / 2)))
      (g := fun w : ℂ ↦ ‖w‖ ^ 2) (by fun_prop) (by fun_prop),
    map_norm_sq_properComplexGaussianScalar]
  exact lintegral_exp_half_expMeasure

/-- Proof of `measure_exists_large_le`. -/
theorem maximum_tail (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ (z₀ : ℂ) (t : ℝ), 0 < t →
      P {ω | ∃ z ∈ rhoBall μ z₀ 1, t < ‖gaf u a ω z‖ * Real.exp (-φ z)} ≤
        ENNReal.ofReal (2 * Real.exp (-(c' * t ^ 2))) := by
  by_cases hcon : 1 ≤ C ∧ 0 < c ∧ 0 < ε
  swap
  · exact ⟨1, one_pos, fun _ _ _ _ u hu ↦ absurd ⟨hu.one_le, hu.pos_c, hu.pos_ε⟩ hcon⟩
  have hC : 0 < C := by linarith [hcon.1]
  obtain ⟨C₁, hC₁, h19⟩ := lemma19a_pow Cd 1 one_pos 2 one_le_two
  obtain ⟨A, hA, hσ⟩ := sigma_rhoBall_bounds Cd 3
  set lam : ℝ := (2 * (9 * A) * C)⁻¹ with hlam
  have hlam0 : 0 < lam := by positivity
  refine ⟨lam / C₁, by positivity, fun φ μ hφ hd u hu Ω _ P a ha z₀ t ht ↦ ?_⟩
  have := ha.isProbabilityMeasure
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hsys := hu.isGAFSystem hφ
  have hK : ∀ z, 0 < (covKernel u z z).re := fun z ↦
    lt_of_lt_of_le (by have := hu.one_le; positivity) (hu.le_diag z)
  obtain ⟨F, hF, hFae⟩ := exists_measurable_gaf hsys ha
  set D := rhoBall μ z₀ 3 with hD
  set ν := (sigmaMeasure μ).restrict D with hν
  obtain ⟨hσ1, hσ2⟩ := hσ μ hμ z₀ 3 (by norm_num) le_rfl
  have htop : ν univ ≠ ∞ := by
    rw [hν, Measure.restrict_apply_univ]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hσ2
  have : IsFiniteMeasure ν := ⟨htop.lt_top⟩
  have h0 : ν ≠ 0 := by
    intro h
    have h1 : ν univ = 0 := by rw [h]; rfl
    rw [hν, Measure.restrict_apply_univ] at h1
    rw [← hD] at hσ1
    rw [h1, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hσ1
    exact absurd hσ1 (not_le.2 (by positivity))
  have : NeZero ν := ⟨h0⟩
  set m := ν.real univ with hm
  have hm0 : 0 < m := by
    rw [hm, measureReal_def]
    exact ENNReal.toReal_pos (by simpa using h0) htop
  have hmA : m ≤ 9 * A := by
    rw [hm, measureReal_def, hν, Measure.restrict_apply_univ]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hσ2.trans_eq ?_)
    congr 1
    ring
  set h : Ω → ℂ → ℝ := fun ω w ↦ (‖F ω w‖ * Real.exp (-φ w)) ^ 2 with hh
  have hhm : Measurable (Function.uncurry h) := by
    have h1 : Measurable fun p : Ω × ℂ ↦ ‖F p.1 p.2‖ := hF.norm
    have h2 : Measurable fun p : Ω × ℂ ↦ Real.exp (-φ p.2) :=
      (Real.continuous_exp.comp hφc.neg).measurable.comp measurable_snd
    exact (h1.mul h2).pow_const 2
  set Y : Ω → ℝ := fun ω ↦ ∫ w, h ω w ∂ν with hY
  have hYm : Measurable Y := (hhm.stronglyMeasurable.integral_prod_right').measurable
  set G : Ω → ℂ → ℝ≥0∞ := fun ω w ↦ ENNReal.ofReal (Real.exp (lam * m * h ω w))
  have hGm : Measurable (Function.uncurry G) :=
    (Real.measurable_exp.comp (hhm.const_mul (lam * m))).ennreal_ofReal
  -- a.s. properties
  have hgood : ∀ᵐ ω ∂P, Differentiable ℂ (F ω) ∧ ∀ z, gaf u a ω z = F ω z := by
    filter_upwards [hFae, ae_differentiable_gaf hsys ha] with ω h1 h2
    refine ⟨?_, h1⟩
    rw [show F ω = gaf u a ω from funext fun z ↦ (h1 z).symm]
    exact h2
  have hcont : ∀ ω, Differentiable ℂ (F ω) → Continuous (h ω) := fun ω hω ↦
    (hω.continuous.norm.mul (Real.continuous_exp.comp hφc.neg)).pow 2
  have hbdd : ∀ g : ℂ → ℝ, Continuous g → Integrable g ν := by
    intro g hg
    obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ (3 * massRadius μ z₀)).exists_bound_of_continuousOn
      hg.continuousOn
    refine Integrable.of_bound hg.aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (μ := sigmaMeasure μ)
      (show MeasurableSet D from measurableSet_ball)] with w hw
    exact hB w (ball_subset_closedBall hw)
  -- Jensen
  have hjensen : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (lam * Y ω)) ≤
      (ν univ)⁻¹ * ∫⁻ w, G ω w ∂ν := by
    filter_upwards [hgood] with ω hω
    have hc := hcont ω hω.1
    have i1 : Integrable (fun w ↦ lam * m * h ω w) ν := hbdd _ (continuous_const.mul hc)
    have i2 : Integrable (Real.exp ∘ fun w ↦ lam * m * h ω w) ν :=
      hbdd _ (Real.continuous_exp.comp (continuous_const.mul hc))
    have hj := convexOn_exp.map_average_le (μ := ν) (f := fun w ↦ lam * m * h ω w)
      Real.continuous_exp.continuousOn isClosed_univ (ae_of_all _ fun _ ↦ mem_univ _) i1 i2
    rw [average_eq, average_eq, ← hm, smul_eq_mul, smul_eq_mul, integral_const_mul] at hj
    have e : m⁻¹ * (lam * m * ∫ w, h ω w ∂ν) = lam * Y ω := by
      simp only [hY]
      field_simp
    rw [e] at hj
    have hn : ∫⁻ w, G ω w ∂ν = ENNReal.ofReal (∫ w, Real.exp (lam * m * h ω w) ∂ν) :=
      (ofReal_integral_eq_lintegral_ofReal i2 (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).symm
    have hmν : ν univ = ENNReal.ofReal m := (ofReal_measureReal htop).symm
    rw [hn, hmν, ← ENNReal.ofReal_inv_of_pos hm0, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hj
  have hptw : ∀ w, ∫⁻ ω, G ω w ∂P ≤ 2 := by
    intro w
    refine le_trans (lintegral_mono_ae ?_) (lintegral_exp_normGaf_le hsys ha (hK w))
    filter_upwards [hgood] with ω hω
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hKw := hK w
    have e : h ω w = ‖normGaf u a ω w‖ ^ 2 *
        ((covKernel u w w).re * Real.exp (-(2 * φ w))) := by
      simp only [hh, normGaf, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), hω.2 w]
      rw [div_pow, Real.sq_sqrt hKw.le, mul_pow, ← Real.exp_natCast_mul]
      field_simp
      push_cast
      ring_nf
    have h1 : (covKernel u w w).re * Real.exp (-(2 * φ w)) ≤ C := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      exact hu.diag_le w
    have h2 : lam * m * C ≤ 1 / 2 := by
      have h3 : lam * (9 * A) * C = 1 / 2 := by
        rw [hlam]
        field_simp
      calc lam * m * C ≤ lam * (9 * A) * C := by gcongr
        _ = 1 / 2 := h3
    have : 0 ≤ (covKernel u w w).re * Real.exp (-(2 * φ w)) := by positivity
    calc lam * m * h ω w
        = ‖normGaf u a ω w‖ ^ 2 *
          (lam * m * ((covKernel u w w).re * Real.exp (-(2 * φ w)))) := by rw [e]; ring
      _ ≤ ‖normGaf u a ω w‖ ^ 2 * (1 / 2) := by
          gcongr
          exact le_trans (by gcongr) h2
      _ = ‖normGaf u a ω w‖ ^ 2 / 2 := by ring
  have hE : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y ω)) ∂P ≤ 2 := by
    refine (lintegral_mono_ae hjensen).trans ?_
    have hGi : Measurable fun ω ↦ ∫⁻ w, G ω w ∂ν := Measurable.lintegral_prod_right' hGm
    rw [lintegral_const_mul _ hGi, lintegral_lintegral_swap hGm.aemeasurable]
    calc (ν univ)⁻¹ * ∫⁻ w, ∫⁻ ω, G ω w ∂P ∂ν ≤ (ν univ)⁻¹ * ∫⁻ _, 2 ∂ν := by
          gcongr
          exact hptw _
      _ = 2 := by
          rw [lintegral_const, mul_comm (2 : ℝ≥0∞), ← mul_assoc,
            ENNReal.inv_mul_cancel (by simpa using h0) htop, one_mul]
  -- the inclusion of events
  have hsub : ∀ᵐ ω ∂P, (∃ z ∈ rhoBall μ z₀ 1, t < ‖gaf u a ω z‖ * Real.exp (-φ z)) →
      ENNReal.ofReal (Real.exp (lam * (t ^ 2 / C₁))) ≤
        ENNReal.ofReal (Real.exp (lam * Y ω)) := by
    filter_upwards [hgood] with ω hω
    rintro ⟨z, hz, htz⟩
    rw [hω.2 z] at htz
    have hzD : rhoBall μ z 1 ⊆ D := by
      intro w hw
      simp only [rhoBall, hD, mem_ball, one_mul] at hw hz ⊢
      have h1 := massRadius_le_add_dist μ z z₀
      have h2 := dist_triangle w z z₀
      linarith
    have h1 := h19 φ μ hφ hd (F ω) z hω.1.differentiableOn
    have hc := hcont ω hω.1
    have h2 : ∫⁻ w in rhoBall μ z 1, ENNReal.ofReal (‖F ω w‖ * Real.exp (-φ w)) ^ (2 : ℝ)
        ∂sigmaMeasure μ ≤ ENNReal.ofReal (Y ω) := by
      rw [show ENNReal.ofReal (Y ω) = ∫⁻ w, ENNReal.ofReal (h ω w) ∂ν from
        ofReal_integral_eq_lintegral_ofReal (hbdd _ hc) (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine (lintegral_mono_set hzD).trans_eq (lintegral_congr fun w ↦ ?_)
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
    have h3 : ENNReal.ofReal (t ^ 2) ≤ ENNReal.ofReal (C₁ * Y ω) := by
      rw [ENNReal.ofReal_mul hC₁.le]
      refine le_trans ?_ (h1.trans (mul_le_mul_right h2 _))
      rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ht.le htz.le 2)
    have hY0 : 0 ≤ Y ω := integral_nonneg fun _ ↦ sq_nonneg _
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    gcongr
    rwa [div_le_iff₀' hC₁]
  set κ := ENNReal.ofReal (Real.exp (lam * (t ^ 2 / C₁))) with hκ
  have hmarkov := mul_meas_ge_le_lintegral₀ (μ := P)
    (f := fun ω ↦ ENNReal.ofReal (Real.exp (lam * Y ω)))
    (Real.measurable_exp.comp (hYm.const_mul lam)).ennreal_ofReal.aemeasurable κ
  have hsub' : {ω | ∃ z ∈ rhoBall μ z₀ 1, t < ‖gaf u a ω z‖ * Real.exp (-φ z)} ≤ᵐ[P]
      {ω | κ ≤ ENNReal.ofReal (Real.exp (lam * Y ω))} := hsub
  refine (measure_mono_ae hsub').trans ?_
  have h5 := hmarkov.trans hE
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by positivity))
    (Or.inl ENNReal.ofReal_ne_top), hκ] at h5
  refine h5.trans_eq ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_div_of_pos (Real.exp_pos _), Real.exp_neg, ← div_eq_mul_inv]
  congr 3
  ring

end RandomZeros
