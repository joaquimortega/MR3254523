/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Integrals
public import AnalysisToolkit.Complex.Polar

/-!
# The mean value inequality on discs and annuli

Step 0 of the proof of Lemma 19: for `G` holomorphic on `D(c, s)` and
`A = D(c, s) \ D(c, r')`, `0 ≤ r' < s`, `‖G(c)‖ |A|^{1/p} ≤ ‖G‖_{L^p(A)}`
(`enorm_mul_volume_rpow_le_eLpNorm_annulus`), and the form with a measure `ν ≥ κ dm` on `A`
(`enorm_le_eLpNorm_annulus_of_le`).  The disc is the case `r' = 0`.  The circle mean value
property is integrated over the radius with polar coordinates.  Adapted from MR2006561.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-- Sub-mean-value inequality for `|G|` on a circle, in `lintegral` form. -/
theorem ofReal_two_pi_mul_norm_le_lintegral_circle {G : ℂ → ℂ} {U : Set ℂ} {c : ℂ} {τ : ℝ}
    (hG : DifferentiableOn ℂ G U) (hs : closedBall c |τ| ⊆ U) :
    ENNReal.ofReal (2 * Real.pi * ‖G c‖) ≤
      ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖G (circleMap c τ θ)‖ₑ := by
  have hmem : ∀ θ, circleMap c τ θ ∈ U := fun θ ↦
    hs (sphere_subset_closedBall (circleMap_mem_sphere' c τ θ))
  have hcont : Continuous fun θ ↦ ‖G (circleMap c τ θ)‖ :=
    (hG.continuousOn.comp_continuous (continuous_circleMap c τ) hmem).norm
  have hint : IntegrableOn (fun θ ↦ ‖G (circleMap c τ θ)‖) (Ioc 0 (2 * Real.pi)) :=
    (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  simp_rw [← ofReal_norm]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun θ ↦ norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  have hd : DiffContOnCl ℂ G (ball c |τ|) := hG.diffContOnCl_ball hs
  have hmv := hd.circleAverage
  have hle := Real.norm_circleAverage_le_circleAverage_norm (f := G) (c := c) (R := τ)
  rw [hmv, Real.circleAverage_def, smul_eq_mul,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] at hle
  have h2pi : 0 < 2 * Real.pi := Real.two_pi_pos
  have := mul_le_mul_of_nonneg_left hle h2pi.le
  rwa [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul] at this

/-- **Mean value inequality on an annulus**, `L¹` form:
`‖G(c)‖ · |A| ≤ ∫_A ‖G‖` for `A = D(c, s) \ D(c, r')`. -/
theorem enorm_mul_volume_le_lintegral_annulus {G : ℂ → ℂ} {c : ℂ} {r' s : ℝ}
    (hG : DifferentiableOn ℂ G (ball c s)) :
    ‖G c‖ₑ * volume (ball c s \ ball c r') ≤ ∫⁻ z in ball c s \ ball c r', ‖G z‖ₑ := by
  classical
  set A := ball c s \ ball c r'
  have hAm : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hAs : A ⊆ ball c s := sdiff_subset
  set f : ℂ → ℝ≥0∞ := A.indicator fun z ↦ ‖G z‖ₑ with hf_def
  have hf : Measurable f := by
    have : Measurable ((ball c s).indicator fun z ↦ ‖G z‖ₑ) :=
      (hG.continuousOn.eNorm).measurable_piecewise continuous_const.continuousOn measurableSet_ball
    have h2 : f = A.indicator ((ball c s).indicator fun z ↦ ‖G z‖ₑ) := by
      rw [hf_def, indicator_indicator, inter_eq_left.2 hAs]
    rw [h2]; exact this.indicator hAm
  set g : ℂ → ℝ≥0∞ := A.indicator fun _ ↦ 1 with hg_def
  have hg : Measurable g := measurable_const.indicator hAm
  have hvol : volume A = ∫⁻ z in ball c s, g z := by
    rw [hg_def, lintegral_indicator hAm, Measure.restrict_restrict hAm, inter_eq_left.2 hAs]
    simp
  have hint : ∫⁻ z in A, ‖G z‖ₑ = ∫⁻ z in ball c s, f z := by
    rw [hf_def, lintegral_indicator hAm, Measure.restrict_restrict hAm, inter_eq_left.2 hAs]
  rw [hvol, hint, setLIntegral_ball_eq_lintegral_circleMap c s hf,
    setLIntegral_ball_eq_lintegral_circleMap c s hg, ← lintegral_const_mul' _ _ eNorm_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun τ hτ ↦ ?_
  rw [mul_left_comm]
  gcongr
  -- the circle of radius `τ` lies in `A` iff `r' ≤ τ`
  by_cases hτr : r' ≤ τ
  · have hcirc : ∀ θ, circleMap c τ θ ∈ A := fun θ ↦ by
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hτ.1]
        exact hτ.2
      · rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hτ.1,
          not_lt]
        exact hτr
    have hg1 : ∫⁻ θ in Ioc 0 (2 * Real.pi), g (circleMap c τ θ) = ENNReal.ofReal (2 * Real.pi) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun θ _ ↦ by
        rw [hg_def, indicator_of_mem (hcirc θ)])]
      simp [Real.volume_Ioc]
    have hf1 : ∫⁻ θ in Ioc 0 (2 * Real.pi), f (circleMap c τ θ) =
        ∫⁻ θ in Ioc 0 (2 * Real.pi), ‖G (circleMap c τ θ)‖ₑ :=
      setLIntegral_congr_fun measurableSet_Ioc
        (fun θ _ ↦ by rw [hf_def, indicator_of_mem (hcirc θ)])
    rw [hg1, hf1]
    have hsub : closedBall c |τ| ⊆ ball c s := by
      rw [abs_of_pos hτ.1]; exact closedBall_subset_ball hτ.2
    calc ‖G c‖ₑ * ENNReal.ofReal (2 * Real.pi)
        = ENNReal.ofReal (2 * Real.pi * ‖G c‖) := by
          rw [mul_comm, ENNReal.ofReal_mul Real.two_pi_pos.le, ofReal_norm]
      _ ≤ _ := ofReal_two_pi_mul_norm_le_lintegral_circle hG hsub
  · have hcirc : ∀ θ, circleMap c τ θ ∉ A := fun θ h ↦ by
      apply h.2
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hτ.1]
      exact lt_of_not_ge hτr
    have hg0 : ∫⁻ θ in Ioc 0 (2 * Real.pi), g (circleMap c τ θ) = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun θ _ ↦ by
        rw [hg_def, indicator_of_notMem (hcirc θ)])]
      simp
    rw [hg0, mul_zero]
    exact zero_le


/-- The area of the annulus `D(c, s) \ D(c, r')`, `0 ≤ r' ≤ s`. -/
theorem volume_annulus (c : ℂ) {r' s : ℝ} (hr' : 0 ≤ r') (hrs : r' ≤ s) :
    volume (ball c s \ ball c r') = ENNReal.ofReal (Real.pi * (s ^ 2 - r' ^ 2)) := by
  rw [measure_sdiff (ball_subset_ball hrs) measurableSet_ball.nullMeasurableSet
    (measure_ball_lt_top (μ := volume)).ne, Complex.volume_ball, Complex.volume_ball]
  rw [← ENNReal.ofReal_pow hr', ← ENNReal.ofReal_pow (hr'.trans hrs),
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_sub _ (by positivity)]
  congr 1; ring

/-- **Mean value inequality on an annulus**, `L^p` form (`1 ≤ p ≤ ∞`):
`‖G(c)‖ |A|^{1/p} ≤ ‖G‖_{L^p(A)}` for `A = D(c, s) \ D(c, r')`, `0 ≤ r' < s`. -/
theorem enorm_mul_volume_rpow_le_eLpNorm_annulus {G : ℂ → ℂ} {c : ℂ} {r' s : ℝ} (hr' : 0 ≤ r')
    (hrs : r' < s) (hG : DifferentiableOn ℂ G (ball c s)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ‖G c‖ₑ * volume (ball c s \ ball c r') ^ (1 / p.toReal) ≤
      eLpNorm G p (volume.restrict (ball c s \ ball c r')) := by
  set A := ball c s \ ball c r'
  have hAm : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  have hV : volume A = ENNReal.ofReal (Real.pi * (s ^ 2 - r' ^ 2)) := volume_annulus c hr' hrs.le
  have hV0 : volume A ≠ 0 := by
    rw [hV, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have : r' ^ 2 < s ^ 2 := by nlinarith
    have := Real.pi_pos
    nlinarith
  have hVt : volume A ≠ ∞ := by rw [hV]; exact ENNReal.ofReal_ne_top
  have hGm : AEStronglyMeasurable G (volume.restrict A) :=
    (hG.continuousOn.mono sdiff_subset).aestronglyMeasurable hAm
  have hHol := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hGm
  rw [eLpNorm_one_eq_lintegral_eNorm hGm, Measure.restrict_apply_univ, ENNReal.toReal_one,
    div_one] at hHol
  have hmv := enorm_mul_volume_le_lintegral_annulus (r' := r') hG
  have hpow : volume A ^ (1 / p.toReal) * volume A ^ (1 - 1 / p.toReal) = volume A := by
    rw [← ENNReal.rpow_add _ _ hV0 hVt]; simp
  have hc0 : volume A ^ (1 - 1 / p.toReal) ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff, hV0, hVt]
  have hct : volume A ^ (1 - 1 / p.toReal) ≠ ∞ := by
    simp [ENNReal.rpow_eq_top_iff, hV0, hVt]
  refine (ENNReal.mul_le_mul_iff_left hc0 hct).mp ?_
  rw [mul_assoc, hpow]
  exact hmv.trans hHol


/-- **Mean value inequality on an annulus, with respect to a measure `ν ≥ κ dm`** (Step 0 of the
proof of Lemma 19): `‖G(c)‖ ≤ max(1, 1/(κ|A|)) ‖G‖_{L^p(ν|A)}`, `A = D(c, s) \ D(c, r')`. -/
theorem enorm_le_eLpNorm_annulus_of_le {G : ℂ → ℂ} {c : ℂ} {r' s : ℝ} (hr' : 0 ≤ r')
    (hrs : r' < s) (hG : DifferentiableOn ℂ G (ball c s)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ν : Measure ℂ} {κ : ℝ} (hκ : 0 < κ)
    (hν : ∀ B ⊆ ball c s \ ball c r', MeasurableSet B → ENNReal.ofReal κ * volume B ≤ ν B) :
    ‖G c‖ₑ ≤ ENNReal.ofReal (max 1 (1 / (κ * (Real.pi * (s ^ 2 - r' ^ 2))))) *
      eLpNorm G p (ν.restrict (ball c s \ ball c r')) := by
  set A := ball c s \ ball c r' with hA
  have hAm : MeasurableSet A := measurableSet_ball.diff measurableSet_ball
  set Vr := Real.pi * (s ^ 2 - r' ^ 2) with hVr
  have hVr0 : 0 < Vr := by
    have : r' ^ 2 < s ^ 2 := by nlinarith
    have := Real.pi_pos
    rw [hVr]; nlinarith
  have hV : volume A = ENNReal.ofReal Vr := volume_annulus c hr' hrs.le
  set e := 1 / p.toReal with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hpt
    · simp [he]
    · have : 1 ≤ p.toReal := by rw [← ENNReal.toReal_one]; exact ENNReal.toReal_mono hpt hp
      rw [he, div_le_one (by linarith)]; exact this
  -- `dm|A ≤ κ⁻¹ ν|A`
  have hle : volume.restrict A ≤ ENNReal.ofReal κ⁻¹ • ν.restrict A := by
    refine Measure.le_iff.2 fun B hB ↦ ?_
    rw [Measure.restrict_apply hB, smul_apply, Measure.restrict_apply hB, smul_eq_mul]
    have h := hν (B ∩ A) inter_subset_right (hB.inter hAm)
    calc volume (B ∩ A) = ENNReal.ofReal κ⁻¹ * (ENNReal.ofReal κ * volume (B ∩ A)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hκ.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ _ := by gcongr
  have h1 := enorm_mul_volume_rpow_le_eLpNorm_annulus hr' hrs hG hp
  have h2 : eLpNorm G p (volume.restrict A) ≤
      ENNReal.ofReal κ⁻¹ ^ e * eLpNorm G p (ν.restrict A) := by
    refine (eLpNorm_mono_measure G hle).trans_eq ?_
    rw [eLpNorm_smul_measure_of_ne_zero (by simp [hκ]), smul_eq_mul, he, one_div, one_div,
      ENNReal.toReal_inv]
  set k := 1 / (κ * Vr) with hk
  have hk0 : 0 < k := by positivity
  have hsplit : ENNReal.ofReal κ⁻¹ ^ e = ENNReal.ofReal k ^ e * volume A ^ e := by
    rw [hV, ← ENNReal.mul_rpow_of_nonneg _ _ he0, ← ENNReal.ofReal_mul hk0.le, hk]
    congr 2
    field_simp
  rw [← hA] at h1
  have hVe0 : volume A ^ e ≠ 0 := by
    rw [hV]; exact (ENNReal.rpow_pos (by simp [hVr0]) ENNReal.ofReal_ne_top).ne'
  have hVet : volume A ^ e ≠ ∞ := by
    rw [hV]; exact ENNReal.rpow_ne_top_of_nonneg he0 ENNReal.ofReal_ne_top
  have h3 : ‖G c‖ₑ ≤ ENNReal.ofReal k ^ e * eLpNorm G p (ν.restrict A) := by
    refine (ENNReal.mul_le_mul_iff_left hVe0 hVet).mp ?_
    calc ‖G c‖ₑ * volume A ^ e ≤ ENNReal.ofReal κ⁻¹ ^ e * eLpNorm G p (ν.restrict A) :=
          h1.trans h2
      _ = _ := by rw [hsplit]; ring
  refine h3.trans (mul_le_mul_left ?_ _)
  rcases le_total k 1 with hk1 | hk1
  · calc ENNReal.ofReal k ^ e ≤ 1 :=
          ENNReal.rpow_le_one (by simpa using hk1) he0
      _ ≤ _ := by simp
  · calc ENNReal.ofReal k ^ e ≤ ENNReal.ofReal k ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by simpa using hk1) he1
      _ ≤ _ := by rw [ENNReal.rpow_one]; exact ENNReal.ofReal_le_ofReal (le_max_right _ _)

end MMO
