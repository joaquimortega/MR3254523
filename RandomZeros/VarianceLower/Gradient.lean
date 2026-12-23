/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.MeanVariance

/-!
# A gradient bound adapted to the radius

From a bound for the derivatives of order `k` of a compactly supported smooth `a` and the Taylor
estimate we obtain a measurable `A` which bounds the gradient of `a` at the scale of `ρ`, with
`∫ A² ρ⁴ ≤ C π ∫ a² ρ² + C M² ∫ ρ^{2k+2}`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- The pairs `(z, ζ)` with `ζ ∈ D(z, ρ(z)/2)` form a measurable set. -/
private theorem measurableSet_half_disc {ρ : ℂ → ℝ} (hρc : Continuous ρ) :
    MeasurableSet {p : ℂ × ℂ | dist p.2 p.1 < ρ p.1 / 2} :=
  (isOpen_lt (continuous_snd.dist continuous_fst)
    ((hρc.comp continuous_fst).div_const 2)).measurableSet

/-- The integral over `D(z, ρ(z)/2)` as the integral over the plane of a function of two
variables. -/
private theorem integral_indicator_half_disc (ρ f : ℂ → ℝ) (z : ℂ) :
    ∫ ζ, {p : ℂ × ℂ | dist p.2 p.1 < ρ p.1 / 2}.indicator (fun p ↦ f p.2) (z, ζ) =
      ∫ ζ in ball z (ρ z / 2), f ζ := by
  rw [← integral_indicator measurableSet_ball]
  rfl

/-- Measurability of the mean over `D(z, ρ(z)/2)`. -/
private theorem stronglyMeasurable_half_disc {ρ a : ℂ → ℝ} (hρc : Continuous ρ)
    (hac : Continuous a) : StronglyMeasurable fun z ↦ ∫ ζ in ball z (ρ z / 2), a ζ ^ 2 := by
  have hWm : StronglyMeasurable
      ({p : ℂ × ℂ | dist p.2 p.1 < ρ p.1 / 2}.indicator fun p ↦ a p.2 ^ 2) :=
    ((hac.comp continuous_snd).pow 2).stronglyMeasurable.indicator (measurableSet_half_disc hρc)
  simp only [← integral_indicator_half_disc ρ (fun ζ ↦ a ζ ^ 2)]
  exact hWm.integral_prod_right' (ν := (volume : Measure ℂ))

/-- The mean over `D(z, ρ(z)/2)`, integrated over a disc, is bounded by `π ∫ a² ρ²`. -/
private theorem setIntegral_half_disc_le (ν : Measure ℂ) {a : ℂ → ℝ} {R₀ : ℝ}
    (hρc : Continuous (massRadius ν)) (hρ0 : ∀ z, 0 < massRadius ν z) (hac : Continuous a)
    (ha2i : Integrable fun z ↦ a z ^ 2) (haρ : Integrable fun z ↦ a z ^ 2 * massRadius ν z ^ 2)
    (haR : ∀ z, R₀ < ‖z‖ → a z = 0)
    (hρ1 : ∀ z ∈ closedBall (0 : ℂ) (R₀ + 1), massRadius ν z ≤ 1) :
    ∫ z in closedBall (0 : ℂ) (R₀ + 1), (∫ ζ in ball z (massRadius ν z / 2), a ζ ^ 2) ≤
      Real.pi * ∫ z, a z ^ 2 * massRadius ν z ^ 2 := by
  set ρ : ℂ → ℝ := massRadius ν
  set B : Set ℂ := closedBall 0 (R₀ + 1) with hB
  set I : ℂ → ℝ := fun z ↦ ∫ ζ in ball z (ρ z / 2), a ζ ^ 2
  set X := ∫ z, a z ^ 2 * ρ z ^ 2
  set S : Set (ℂ × ℂ) := {p | dist p.2 p.1 < ρ p.1 / 2}
  set W : ℂ × ℂ → ℝ := S.indicator fun p ↦ a p.2 ^ 2
  have hWI (z : ℂ) : ∫ ζ, W (z, ζ) = I z := integral_indicator_half_disc ρ (fun ζ ↦ a ζ ^ 2) z
  have hWm : StronglyMeasurable W :=
    ((hac.comp continuous_snd).pow 2).stronglyMeasurable.indicator (measurableSet_half_disc hρc)
  have hWi : Integrable W (volume.prod volume) := by
    have h1 : Integrable (fun p : ℂ × ℂ ↦ (closedBall (0 : ℂ) (|R₀| + 1 + 1)).indicator
        (fun _ ↦ (1 : ℝ)) p.1 * a p.2 ^ 2) (volume.prod volume) :=
      ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const measure_closedBall_lt_top.ne)).mul_prod ha2i
    refine h1.mono' hWm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)]
    by_cases hp : p ∈ S
    swap
    · rw [indicator_of_notMem hp]
      exact mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (sq_nonneg _)
    rw [indicator_of_mem hp]
    by_cases hap : a p.2 = 0
    · simp [hap]
    have hw : ‖p.2‖ ≤ R₀ := not_lt.1 fun h' ↦ hap (haR _ h')
    have hwB : p.2 ∈ B := by
      rw [hB, mem_closedBall_zero_iff]; linarith
    have h3 := massRadius_le_add_dist ν p.1 p.2
    change ρ p.1 ≤ ρ p.2 + dist p.1 p.2 at h3
    have h4 := hρ1 p.2 hwB
    have h5 : dist p.2 p.1 < ρ p.1 / 2 := hp
    rw [dist_comm] at h3
    have h6 : p.1 ∈ closedBall (0 : ℂ) (|R₀| + 1 + 1) := by
      rw [mem_closedBall_zero_iff]
      have h7 : ‖p.1‖ - ‖p.2‖ ≤ dist p.2 p.1 := by
        rw [dist_comm, dist_eq_norm]; exact norm_sub_norm_le _ _
      linarith [le_abs_self R₀]
    rw [indicator_of_mem h6, one_mul]
  have h1 : ∫ z, I z * B.indicator (fun _ ↦ (1 : ℝ)) z ≤ Real.pi * X := by
    have hBW : Integrable (fun p : ℂ × ℂ ↦ (B ×ˢ univ).indicator W p) (volume.prod volume) :=
      hWi.indicator (measurableSet_closedBall.prod MeasurableSet.univ)
    have e1 : ∫ z, I z * B.indicator (fun _ ↦ (1 : ℝ)) z =
        ∫ p, (B ×ˢ univ).indicator W p ∂volume.prod volume := by
      rw [integral_prod _ hBW]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ B
      · have e (ζ : ℂ) : (B ×ˢ univ).indicator W (z, ζ) = W (z, ζ) :=
          indicator_of_mem (mk_mem_prod hz (mem_univ _)) _
        simp only [e, indicator_of_mem hz, mul_one, hWI]
      · have e (ζ : ℂ) : (B ×ˢ univ).indicator W (z, ζ) = 0 :=
          indicator_of_notMem (fun h ↦ hz (mem_prod.1 h).1) _
        simp only [e, indicator_of_notMem hz, mul_zero, integral_zero]
    rw [e1, integral_prod_symm _ hBW, ← integral_const_mul]
    refine integral_mono hBW.integral_prod_right (haρ.const_mul _) fun ζ ↦ ?_
    change ∫ z, (B ×ˢ univ).indicator W (z, ζ) ≤ Real.pi * (a ζ ^ 2 * ρ ζ ^ 2)
    have h2 (z : ℂ) : (B ×ˢ univ).indicator W (z, ζ) ≤
        (ball ζ (ρ ζ)).indicator (fun _ ↦ a ζ ^ 2) z := by
      have hnn : 0 ≤ (ball ζ (ρ ζ)).indicator (fun _ ↦ a ζ ^ 2) z :=
        indicator_nonneg (fun _ _ ↦ sq_nonneg _) _
      refine indicator_apply_le' (fun _ ↦ ?_) fun _ ↦ hnn
      refine indicator_apply_le' (fun hp ↦ ?_) fun _ ↦ hnn
      have h5 : dist ζ z < ρ z / 2 := hp
      have h3 := massRadius_le_add_dist ν z ζ
      change ρ z ≤ ρ ζ + dist z ζ at h3
      rw [dist_comm] at h5
      have h6 : z ∈ ball ζ (ρ ζ) := by
        rw [mem_ball]; linarith
      rw [indicator_of_mem h6]
    refine (integral_mono_of_nonneg (.of_forall fun z ↦
      indicator_nonneg (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ sq_nonneg _) _) _)
      ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)) (.of_forall h2)).trans_eq ?_
    rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, measureReal_def,
      volume_ball_eq_ofReal ζ (hρ0 ζ).le, ENNReal.toReal_ofReal (by positivity)]
    ring
  refine le_trans (le_of_eq ?_) h1
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ B
  · exact (indicator_of_mem hz I).trans (by simp only [indicator_of_mem hz, mul_one])
  · exact (indicator_of_notMem hz I).trans (by simp only [indicator_of_notMem hz, mul_zero])

/-- A measurable bound `A` for the gradient of `a` at the scale of the radius, obtained from the
estimate `Htay` of Taylor type, with a bound for `∫ A² ρ⁴`. -/
theorem exists_gradient_bound (ν : Measure ℂ) {a : ℂ → ℝ} {R₀ M Ck : ℝ} {k : ℕ}
    (hρc : Continuous (massRadius ν)) (hρ0 : ∀ z, 0 < massRadius ν z)
    (hac : Continuous a) (ha2i : Integrable fun z ↦ a z ^ 2)
    (haρ : Integrable fun z ↦ a z ^ 2 * massRadius ν z ^ 2)
    (haR : ∀ z, R₀ < ‖z‖ → a z = 0)
    (hρ1 : ∀ z ∈ closedBall (0 : ℂ) (R₀ + 1), massRadius ν z ≤ 1) (hCk : 0 < Ck)
    (Htay : ∀ (z w : ℂ) (r : ℝ), 0 < r → dist z w < r / 4 →
      r ^ 2 * (a z - a w) ^ 2 ≤
        dist z w ^ 2 *
          (Ck * ((r ^ 2)⁻¹ * (∫ ζ in ball z (r / 2), a ζ ^ 2) + M ^ 2 * r ^ (2 * k)))) :
    ∃ A : ℂ → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
      (∀ z w, dist z w < massRadius ν z / 4 → |a z - a w| ≤ A z * dist z w) ∧
      (Integrable fun z ↦ A z ^ 2 * massRadius ν z ^ 4) ∧
      ∫ z, A z ^ 2 * massRadius ν z ^ 4 ≤
        Ck * (Real.pi * ∫ z, a z ^ 2 * massRadius ν z ^ 2) +
          Ck * M ^ 2 * ∫ z in closedBall (0 : ℂ) (R₀ + 1), massRadius ν z ^ (2 * k + 2) := by
  set ρ : ℂ → ℝ := massRadius ν
  set B : Set ℂ := closedBall 0 (R₀ + 1) with hB
  set I : ℂ → ℝ := fun z ↦ ∫ ζ in ball z (ρ z / 2), a ζ ^ 2 with hI
  have hI0 (z : ℂ) : 0 ≤ I z := integral_nonneg fun _ ↦ sq_nonneg _
  have hIm : StronglyMeasurable I := stronglyMeasurable_half_disc hρc hac
  have hIle (z : ℂ) : I z ≤ ∫ ζ, a ζ ^ 2 :=
    setIntegral_le_integral ha2i (.of_forall fun _ ↦ sq_nonneg _)
  set G : ℂ → ℝ := fun z ↦ Ck * (ρ z ^ 2)⁻¹ * ((ρ z ^ 2)⁻¹ * I z + M ^ 2 * ρ z ^ (2 * k))
    with hG
  have hG0 (z : ℂ) : 0 ≤ G z := by
    have := hρ0 z
    have := hI0 z
    positivity
  set A : ℂ → ℝ := B.indicator fun z ↦ √(G z)
  have hAm : Measurable A := by
    have h1 : Measurable ρ := hρc.measurable
    refine Measurable.indicator (Measurable.sqrt ?_) measurableSet_closedBall
    exact (measurable_const.mul (h1.pow_const 2).inv).mul
      (((h1.pow_const 2).inv.mul hIm.measurable).add (measurable_const.mul (h1.pow_const _)))
  have hA0 (z : ℂ) : 0 ≤ A z := indicator_nonneg (fun _ _ ↦ Real.sqrt_nonneg _) _
  have hlip (z w : ℂ) (hzw : dist z w < ρ z / 4) : |a z - a w| ≤ A z * dist z w := by
    by_cases hz : z ∈ B
    · rw [show A z = √(G z) from indicator_of_mem hz _]
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt (hG0 z)]
      have h1 := Htay z w (ρ z) (hρ0 z) hzw
      have h2 := pow_pos (hρ0 z) 2
      refine le_of_mul_le_mul_left (h1.trans_eq ?_) h2
      have e (Y d : ℝ) : ρ z ^ 2 * (Ck * (ρ z ^ 2)⁻¹ * Y * d) =
          d * (Ck * Y) * (ρ z ^ 2 * (ρ z ^ 2)⁻¹) := by ring
      simp only [hG, hI]
      rw [e, mul_inv_cancel₀ h2.ne', mul_one]
    · rw [show A z = 0 from indicator_of_notMem hz _, zero_mul]
      rw [hB, mem_closedBall_zero_iff, not_le] at hz
      have h1 : a z = 0 := haR z (by linarith)
      have h2 : a w = 0 := by
        by_contra h
        have hw : ‖w‖ ≤ R₀ := not_lt.1 fun h' ↦ h (haR w h')
        have hwB : w ∈ B := by
          rw [hB, mem_closedBall_zero_iff]; linarith
        have h3 := massRadius_le_add_dist ν z w
        change ρ z ≤ ρ w + dist z w at h3
        have h4 := hρ1 w hwB
        have h5 : ‖z‖ - ‖w‖ ≤ dist z w := by
          rw [dist_eq_norm]; exact norm_sub_norm_le _ _
        linarith
      simp [h1, h2]
  have hAρ : (fun z ↦ A z ^ 2 * ρ z ^ 4) =
      B.indicator fun z ↦ Ck * I z + Ck * M ^ 2 * ρ z ^ (2 * k + 2) := by
    funext z
    by_cases hz : z ∈ B
    · rw [show A z = √(G z) from indicator_of_mem hz _, indicator_of_mem hz,
        Real.sq_sqrt (hG0 z)]
      have := (hρ0 z).ne'
      simp only [hG]
      rw [pow_add]
      field_simp
    · rw [show A z = 0 from indicator_of_notMem hz _, indicator_of_notMem hz]
      ring
  have hBfin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  have hIi : IntegrableOn I B :=
    IntegrableOn.of_bound hBfin.lt_top hIm.aestronglyMeasurable (∫ ζ, a ζ ^ 2)
      (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hI0 z)]; exact hIle z)
  have hPi : IntegrableOn (fun z ↦ ρ z ^ (2 * k + 2)) B :=
    (hρc.pow _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hIint : ∫ z in B, I z ≤ Real.pi * ∫ z, a z ^ 2 * ρ z ^ 2 :=
    setIntegral_half_disc_le ν hρc hρ0 hac ha2i haρ haR hρ1
  refine ⟨A, hAm, hA0, hlip, ?_, ?_⟩
  · rw [hAρ, integrable_indicator_iff measurableSet_closedBall]
    exact (hIi.const_mul _).add (hPi.const_mul _)
  rw [hAρ, integral_indicator measurableSet_closedBall,
    integral_add (hIi.const_mul _) (hPi.const_mul _), integral_const_mul, integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hIint hCk.le) le_rfl


end RandomZeros
