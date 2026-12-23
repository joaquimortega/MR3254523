/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames
public import MarcoMassanedaOrtega.Examples

/-!
# The weights `|z|^α / 2`

Appendix A of the paper.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- The incomplete Gamma function: `∫_X^∞ u^s e^{-u} du ≤ 2^{s+1} e^{-X/2} Γ(s + 1)`. -/
theorem integral_Ioi_rpow_mul_exp_neg_le {s X : ℝ} (hs : 0 ≤ s) (hX : 0 ≤ X) :
    ∫ u in Ioi X, u ^ s * Real.exp (-u) ≤
      2 ^ (s + 1) * Real.exp (-X / 2) * Real.Gamma (s + 1) := by
  have h2 : ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-(1 / 2 * u)) =
      2 ^ (s + 1) * Real.Gamma (s + 1) := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s + 1) (r := 1 / 2) (by linarith)
      (by norm_num)
    rw [add_sub_cancel_right] at this
    rw [this, one_div_one_div]
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-(1 / 2 * u))) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [h2]
    have := Real.Gamma_pos_of_pos (show 0 < s + 1 by linarith)
    positivity
  have hint' := (hint.mono_set (Ioi_subset_Ioi hX)).const_mul (Real.exp (-X / 2))
  have h0 : ∀ u ∈ Ioi X, 0 ≤ u ^ s * Real.exp (-u) := fun u hu ↦
    mul_nonneg (Real.rpow_nonneg (hX.trans (le_of_lt hu)) _) (Real.exp_pos _).le
  calc ∫ u in Ioi X, u ^ s * Real.exp (-u)
      ≤ ∫ u in Ioi X, Real.exp (-X / 2) * (u ^ s * Real.exp (-(1 / 2 * u))) := by
        refine integral_mono_of_nonneg
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using h0 u hu)
          hint' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        rw [mul_left_comm, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (Real.rpow_nonneg (hX.trans (le_of_lt hu)) _)
        have : X < u := hu
        linarith
    _ = Real.exp (-X / 2) * ∫ u in Ioi X, u ^ s * Real.exp (-(1 / 2 * u)) :=
        integral_const_mul _ _
    _ ≤ Real.exp (-X / 2) * ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-(1 / 2 * u)) := by
        refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint ?_
          (Eventually.of_forall (Ioi_subset_Ioi hX))) (Real.exp_pos _).le
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le
    _ = 2 ^ (s + 1) * Real.exp (-X / 2) * Real.Gamma (s + 1) := by rw [h2]; ring

private theorem integrableOn_rpow_mul_exp_neg {s : ℝ} (hs : 0 ≤ s) :
    IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-u)) (Ioi 0) := by
  have := Real.GammaIntegral_convergent (show 0 < s + 1 by linarith)
  simpa only [add_sub_cancel_right, mul_comm] using this

private theorem integral_rpow_mul_exp_neg {s : ℝ} (hs : 0 ≤ s) :
    ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-u) = Real.Gamma (s + 1) := by
  rw [Real.Gamma_eq_integral (show 0 < s + 1 by linarith)]
  simp only [add_sub_cancel_right, mul_comm]


/-- `x^s / Γ(s + 1) ≤ e^x`. -/
theorem rpow_div_Gamma_le {s x : ℝ} (hs : 0 ≤ s) (hx : 0 ≤ x) :
    x ^ s / Real.Gamma (s + 1) ≤ Real.exp x := by
  have hΓ := Real.Gamma_pos_of_pos (show 0 < s + 1 by linarith)
  have hint := integrableOn_rpow_mul_exp_neg hs
  have h1 : x ^ s * Real.exp (-x) ≤ Real.Gamma (s + 1) := by
    calc x ^ s * Real.exp (-x) = ∫ u in Ioi x, x ^ s * Real.exp (-u) := by
          rw [integral_const_mul, integral_exp_neg_Ioi]
      _ ≤ ∫ u in Ioi x, u ^ s * Real.exp (-u) := by
          refine setIntegral_mono_on ((integrableOn_exp_neg_Ioi x).const_mul _)
            (hint.mono_set (Ioi_subset_Ioi hx)) measurableSet_Ioi fun u hu ↦ ?_
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx (le_of_lt hu) hs)
            (Real.exp_pos _).le
      _ ≤ ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-u) := by
          refine setIntegral_mono_set hint ?_ (Eventually.of_forall (Ioi_subset_Ioi hx))
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le
      _ = Real.Gamma (s + 1) := integral_rpow_mul_exp_neg hs
  rw [div_le_iff₀ hΓ]
  calc x ^ s = x ^ s * Real.exp (-x) * Real.exp x := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ Real.Gamma (s + 1) * Real.exp x :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- A bound for the Mittag-Leffler function: `∑ x^{βn} / Γ(βn + 1) ≤ C e^{2x}`. -/
theorem tsum_rpow_div_Gamma_le {β : ℝ} (hβ : 0 < β) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x →
    (Summable fun n : ℕ ↦ x ^ (β * n) / Real.Gamma (β * n + 1)) ∧
      ∑' n : ℕ, x ^ (β * n) / Real.Gamma (β * n + 1) ≤ C * Real.exp (2 * x) := by
  set q : ℝ := (2 : ℝ) ^ (-β) with hq
  have hq0 : 0 < q := Real.rpow_pos_of_pos two_pos _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hβ)
  refine ⟨(1 - q)⁻¹, inv_pos.2 (by linarith), fun x hx ↦ ?_⟩
  have hb : ∀ n : ℕ, x ^ (β * n) / Real.Gamma (β * n + 1) ≤ Real.exp (2 * x) * q ^ n := by
    intro n
    have h := rpow_div_Gamma_le (s := β * n) (x := 2 * x) (by positivity) (by positivity)
    have h2 : q ^ n * (2 : ℝ) ^ (β * n) = 1 := by
      rw [hq, ← Real.rpow_mul_natCast two_pos.le, ← Real.rpow_add two_pos, neg_mul,
        neg_add_cancel, Real.rpow_zero]
    have h3 : x ^ (β * n) / Real.Gamma (β * n + 1) =
        q ^ n * ((2 * x) ^ (β * n) / Real.Gamma (β * n + 1)) := by
      rw [Real.mul_rpow two_pos.le hx, ← mul_div_assoc, ← mul_assoc, h2, one_mul]
    rw [h3, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left h (pow_nonneg hq0.le _)
  have h0 : ∀ n : ℕ, 0 ≤ x ^ (β * n) / Real.Gamma (β * n + 1) := fun n ↦
    div_nonneg (Real.rpow_nonneg hx _) (Real.Gamma_pos_of_pos (by positivity)).le
  have hg := (summable_geometric_of_lt_one hq0.le hq1).mul_left (Real.exp (2 * x))
  have hs := Summable.of_nonneg_of_le h0 hb hg
  refine ⟨hs, (hs.tsum_le_tsum hb hg).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1, mul_comm]

variable {α : ℝ} {μ : Measure ℂ}

/-- The measure of the weight `|z|^α / 2` has density `α²/2 |z|^{α - 2}`. -/
private theorem measure_eq_of_rpow (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    μ = volume.withDensity fun z ↦ ENNReal.ofReal (α ^ 2 / 2 * ‖z‖ ^ (α - 2)) := by
  have h := (isDoublingWeight_rpow hα).const_mul (c := 1 / 2) (by norm_num)
  have e : (fun z : ℂ ↦ 1 / 2 * ‖z‖ ^ α) = fun z ↦ ‖z‖ ^ α / 2 := by
    funext z; ring
  rw [e] at h
  rw [IsSubharmonicWeight.measure_unique isOpen_univ hφ.weight h.weight, densityMeasure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (funext fun z ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num)]
  ring_nf

private theorem rpow_data (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ (Cd : ℝ≥0) (A : ℝ), IsDoublingMeasure μ Cd ∧ 0 < A ∧
      ∀ z : ℂ, A⁻¹ * (1 + ‖z‖) ^ (1 - α / 2) ≤ massRadius μ z ∧
        massRadius μ z ≤ A * (1 + ‖z‖) ^ (1 - α / 2) := by
  have hm : Measurable fun z : ℂ ↦ α ^ 2 / 2 * ‖z‖ ^ (α - 2) :=
    measurable_const.mul (continuous_norm.measurable.pow_const _)
  obtain ⟨Cd, A, hd, hA, hρ⟩ := isDoublingMeasure_of_rpow_comparable (γ := α - 2)
    (c := α ^ 2 / 2) (C := α ^ 2 / 2) (by linarith) (by positivity) hm
    fun _ _ ↦ ⟨le_rfl, le_rfl⟩
  rw [← measure_eq_of_rpow hα hφ] at hd hρ
  have e : -(α - 2) / 2 = 1 - α / 2 := by ring
  rw [e] at hρ
  exact ⟨Cd, A, hd, hA, hρ⟩

/-- The preimage of a disc under `ζ ↦ c ζ` and the volume. -/
private theorem map_mul_volume {c : ℂ} (hc : c ≠ 0) :
    Measure.map (fun z : ℂ ↦ c * z) volume = ENNReal.ofReal (‖c‖ ^ 2)⁻¹ • volume := by
  have hdet : LinearMap.det (LinearMap.mulLeft ℝ c) = ‖c‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have hpos : (0 : ℝ) < ‖c‖ ^ 2 := by positivity
  have h := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure ℂ)
    (f := LinearMap.mulLeft ℝ c) (by rw [hdet]; exact hpos.ne')
  rw [hdet, abs_of_pos (inv_pos.2 hpos)] at h
  exact h

private theorem lintegral_comp_mul {c : ℂ} (hc : c ≠ 0) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F (c * z) = ENNReal.ofReal (‖c‖ ^ 2)⁻¹ * ∫⁻ z, F z := by
  rw [← lintegral_map hF (measurable_const_mul c), map_mul_volume hc, lintegral_smul_measure,
    smul_eq_mul]

/-- The homogeneity of `μ`: `L μ(D(z, s)) = μ(D(c z, ‖c‖ s))` if `‖c‖ = L^{1/α}`. -/
private theorem scaled_measure_ball (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {c : ℂ}
    (hc : ‖c‖ = L ^ α⁻¹) (z : ℂ) (s : ℝ) :
    scaled L μ (ball z s) = μ (ball (c * z) (‖c‖ * s)) := by
  have hcpos : 0 < ‖c‖ := hc ▸ Real.rpow_pos_of_pos hL _
  have hc0 : c ≠ 0 := norm_pos_iff.1 hcpos
  have hcα : ‖c‖ ^ α = L := by
    rw [hc, ← Real.rpow_mul hL.le, inv_mul_cancel₀ hα.ne', Real.rpow_one]
  set W : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (α ^ 2 / 2 * ‖z‖ ^ (α - 2)) with hW
  have hWm : Measurable W := ENNReal.measurable_ofReal.comp
    (measurable_const.mul (continuous_norm.measurable.pow_const _))
  have hμ : ∀ (a : ℂ) (r : ℝ), μ (ball a r) = ∫⁻ ζ, (ball a r).indicator W ζ := by
    intro a r
    rw [lintegral_indicator measurableSet_ball, ← withDensity_apply _ measurableSet_ball, hW,
      ← measure_eq_of_rpow hα hφ]
  have hpt : ∀ ζ, (ball (c * z) (‖c‖ * s)).indicator W (c * ζ) =
      ENNReal.ofReal (‖c‖ ^ (α - 2)) * (ball z s).indicator W ζ := by
    intro ζ
    have hmem : c * ζ ∈ ball (c * z) (‖c‖ * s) ↔ ζ ∈ ball z s := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
        mul_lt_mul_iff_right₀ hcpos]
    by_cases h : ζ ∈ ball z s
    · rw [indicator_of_mem (hmem.2 h), indicator_of_mem h]
      simp only [hW]
      rw [← ENNReal.ofReal_mul (by positivity), norm_mul,
        Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
      ring_nf
    · rw [indicator_of_notMem (mt hmem.1 h), indicator_of_notMem h, mul_zero]
  have h := lintegral_comp_mul hc0 (F := (ball (c * z) (‖c‖ * s)).indicator W)
    (hWm.indicator measurableSet_ball)
  simp_rw [hpt] at h
  rw [lintegral_const_mul _ (hWm.indicator measurableSet_ball), ← hμ, ← hμ] at h
  have h2 : ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (‖c‖ ^ (α - 2)) = ENNReal.ofReal L := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast, ← Real.rpow_add hcpos,
      ← hcα]
    congr 2
    push_cast
    ring
  have h3 : ENNReal.ofReal (‖c‖ ^ 2) * ENNReal.ofReal (‖c‖ ^ 2)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]
  rw [scaled, smul_apply, smul_eq_mul, ← h2, mul_assoc, h, ← mul_assoc, h3, one_mul]

private theorem massRadius_scaled_mul (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {c : ℂ}
    (hc : ‖c‖ = L ^ α⁻¹) (z : ℂ) :
    massRadius (scaled L μ) z = ‖c‖⁻¹ * massRadius μ (c * z) := by
  obtain ⟨Cd, _, hd, _, _⟩ := rpow_data hα hφ
  have hcpos : 0 < ‖c‖ := hc ▸ Real.rpow_pos_of_pos hL _
  have hL' : IsDoublingMeasure (scaled L μ) Cd :=
    hd.smul (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top
  have key : ∀ s, massRadius (scaled L μ) z ≤ s ↔ ‖c‖⁻¹ * massRadius μ (c * z) ≤ s := by
    intro s
    rw [← hL'.one_le_measure_ball_iff, scaled_measure_ball hα hφ hL hc,
      hd.one_le_measure_ball_iff, inv_mul_le_iff₀ hcpos]
  exact le_antisymm ((key _).2 le_rfl) ((key _).1 le_rfl)

/-- The radius is `ρ_L(z) = L^{-1/α} ρ(L^{1/α} z)`, and `ρ(z)` depends only on `|z|`. -/
theorem massRadius_scaled_rpow (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    {L : ℝ} (hL : 0 < L) (z w : ℂ) (hw : ‖w‖ = L ^ α⁻¹ * ‖z‖) :
    massRadius (scaled L μ) z = L ^ (-α⁻¹) * massRadius μ w := by
  have hlam : 0 < L ^ α⁻¹ := Real.rpow_pos_of_pos hL _
  obtain ⟨c, hc, hcz⟩ : ∃ c : ℂ, ‖c‖ = L ^ α⁻¹ ∧ c * z = w := by
    rcases eq_or_ne z 0 with hz | hz
    · have hw0 : w = 0 := by
        rw [hz, norm_zero, mul_zero] at hw
        exact norm_eq_zero.1 hw
      refine ⟨(L ^ α⁻¹ : ℝ), ?_, by rw [hz, mul_zero, hw0]⟩
      rw [Complex.norm_real, Real.norm_of_nonneg hlam.le]
    · refine ⟨w / z, ?_, div_mul_cancel₀ _ hz⟩
      rw [norm_div, hw, mul_div_assoc, div_self (norm_ne_zero_iff.2 hz), mul_one]
  rw [massRadius_scaled_mul hα hφ hL hc, hcz, hc, Real.rpow_neg hL.le]

/-- The radial integral of `‖z‖^{2n} e^{-‖z‖^α} ‖z‖^{α-2}` outside a disc. -/
private theorem integral_compl_ball_pow (hα : 0 < α) (n : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    ∫ z in (ball (0 : ℂ) X)ᶜ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) * ‖z‖ ^ (α - 2) =
      2 * Real.pi / α * ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) := by
  set g : ℝ → ℝ := (Ici X).indicator
    fun r ↦ r ^ (2 * n) * Real.exp (-r ^ α) * r ^ (α - 2) with hg
  set G : ℝ → ℝ := (Ici (X ^ α)).indicator fun u ↦ u ^ (2 * n / α) * Real.exp (-u) with hG
  have h1 : ∫ z in (ball (0 : ℂ) X)ᶜ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) * ‖z‖ ^ (α - 2) =
      ∫ z : ℂ, g ‖z‖ := by
    rw [← integral_indicator measurableSet_ball.compl]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    have : z ∈ (ball (0 : ℂ) X)ᶜ ↔ ‖z‖ ∈ Ici X := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_Ici]
    by_cases h : ‖z‖ ∈ Ici X
    · simp only [hg, indicator_of_mem h, indicator_of_mem (this.2 h)]
    · simp only [hg, indicator_of_notMem h, indicator_of_notMem (mt this.1 h)]
  have h2 : ∫ r in Ioi (0 : ℝ), r • g r = α⁻¹ * ∫ u in Ioi (0 : ℝ), G u := by
    rw [← integral_comp_rpow_Ioi G hα.ne', ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hiff : r ^ α ∈ Ici (X ^ α) ↔ r ∈ Ici X := Real.rpow_le_rpow_iff hX hr.le hα
    simp only [smul_eq_mul, abs_of_pos hα]
    by_cases h : r ∈ Ici X
    · simp only [hg, hG, indicator_of_mem h, indicator_of_mem (hiff.2 h)]
      have e1 : (r ^ α) ^ (2 * (n : ℝ) / α) = r ^ (2 * n) := by
        rw [← Real.rpow_mul hr.le, ← Real.rpow_natCast]
        push_cast
        rw [mul_div_cancel₀ _ hα.ne']
      have e2 : r * r ^ (α - 2) = r ^ (α - 1) := by
        nth_rewrite 1 [← Real.rpow_one r]
        rw [← Real.rpow_add hr]
        ring_nf
      rw [e1, ← e2]
      field_simp
    · simp only [hg, hG, indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h), mul_zero]
  have h3 : ∫ u in Ioi (0 : ℝ), G u = ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) := by
    rw [hG, setIntegral_indicator measurableSet_Ici]
    rcases (Real.rpow_nonneg hX α).eq_or_lt with h | h
    · rw [← h, inter_eq_left.2 Ioi_subset_Ici_self]
    · have : Ioi (0 : ℝ) ∩ Ici (X ^ α) = Ici (X ^ α) :=
        inter_eq_right.2 fun u hu ↦ h.trans_le hu
      rw [this, integral_Ici_eq_integral_Ioi]
  rw [h1, TauCeti.integral_fun_norm_complex, h2, h3, smul_eq_mul]
  ring

private theorem integral_pow (hα : 0 < α) (n : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) * ‖z‖ ^ (α - 2) =
      2 * Real.pi / α * Real.Gamma (2 * n / α + 1) := by
  have h := integral_compl_ball_pow hα n (X := 0) le_rfl
  rw [ball_zero, compl_empty, setIntegral_univ, Real.zero_rpow hα.ne'] at h
  have hs : (0 : ℝ) ≤ 2 * n / α := by positivity
  rw [h, Real.Gamma_eq_integral (show 0 < 2 * (n : ℝ) / α + 1 by linarith)]
  simp only [add_sub_cancel_right, mul_comm (Real.exp _)]

private theorem integrable_pow (hα : 0 < α) (n : ℕ) :
    Integrable fun z : ℂ ↦ ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) * ‖z‖ ^ (α - 2) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_pow hα n]
  have := Real.Gamma_pos_of_pos (show 0 < 2 * (n : ℝ) / α + 1 by positivity)
  positivity

private theorem exp_neg_two_le_integral {s : ℝ} (hs : 0 ≤ s) :
    Real.exp (-2) ≤ ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-u)) (Ioi 1) := by
    have := Real.GammaIntegral_convergent (show 0 < s + 1 by linarith)
    refine IntegrableOn.mono_set ?_ (Ioi_subset_Ioi zero_le_one)
    simpa only [add_sub_cancel_right, mul_comm] using this
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 1 := Ioc_subset_Ioi_self
  have h0 : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ u ^ s * Real.exp (-u) := fun u (hu : 1 < u) ↦
    mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  calc Real.exp (-2) = ∫ _ in Ioc (1 : ℝ) 2, Real.exp (-2) := by
        rw [setIntegral_const, Real.volume_real_Ioc_of_le one_le_two]
        norm_num
    _ ≤ ∫ u in Ioc (1 : ℝ) 2, u ^ s * Real.exp (-u) := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hint.mono_set hsub)
          measurableSet_Ioc fun u hu ↦ ?_
        calc Real.exp (-2) = 1 * Real.exp (-2) := (one_mul _).symm
          _ ≤ u ^ s * Real.exp (-u) := mul_le_mul (Real.one_le_rpow hu.1.le hs)
              (Real.exp_le_exp.2 (neg_le_neg hu.2)) (Real.exp_pos _).le
              (Real.rpow_nonneg (by linarith [hu.1]) _)
    _ ≤ ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u) :=
        setIntegral_mono_set hint
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu using h0 u hu)
          (Eventually.of_forall hsub)

private theorem Gamma_le_integral_Ioi_one {s : ℝ} (hs : 0 ≤ s) :
    Real.Gamma (s + 1) ≤ (1 + Real.exp 2) * ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u) := by
  have hint : IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-u)) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (show 0 < s + 1 by linarith)
    simpa only [add_sub_cancel_right, mul_comm] using this
  have hΓ : Real.Gamma (s + 1) = ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-u) := by
    rw [Real.Gamma_eq_integral (show 0 < s + 1 by linarith)]
    simp only [add_sub_cancel_right, mul_comm]
  have hsplit : ∫ u in Ioi (0 : ℝ), u ^ s * Real.exp (-u) =
      (∫ u in Ioc (0 : ℝ) 1, u ^ s * Real.exp (-u)) +
        ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h01 : ∫ u in Ioc (0 : ℝ) 1, u ^ s * Real.exp (-u) ≤ 1 := by
    calc ∫ u in Ioc (0 : ℝ) 1, u ^ s * Real.exp (-u) ≤ ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (hint.mono_set Ioc_subset_Ioi_self)
            (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ ?_
          calc u ^ s * Real.exp (-u) ≤ 1 * 1 := mul_le_mul (Real.rpow_le_one hu.1.le hu.2 hs)
                (Real.exp_le_one_iff.2 (by linarith [hu.1])) (Real.exp_pos _).le zero_le_one
            _ = 1 := one_mul _
      _ = 1 := by rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one]; simp
  have h1 := mul_le_mul_of_nonneg_left (exp_neg_two_le_integral hs) (Real.exp_pos 2).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
  rw [hΓ, hsplit]
  linarith

/-- `ρ⁻²` is bounded on the unit disc and comparable to `‖z‖^{α-2}` outside it. -/
private theorem inv_massRadius_sq_bounds (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ M : ℝ, 0 < M ∧ (∀ z : ℂ, ‖z‖ < 1 → (massRadius μ z ^ 2)⁻¹ ≤ M) ∧
      ∀ z : ℂ, 1 ≤ ‖z‖ → M⁻¹ * ‖z‖ ^ (α - 2) ≤ (massRadius μ z ^ 2)⁻¹ ∧
        (massRadius μ z ^ 2)⁻¹ ≤ M * ‖z‖ ^ (α - 2) := by
  obtain ⟨_, A, _, hA, hρ⟩ := rpow_data hα hφ
  set b : ℝ := 2 ^ |α - 2| with hb
  have : 0 < b := by positivity
  set M : ℝ := A ^ 2 * b with hM
  have hM0 : 0 < M := by positivity
  set w : ℂ → ℝ := fun z ↦ (massRadius μ z ^ 2)⁻¹
  -- `ρ⁻² ≃ (1 + |z|)^{α - 2}`
  have hwb : ∀ z : ℂ, (A ^ 2)⁻¹ * (1 + ‖z‖) ^ (α - 2) ≤ w z ∧
      w z ≤ A ^ 2 * (1 + ‖z‖) ^ (α - 2) := by
    intro z
    have ht : 0 < 1 + ‖z‖ := by positivity
    set t := (1 + ‖z‖) ^ (1 - α / 2) with htdef
    have : 0 < t := Real.rpow_pos_of_pos ht _
    have e : (1 + ‖z‖) ^ (α - 2) = (t ^ 2)⁻¹ := by
      rw [htdef, ← Real.rpow_mul_natCast ht.le, ← Real.rpow_neg ht.le]
      congr 1
      push_cast
      ring
    obtain ⟨l, u⟩ := hρ z
    have hρ0 : 0 < massRadius μ z := lt_of_lt_of_le (by positivity) l
    rw [e]
    constructor
    · rw [← mul_inv, ← mul_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hρ0.le u 2)
    · have : (A⁻¹ * t) ^ 2 ≤ massRadius μ z ^ 2 := pow_le_pow_left₀ (by positivity) l 2
      have h := inv_anti₀ (by positivity) this
      rwa [mul_pow, mul_inv, inv_pow, inv_inv] at h
  -- comparison with `|z|^{α - 2}` for `|z| ≥ 1`
  have hcomp : ∀ z : ℂ, 1 ≤ ‖z‖ → M⁻¹ * ‖z‖ ^ (α - 2) ≤ w z ∧ w z ≤ M * ‖z‖ ^ (α - 2) := by
    intro z hz
    have hz0 : 0 < ‖z‖ := one_pos.trans_le hz
    have h1 : (1 + ‖z‖) / ‖z‖ ≤ (1 / 2 : ℝ)⁻¹ := by
      rw [div_le_iff₀ hz0]; norm_num; linarith
    have h2 : (1 / 2 : ℝ) ≤ (1 + ‖z‖) / ‖z‖ := by
      rw [le_div_iff₀ hz0]; linarith
    have h3 := MMO.ExMeasure.rpow_mem_of_mem_Icc (by norm_num) h2 h1 (α - 2)
    have e : (1 + ‖z‖) ^ (α - 2) = ((1 + ‖z‖) / ‖z‖) ^ (α - 2) * ‖z‖ ^ (α - 2) := by
      rw [← Real.mul_rpow (by positivity) hz0.le, div_mul_cancel₀ _ hz0.ne']
    have e2 : (1 / 2 : ℝ) ^ |α - 2| = b⁻¹ := by rw [hb, one_div, Real.inv_rpow two_pos.le]
    have e3 : ((1 / 2 : ℝ)⁻¹) ^ |α - 2| = b := by rw [hb, one_div, inv_inv]
    rw [e2, e3] at h3
    have : 0 ≤ ‖z‖ ^ (α - 2) := by positivity
    constructor
    · refine le_trans ?_ (hwb z).1
      rw [e, hM, mul_inv, mul_assoc]
      gcongr
      exact h3.1
    · refine (hwb z).2.trans ?_
      rw [e, hM, mul_assoc]
      gcongr
      exact h3.2
  refine ⟨M, hM0, fun z hz ↦ ?_, hcomp⟩
  have h2 : (1 + ‖z‖) ^ (α - 2) ≤ b := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg z])
      (le_abs_self _)).trans ?_
    exact Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg _)
  exact (hwb z).2.trans (by rw [hM]; gcongr)

/-- The norm of `zⁿ`: `c_{αn}² = ∫ |z|^{2n} e^{-|z|^α} dm / ρ² ≃ Γ(2n/α + 1)`, and its tails. -/
theorem fockNormSq_pow_bounds (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ∧
      C⁻¹ * Real.Gamma (2 * n / α + 1) ≤ fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ∧
      fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) ≤ C * Real.Gamma (2 * n / α + 1) ∧
      ∀ X : ℝ, 1 ≤ X →
        ∫ z in (ball (0 : ℂ) X)ᶜ, ‖z ^ n‖ ^ 2 * Real.exp (-2 * (‖z‖ ^ α / 2)) ∂sigmaMeasure μ ≤
          C * ∫ u in Ioi (X ^ α), u ^ (2 * n / α) * Real.exp (-u) := by
  obtain ⟨Cd, _, hd, _, _⟩ := rpow_data hα hφ
  obtain ⟨M, hM0, hsmall, hcomp⟩ := inv_massRadius_sq_bounds hα hφ
  set w : ℂ → ℝ := fun z ↦ (massRadius μ z ^ 2)⁻¹
  have hwm : Measurable w := (hd.continuous_massRadius.measurable.pow_const 2).inv
  have hw0 : ∀ z, 0 ≤ w z := fun z ↦ by positivity
  -- the integrals for `σ`
  have hσ : ∀ (s : Set ℂ), MeasurableSet s → ∀ f : ℂ → ℝ,
      ∫ z in s, f z ∂sigmaMeasure μ = ∫ z in s, w z * f z := by
    intro s hs f
    rw [sigmaMeasure, setIntegral_withDensity_eq_setIntegral_toReal_smul
      hwm.ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) f hs]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hw0 z)]
  refine ⟨max 1 (max (M * (1 + Real.exp 2) * (α / (2 * Real.pi)))
    ((M * Real.pi * Real.exp 2 + M * (2 * Real.pi / α)))), le_max_left _ _, fun n ↦ ?_⟩
  set C := max 1 (max (M * (1 + Real.exp 2) * (α / (2 * Real.pi)))
    ((M * Real.pi * Real.exp 2 + M * (2 * Real.pi / α))))
  set s : ℝ := 2 * n / α
  have hs0 : 0 ≤ s := by positivity
  set h : ℂ → ℝ := fun z ↦ ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α) with hh
  set k : ℂ → ℝ := fun z ↦ h z * ‖z‖ ^ (α - 2) with hk
  have hk0 : ∀ z, 0 ≤ k z := fun z ↦ by positivity
  have hh0 : ∀ z, 0 ≤ h z := fun z ↦ by positivity
  have hkint : Integrable k := integrable_pow hα n
  have eh : ∀ z : ℂ, ‖z ^ n‖ ^ 2 * Real.exp (-2 * (‖z‖ ^ α / 2)) = h z := by
    intro z
    rw [norm_pow, ← pow_mul, mul_comm n 2, hh]
    ring_nf
  -- domination
  set D : ℂ → ℝ := (ball (0 : ℂ) 1).indicator (fun _ ↦ M) with hD
  have hDint : Integrable D := by
    rw [hD, integrable_indicator_iff measurableSet_ball]
    exact integrableOn_const measure_ball_lt_top.ne
  have hdom : ∀ z, w z * h z ≤ D z + M * k z := by
    intro z
    rcases lt_or_ge ‖z‖ 1 with hz | hz
    · have hzb : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hz
      have h1 : h z ≤ 1 := by
        have := mul_le_mul (pow_le_one₀ (n := 2 * n) (norm_nonneg z) hz.le)
          (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (norm_nonneg z) α)))
          (Real.exp_pos _).le zero_le_one
        rwa [mul_one] at this
      have h4 : w z * h z ≤ M * 1 := mul_le_mul (hsmall z hz) h1 (hh0 z) hM0.le
      rw [hD, indicator_of_mem hzb]
      have := mul_nonneg hM0.le (hk0 z)
      linarith
    · have hzb : z ∉ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, not_lt]
      rw [hD, indicator_of_notMem hzb, zero_add]
      calc w z * h z ≤ M * ‖z‖ ^ (α - 2) * h z :=
            mul_le_mul_of_nonneg_right (hcomp z hz).2 (hh0 z)
        _ = M * k z := by rw [hk]; ring
  have hwh : Integrable fun z ↦ w z * h z := by
    refine (hDint.add (hkint.const_mul M)).mono'
      (hwm.mul (by fun_prop : Measurable h)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hw0 z) (hh0 z))]
    exact hdom z
  have hnorm : fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) = ∫ z, w z * h z := by
    rw [fockNormSq, ← setIntegral_univ, hσ _ MeasurableSet.univ, setIntegral_univ]
    simp_rw [eh]
  have hmem : MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) := by
    refine ⟨differentiable_pow n, ?_⟩
    have hmeas : AEStronglyMeasurable
        (fun z : ℂ ↦ z ^ n * (Real.exp (-(‖z‖ ^ α / 2)) : ℂ)) (sigmaMeasure μ) := by
      have : Measurable fun z : ℂ ↦ z ^ n * (Real.exp (-(‖z‖ ^ α / 2)) : ℂ) := by fun_prop
      exact this.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hmeas, sigmaMeasure,
      integrable_withDensity_iff hwm.ennreal_ofReal
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hwh.congr (Eventually.of_forall fun z ↦ ?_)
    simp only
    rw [ENNReal.toReal_ofReal (hw0 z), mul_comm, ← eh, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_natCast_mul]
    congr 3
    push_cast
    ring
  have hΓ := Real.Gamma_pos_of_pos (show 0 < s + 1 by linarith)
  have hexp : 1 ≤ Real.exp 2 * Real.Gamma (s + 1) := by
    have h1 : Real.exp (-2) ≤ Real.Gamma (s + 1) := by
      refine (exp_neg_two_le_integral hs0).trans ?_
      rw [Real.Gamma_eq_integral (show 0 < s + 1 by linarith)]
      simp only [add_sub_cancel_right, mul_comm (Real.exp _)]
      have hint : IntegrableOn (fun u : ℝ ↦ u ^ s * Real.exp (-u)) (Ioi 0) := by
        have := Real.GammaIntegral_convergent (show 0 < s + 1 by linarith)
        simpa only [add_sub_cancel_right, mul_comm] using this
      refine setIntegral_mono_set hint ?_ (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      exact mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 2).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h2
  have htail : ∀ X : ℝ, 1 ≤ X →
      (∫ z in (ball (0 : ℂ) X)ᶜ, w z * h z) ≤
          M * (2 * Real.pi / α) * ∫ u in Ioi (X ^ α), u ^ s * Real.exp (-u) ∧
        M⁻¹ * (2 * Real.pi / α) * (∫ u in Ioi (X ^ α), u ^ s * Real.exp (-u)) ≤
          ∫ z in (ball (0 : ℂ) X)ᶜ, w z * h z := by
    intro X hX
    have hz1 : ∀ z ∈ (ball (0 : ℂ) X)ᶜ, 1 ≤ ‖z‖ := fun z hz ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hz
      exact hX.trans hz
    have hI := integral_compl_ball_pow hα n (X := X) (by linarith)
    constructor
    · rw [mul_assoc, ← hI, ← integral_const_mul]
      refine setIntegral_mono_on hwh.integrableOn (hkint.const_mul M).integrableOn
        measurableSet_ball.compl fun z hz ↦ ?_
      calc w z * h z ≤ M * ‖z‖ ^ (α - 2) * h z :=
            mul_le_mul_of_nonneg_right (hcomp z (hz1 z hz)).2 (hh0 z)
        _ = M * k z := by rw [hk]; ring
    · rw [mul_assoc, ← hI, ← integral_const_mul]
      refine setIntegral_mono_on (hkint.const_mul M⁻¹).integrableOn hwh.integrableOn
        measurableSet_ball.compl fun z hz ↦ ?_
      calc M⁻¹ * k z = M⁻¹ * ‖z‖ ^ (α - 2) * h z := by rw [hk]; ring
        _ ≤ w z * h z := mul_le_mul_of_nonneg_right (hcomp z (hz1 z hz)).1 (hh0 z)
  have hC0 : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨hmem, ?_, ?_, fun X hX ↦ ?_⟩
  · have h1 := (htail 1 le_rfl).2
    rw [Real.one_rpow] at h1
    have h2 : ∫ z in (ball (0 : ℂ) 1)ᶜ, w z * h z ≤ ∫ z, w z * h z :=
      setIntegral_le_integral hwh (Eventually.of_forall fun z ↦ mul_nonneg (hw0 z) (hh0 z))
    have h3 := Gamma_le_integral_Ioi_one hs0
    have h4 : M * (1 + Real.exp 2) * (α / (2 * Real.pi)) ≤ C :=
      (le_max_left _ _).trans (le_max_right _ _)
    rw [hnorm, inv_mul_le_iff₀ hC0]
    set J := ∫ u in Ioi (1 : ℝ), u ^ s * Real.exp (-u)
    have hJ : 0 ≤ J := (Real.exp_pos _).le.trans (exp_neg_two_le_integral hs0)
    calc Real.Gamma (s + 1) ≤ (1 + Real.exp 2) * J := h3
      _ = M * (1 + Real.exp 2) * (α / (2 * Real.pi)) * (M⁻¹ * (2 * Real.pi / α) * J) := by
          field_simp
      _ ≤ C * ∫ z, w z * h z := mul_le_mul h4 (h1.trans h2) (by positivity) hC0.le
  · rw [hnorm]
    have h1 : ∫ z, w z * h z ≤ ∫ z, (D z + M * k z) :=
      integral_mono hwh (hDint.add (hkint.const_mul M)) hdom
    have h2 : ∫ z, D z = M * Real.pi := by
      rw [hD, integral_indicator_const _ measurableSet_ball, smul_eq_mul, mul_comm,
        Measure.real, Complex.volume_ball]
      simp
    have h3 : ∫ z, k z = 2 * Real.pi / α * Real.Gamma (s + 1) := integral_pow hα n
    rw [integral_add hDint (hkint.const_mul M), integral_const_mul, h2, h3] at h1
    have h4 : M * Real.pi * Real.exp 2 + M * (2 * Real.pi / α) ≤ C :=
      (le_max_right _ _).trans (le_max_right _ _)
    refine h1.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h4 hΓ.le))
    have h5 := mul_le_mul_of_nonneg_left hexp (show 0 ≤ M * Real.pi by positivity)
    rw [mul_one] at h5
    nlinarith
  · rw [hσ _ measurableSet_ball.compl]
    simp_rw [eh]
    refine (htail X hX).1.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      exact le_add_of_nonneg_left (by positivity)
    · refine setIntegral_nonneg measurableSet_Ioi fun u (hu : X ^ α < u) ↦ ?_
      have : 0 ≤ u := (Real.rpow_nonneg (by linarith) _).trans hu.le
      exact mul_nonneg (Real.rpow_nonneg this _) (Real.exp_pos _).le

/-- The dilation `z ↦ c z`, `‖c‖ = L^{1/α}`, maps `σ_L` to `σ`. -/
private theorem measurePreserving_mul (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {c : ℂ}
    (hc : ‖c‖ = L ^ α⁻¹) :
    MeasurePreserving (fun z : ℂ ↦ c * z) (sigmaMeasure (scaled L μ)) (sigmaMeasure μ) := by
  obtain ⟨Cd, _, hd, _, _⟩ := rpow_data hα hφ
  have hcpos : 0 < ‖c‖ := hc ▸ Real.rpow_pos_of_pos hL _
  have hc0 : c ≠ 0 := norm_pos_iff.1 hcpos
  set w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (massRadius μ z ^ 2)⁻¹
  have hwm : Measurable w :=
    (hd.continuous_massRadius.measurable.pow_const 2).inv.ennreal_ofReal
  have hwL : (fun z ↦ ENNReal.ofReal (massRadius (scaled L μ) z ^ 2)⁻¹) =
      fun z ↦ ENNReal.ofReal (‖c‖ ^ 2) * w (c * z) := by
    funext z
    rw [massRadius_scaled_mul hα hφ hL hc, ← ENNReal.ofReal_mul (by positivity), mul_pow,
      mul_inv, inv_pow, inv_inv]
  refine ⟨measurable_const_mul c, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
  have hg' : Measurable fun z ↦ g (c * z) := hg.comp (measurable_const_mul c)
  rw [lintegral_map hg (measurable_const_mul c), sigmaMeasure, sigmaMeasure, hwL,
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable fun z ↦ ENNReal.ofReal (‖c‖ ^ 2) * w (c * z) by fun_prop) hg',
    lintegral_withDensity_eq_lintegral_mul volume
      (show Measurable fun z ↦ ENNReal.ofReal (massRadius μ z ^ 2)⁻¹ from hwm) hg]
  simp only [Pi.mul_apply, mul_assoc]
  rw [lintegral_const_mul _ (by fun_prop : Measurable fun z ↦ w (c * z) * g (c * z)),
    lintegral_comp_mul hc0 (F := fun z ↦ ENNReal.ofReal (massRadius μ z ^ 2)⁻¹ * g z)
      (hwm.mul hg), ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

private theorem integral_comp_dilation (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {c : ℂ}
    (hc : ‖c‖ = L ^ α⁻¹) (g : ℂ → ℂ) :
    ∫ z, g (c * z) ∂sigmaMeasure (scaled L μ) = ∫ z, g z ∂sigmaMeasure μ := by
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ Real.rpow_pos_of_pos hL _)
  exact (measurePreserving_mul hα hφ hL hc).integral_comp
    (Homeomorph.mulLeft₀ c hc0).measurableEmbedding g

/-- Orthogonality of the monomials on a set invariant under rotations. -/
private theorem setIntegral_monomial_eq_zero (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {S : Set ℂ} (hS : MeasurableSet S)
    (hrot : ∀ u z : ℂ, ‖u‖ = 1 → (u * z ∈ S ↔ z ∈ S)) {m n : ℕ} (hmn : m ≠ n) :
    ∫ z in S, z ^ m * conj (z ^ n) * (Real.exp (-‖z‖ ^ α) : ℂ) ∂sigmaMeasure μ = 0 := by
  set F : ℂ → ℂ := fun z ↦ z ^ m * conj (z ^ n) * (Real.exp (-‖z‖ ^ α) : ℂ) with hF
  set k : ℝ := (m : ℝ) - n with hk
  have : k ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hmn)
  set u : ℂ := Complex.exp ((Real.pi / k : ℝ) * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hum : u ^ m * conj (u ^ n) = -1 := by
    rw [map_pow, hu, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      ← Complex.exp_pi_mul_I]
    congr 1
    have : ((m : ℂ) - n) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hmn)
    rw [hk]
    push_cast
    field_simp
    ring
  have hFu : ∀ z, S.indicator F (u * z) = -S.indicator F z := by
    intro z
    by_cases h : z ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hrot u z hu1).2 h)]
      simp only [hF, mul_pow, map_mul, norm_mul, hu1, one_mul]
      linear_combination (z ^ m * conj (z ^ n) * (Real.exp (-‖z‖ ^ α) : ℂ)) * hum
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hrot u z hu1).1 h), neg_zero]
  have h := integral_comp_dilation hα hφ one_pos (c := u) (by rw [hu1, Real.one_rpow])
    (S.indicator F)
  have h1 : scaled 1 μ = μ := by rw [scaled, ENNReal.ofReal_one, one_smul]
  simp_rw [hFu, h1] at h
  rw [integral_neg, integral_indicator hS] at h
  linear_combination -(1 / 2 : ℂ) * h

private theorem exp_weight (z : ℂ) :
    (Real.exp (-2 * (‖z‖ ^ α / 2)) : ℂ) = (Real.exp (-‖z‖ ^ α) : ℂ) := by
  congr 2; ring

/-- `f ḡ e^{-2φ}` is integrable for `f, g ∈ F²`. -/
private theorem integrable_fockInner {φ : ℂ → ℝ} {f g : ℂ → ℂ} (hf : MemFockSpace φ μ f)
    (hg : MemFockSpace φ μ g) :
    Integrable (fun z ↦ f z * conj (g z) * (Real.exp (-2 * φ z) : ℂ)) (sigmaMeasure μ) := by
  refine (hf.2.integrable_mul hg.2.star).congr (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.mul_apply, Pi.star_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
  rw [show -2 * φ z = -φ z + -φ z by ring, Real.exp_add]
  push_cast
  ring

/-- Completeness of the monomials in `F²`. -/
private theorem eq_zero_of_fockInner_monomial (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    (hmon : ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n))
    (hpos : ∀ n : ℕ, 0 < fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n))
    {f : ℂ → ℂ} (hf : MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ f)
    (h0 : ∀ n : ℕ, fockInner (fun z ↦ ‖z‖ ^ α / 2) μ f (fun z ↦ z ^ n) = 0) : f = 0 := by
  set a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 with ha
  have htay : ∀ z, HasSum (fun n ↦ a n * z ^ n) (f z) := by
    intro z
    have h := Complex.hasSum_taylorSeries_of_entire hf.1 0 z
    simpa only [sub_zero, smul_eq_mul, ha, mul_assoc, mul_comm (z ^ _)] using h
  suffices ∀ m, a m = 0 by
    funext z
    have h := htay z
    simp only [this, zero_mul] at h
    exact h.unique hasSum_zero
  intro m
  set v : ℂ → ℝ := fun z ↦ Real.exp (-‖z‖ ^ α) with hv
  have hv0 : ∀ z, 0 ≤ v z := fun z ↦ (Real.exp_pos _).le
  have hvc : Continuous v := Real.continuous_exp.comp
    (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le).neg
  have hvint : Integrable v (sigmaMeasure μ) := by
    have h := (integrable_fockInner (hmon 0) (hmon 0)).norm
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [pow_zero, map_one, one_mul, exp_weight, Complex.norm_real, hv,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hball : ∀ R : ℕ, ∫ z in ball (0 : ℂ) R, f z * conj (z ^ m) * (v z : ℂ) ∂sigmaMeasure μ =
      a m * ((∫ z in ball (0 : ℂ) R, ‖z‖ ^ (2 * m) * v z ∂sigmaMeasure μ : ℝ) : ℂ) := by
    intro R
    set F : ℕ → ℂ → ℂ := fun n z ↦ a n * (z ^ n * conj (z ^ m) * (v z : ℂ)) with hF
    have hbound : ∀ n, ∀ z ∈ ball (0 : ℂ) R,
        ‖F n z‖ ≤ ‖a n * (R : ℂ) ^ n‖ * (R : ℝ) ^ m * v z := by
      intro n z hz
      have hz' : ‖z‖ ≤ R := (mem_ball_zero_iff.1 hz).le
      simp only [hF, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (hv0 z), Complex.norm_natCast]
      rw [← mul_assoc, ← mul_assoc]
      gcongr
    have hFint : ∀ n, IntegrableOn (F n) (ball 0 R) (sigmaMeasure μ) := by
      intro n
      refine (hvint.const_mul (‖a n * (R : ℂ) ^ n‖ * (R : ℝ) ^ m)).integrableOn.mono'
        ?_ ?_
      · have : Continuous (F n) := by
          have := hvc
          fun_prop
        exact this.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using hbound n z hz
    have hsum : Summable fun n ↦ ∫ z in ball (0 : ℂ) R, ‖F n z‖ ∂sigmaMeasure μ := by
      have h1 : Summable fun n ↦ ‖a n * (R : ℂ) ^ n‖ := (htay R).summable.norm
      refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (h1.mul_right ((R : ℝ) ^ m * ∫ z, v z ∂sigmaMeasure μ))
      calc ∫ z in ball (0 : ℂ) R, ‖F n z‖ ∂sigmaMeasure μ
          ≤ ∫ z in ball (0 : ℂ) R, ‖a n * (R : ℂ) ^ n‖ * (R : ℝ) ^ m * v z ∂sigmaMeasure μ :=
            setIntegral_mono_on (hFint n).norm (hvint.const_mul _).integrableOn
              measurableSet_ball (hbound n)
        _ ≤ ‖a n * (R : ℂ) ^ n‖ * (R : ℝ) ^ m * ∫ z, v z ∂sigmaMeasure μ := by
            rw [integral_const_mul]
            exact mul_le_mul_of_nonneg_left
              (setIntegral_le_integral hvint (Eventually.of_forall hv0)) (by positivity)
        _ = _ := mul_assoc _ _ _
    have h := hasSum_integral_of_summable_integral_norm hFint hsum
    have e : ∀ z, ∑' n, F n z = f z * conj (z ^ m) * (v z : ℂ) := by
      intro z
      rw [← (((htay z).mul_right (conj (z ^ m))).mul_right (v z : ℂ)).tsum_eq]
      exact tsum_congr fun n ↦ by simp only [hF]; ring
    simp_rw [e] at h
    rw [← h.tsum_eq, tsum_eq_single m]
    · simp only [hF]
      rw [integral_const_mul, ← integral_complex_ofReal]
      congr 2
      funext z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm m 2]
      push_cast
      ring
    · intro n hn
      simp only [hF]
      rw [integral_const_mul, setIntegral_monomial_eq_zero hα hφ measurableSet_ball
        (fun u z hu ↦ by simp only [mem_ball_zero_iff, norm_mul, hu, one_mul]) hn, mul_zero]
  have hmono : Monotone fun R : ℕ ↦ ball (0 : ℂ) R := fun _ _ h ↦
    ball_subset_ball (Nat.cast_le.2 h)
  have hU : ⋃ R : ℕ, ball (0 : ℂ) R = univ := iUnion_ball_nat 0
  have hlim : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E),
      Integrable g (sigmaMeasure μ) →
      Tendsto (fun R : ℕ ↦ ∫ z in ball (0 : ℂ) R, g z ∂sigmaMeasure μ) atTop
        (𝓝 (∫ z, g z ∂sigmaMeasure μ)) := by
    intro E _ _ g hg
    have h := tendsto_setIntegral_of_monotone (μ := sigmaMeasure μ) (f := g)
      (fun R : ℕ ↦ measurableSet_ball (x := (0 : ℂ)) (ε := R)) hmono
      (by rw [hU]; exact hg.integrableOn)
    rwa [hU, setIntegral_univ] at h
  have hint1 : Integrable (fun z ↦ f z * conj (z ^ m) * (v z : ℂ)) (sigmaMeasure μ) := by
    simpa only [exp_weight, hv] using integrable_fockInner hf (hmon m)
  have hint2 : Integrable (fun z ↦ ‖z‖ ^ (2 * m) * v z) (sigmaMeasure μ) := by
    refine (integrable_fockInner (hmon m) (hmon m)).norm.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [exp_weight, hv, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  have hN : ∫ z, ‖z‖ ^ (2 * m) * v z ∂sigmaMeasure μ =
      fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ m) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [hv, norm_pow]
    ring_nf
  have h1 := hlim _ hint1
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp (hlim _ hint2)).const_mul (a m)
  have h3 : ∫ z, f z * conj (z ^ m) * (v z : ℂ) ∂sigmaMeasure μ = 0 := by
    have := h0 m
    simpa only [fockInner, exp_weight, hv] using this
  rw [h3] at h1
  simp_rw [hball] at h1
  have h4 := tendsto_nhds_unique h2 h1
  rw [hN] at h4
  exact (mul_eq_zero.1 h4).resolve_right (Complex.ofReal_ne_zero.2 (hpos m).ne')

/-- The monomials `(L^{1/α} z)ⁿ / cₙ` form an orthonormal basis of `F²_{Lφ}`. -/
theorem isFockBasis_rpow' (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ (c : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, C⁻¹ * √(Real.Gamma (2 * n / α + 1)) ≤ c n ∧
        c n ≤ C * √(Real.Gamma (2 * n / α + 1))) ∧
      ∀ L : ℝ, 0 < L → IsFockBasis (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ)
        fun n z ↦ (((L ^ α⁻¹ : ℝ) : ℂ) * z) ^ n / (c n : ℂ) := by
  obtain ⟨C, hC1, hC⟩ := fockNormSq_pow_bounds hα hφ
  have hC0 : 0 < C := one_pos.trans_le hC1
  set N : ℕ → ℝ := fun n ↦ fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)
  have hΓ : ∀ n : ℕ, 0 < Real.Gamma (2 * n / α + 1) := fun n ↦
    Real.Gamma_pos_of_pos (by positivity)
  have hmon : ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) := fun n ↦ (hC n).1
  have hN : ∀ n, 0 < N n := fun n ↦
    lt_of_lt_of_le (mul_pos (inv_pos.2 hC0) (hΓ n)) (hC n).2.1
  refine ⟨fun n ↦ √(N n), √C, Real.sqrt_pos.2 hC0, fun n ↦ ⟨?_, ?_⟩, fun L hL ↦ ?_⟩
  · rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 hC0.le)]
    exact Real.sqrt_le_sqrt (hC n).2.1
  · rw [← Real.sqrt_mul hC0.le]
    exact Real.sqrt_le_sqrt (hC n).2.2.1
  set l : ℝ := L ^ α⁻¹
  have hl0 : 0 < l := Real.rpow_pos_of_pos hL _
  have hlc : ‖(l : ℂ)‖ = L ^ α⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hl0.le]
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
  have hwt : ∀ z : ℂ, L * (‖z‖ ^ α / 2) = ‖(l : ℂ) * z‖ ^ α / 2 := by
    intro z
    rw [norm_mul, hlc, Real.mul_rpow (Real.rpow_nonneg hL.le _) (norm_nonneg _),
      ← Real.rpow_mul hL.le, inv_mul_cancel₀ hα.ne', Real.rpow_one, mul_div_assoc]
  have hmp := measurePreserving_mul hα hφ hL hlc
  have hemb : MeasurableEmbedding fun z : ℂ ↦ (l : ℂ) * z :=
    (Homeomorph.mulLeft₀ (l : ℂ) hlC).measurableEmbedding
  have hmem : ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (MemFockSpace (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ) (fun z ↦ g ((l : ℂ) * z)) ↔
        MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ g) := by
    intro g hg
    have h := hemb.memLp_map_measure_iff (p := 2) (μ := sigmaMeasure (scaled L μ))
      (g := fun z ↦ g z * (Real.exp (-(‖z‖ ^ α / 2)) : ℂ))
    rw [hmp.map_eq] at h
    simp only [MemFockSpace, hwt]
    exact ⟨fun hh ↦ ⟨hg, h.2 hh.2⟩,
      fun hh ↦ ⟨hg.comp (differentiable_id.const_mul _), h.1 hh.2⟩⟩
  have hinner : ∀ f g : ℂ → ℂ, fockInner (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ)
      (fun z ↦ f ((l : ℂ) * z)) (fun z ↦ g ((l : ℂ) * z)) =
      fockInner (fun z ↦ ‖z‖ ^ α / 2) μ f g := by
    intro f g
    simp only [fockInner, hwt]
    exact integral_comp_dilation hα hφ hL hlc
      (fun z ↦ f z * conj (g z) * (Real.exp (-2 * (‖z‖ ^ α / 2)) : ℂ))
  have hdiv : ∀ (f g : ℂ → ℂ) (a b : ℝ), fockInner (fun z ↦ ‖z‖ ^ α / 2) μ
      (fun z ↦ f z / (a : ℂ)) (fun z ↦ g z / (b : ℂ)) =
      ((a : ℂ) * b)⁻¹ * fockInner (fun z ↦ ‖z‖ ^ α / 2) μ f g := by
    intro f g a b
    rw [fockInner, fockInner, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [map_div₀, Complex.conj_ofReal, mul_inv]
    ring
  have hd : ∀ n : ℕ, Differentiable ℂ fun z : ℂ ↦ z ^ n / (√(N n) : ℂ) := fun n ↦
    (differentiable_pow n).div_const _
  refine ⟨fun n ↦ (hmem _ (hd n)).2 ?_, fun m n ↦ ?_, fun F hF h0 ↦ ?_⟩
  · have := (hmon n).const_mul (√(N n) : ℂ)⁻¹
    simpa only [div_eq_inv_mul] using this
  · rw [hinner (fun z ↦ z ^ m / (√(N m) : ℂ)) (fun z ↦ z ^ n / (√(N n) : ℂ)), hdiv]
    split_ifs with h
    · subst h
      rw [fockInner_self, ← Complex.ofReal_mul, Real.mul_self_sqrt (hN m).le,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hN m).ne')]
    · have := setIntegral_monomial_eq_zero hα hφ MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl) h
      rw [setIntegral_univ] at this
      simp only [fockInner, exp_weight]
      rw [this, mul_zero]
  · set f : ℂ → ℂ := fun z ↦ F ((l : ℂ)⁻¹ * z) with hf
    have hFf : F = fun z ↦ f ((l : ℂ) * z) := by
      funext z
      rw [hf]
      simp only [inv_mul_cancel_left₀ hlC]
    have hfd : Differentiable ℂ f := hF.1.comp (differentiable_id.const_mul _)
    have hfm : MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ f := (hmem f hfd).1 (hFf ▸ hF)
    have hf0 : f = 0 := by
      refine eq_zero_of_fockInner_monomial hα hφ hmon hN hfm fun n ↦ ?_
      have h1 := h0 n
      rw [hFf, hinner f (fun z ↦ z ^ n / (√(N n) : ℂ))] at h1
      have h2 := hdiv f (fun z ↦ z ^ n) 1 (√(N n))
      simp only [Complex.ofReal_one, div_one, one_mul] at h2
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hN n)).ne'))
    rw [hFf, hf0]
    rfl

/-- The integral of `‖w‖^{2n} e^{-‖w‖^α}` over a set is at most the norm of `wⁿ`. -/
private theorem setIntegral_norm_pow_le_fockNormSq {n : ℕ}
    (hmon : MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)) (S : Set ℂ) :
    ∫ w in S, ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α) ∂sigmaMeasure μ ≤
      fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) := by
  have eh : ∀ w : ℂ,
      ‖w ^ n‖ ^ 2 * Real.exp (-2 * (‖w‖ ^ α / 2)) = ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α) := by
    intro w
    rw [norm_pow, ← pow_mul, mul_comm n 2]
    ring_nf
  have hint : Integrable (fun w : ℂ ↦ ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α))
      (sigmaMeasure μ) := by
    refine (integrable_fockInner hmon hmon).norm.congr (Eventually.of_forall fun w ↦ ?_)
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [← eh, sq]
  have : fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) =
      ∫ w, ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α) ∂sigmaMeasure μ :=
    integral_congr_ae (Eventually.of_forall eh)
  rw [this]
  exact setIntegral_le_integral hint (Eventually.of_forall fun _ ↦ by positivity)

/-- The bound for one term of the series in the proof of the fast decay. -/
private theorem term_bound {D x X b G N T : ℝ} (hD1 : 1 ≤ D) (hx0 : 0 ≤ x) (hb : 0 ≤ b)
    (hG : 0 < G) (hNl : D⁻¹ * G ≤ N) (hTN : T ≤ N)
    (hTX : T ≤ D * (2 ^ (b + 1) * Real.exp (-X / 2) * G)) :
    x ^ b * (T / N ^ 2) ≤ 2 * D ^ 3 * Real.exp (-X / 4) * ((Real.exp 1 * x) ^ b / G) := by
  have hD0 : 0 < D := one_pos.trans_le hD1
  have hex : (Real.exp 1 * x) ^ (b) = Real.exp (b) * x ^ (b) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hx0, Real.exp_one_rpow]
  have hxp : 0 ≤ x ^ (b) := Real.rpow_nonneg hx0 _
  have hN : 0 < N := lt_of_lt_of_le (mul_pos (inv_pos.2 hD0) hG) hNl
  rw [hex]
  rcases le_or_gt (b) (X / 4) with h | h
  · have h2 : (2 : ℝ) ^ (b + 1) * Real.exp (-X / 2) ≤ 2 * Real.exp (-X / 4) := by
      have h3 : (2 : ℝ) ^ (b) ≤ Real.exp (X / 4) := by
        refine le_trans ?_ (Real.exp_le_exp.2 h)
        rw [← Real.exp_one_rpow]
        exact Real.rpow_le_rpow two_pos.le
          (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by positivity)
      rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm _ (2 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      ring_nf
    have h4 : T / N ^ 2 ≤ 2 * D ^ 3 * Real.exp (-X / 4) / G := by
      calc T / N ^ 2 ≤ D * (2 * Real.exp (-X / 4) * G) / (D⁻¹ * G) ^ 2 := by
            refine div_le_div₀ (by positivity) (hTX.trans ?_) (by positivity)
              (pow_le_pow_left₀ (by positivity) hNl 2)
            gcongr
        _ = 2 * D ^ 3 * Real.exp (-X / 4) / G := by
            field_simp
    calc x ^ (b) * (T / N ^ 2)
        ≤ x ^ (b) * (2 * D ^ 3 * Real.exp (-X / 4) / G) :=
          mul_le_mul_of_nonneg_left h4 hxp
      _ = 2 * D ^ 3 * Real.exp (-X / 4) * (1 * x ^ (b) / G) := by ring
      _ ≤ 2 * D ^ 3 * Real.exp (-X / 4) * (Real.exp (b) * x ^ (b) / G) := by
          gcongr
          exact Real.one_le_exp (by positivity)
  · have h4 : T / N ^ 2 ≤ D / G := by
      calc T / N ^ 2 ≤ N / N ^ 2 := by gcongr
        _ = 1 / N := by field_simp
        _ ≤ 1 / (D⁻¹ * G) :=
            one_div_le_one_div_of_le (mul_pos (inv_pos.2 hD0) (hG)) hNl
        _ = D / G := by rw [one_div, mul_inv, inv_inv, div_eq_mul_inv]
    have h5 : D ≤ 2 * D ^ 3 := by
      have : D ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
      linarith [pow_pos hD0 3]
    have h6 : 1 ≤ Real.exp (-X / 4) * Real.exp (b) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc x ^ (b) * (T / N ^ 2) ≤ x ^ (b) * (D / G) :=
          mul_le_mul_of_nonneg_left h4 hxp
      _ = D * 1 * (x ^ (b) / G) := by ring
      _ ≤ 2 * D ^ 3 * (Real.exp (-X / 4) * Real.exp (b)) * (x ^ (b) / G) := by
          gcongr
      _ = _ := by ring

/-- The norm of a power series outside a disc is bounded by the sum of the norms of its terms. -/
private theorem lintegral_norm_tsum_sq_le (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    (hmon : ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n))
    (a : ℕ → ℂ) (ha : ∀ w : ℂ, Summable fun n ↦ a n * conj w ^ n) (Y : ℝ)
    (T : ℕ → ℝ)
    (hT : ∀ n, T n = ∫ z in (ball (0 : ℂ) Y)ᶜ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)
      ∂sigmaMeasure μ)
    (hsum : Summable fun n ↦ ‖a n‖ ^ 2 * T n) :
    ∫⁻ w in (ball (0 : ℂ) Y)ᶜ,
        ENNReal.ofReal (‖∑' n, a n * conj w ^ n‖ ^ 2 * Real.exp (-‖w‖ ^ α)) ∂sigmaMeasure μ ≤
      ENNReal.ofReal (∑' n, ‖a n‖ ^ 2 * T n) := by
  set S : Set ℂ := (ball (0 : ℂ) Y)ᶜ with hS
  have hSm : MeasurableSet S := measurableSet_ball.compl
  set v : ℂ → ℝ := fun z ↦ Real.exp (-‖z‖ ^ α) with hv
  have hvc : Continuous v := Real.continuous_exp.comp
    (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le).neg
  set G : ℕ → ℂ → ℝ := fun N w ↦ ‖∑ n ∈ Finset.range N, a n * conj w ^ n‖ ^ 2 * v w with hG
  have hGc : ∀ N, Continuous (G N) := fun N ↦ by
    have := hvc
    fun_prop
  have hGlim : ∀ w, Tendsto (fun N ↦ ENNReal.ofReal (G N w)) atTop
      (𝓝 (ENNReal.ofReal (‖∑' n, a n * conj w ^ n‖ ^ 2 * v w))) := fun w ↦
    ENNReal.tendsto_ofReal ((((ha w).hasSum.tendsto_sum_nat).norm.pow 2).mul_const _)
  have hint : ∀ m n : ℕ, Integrable
      (fun z ↦ z ^ m * conj (z ^ n) * (v z : ℂ)) (sigmaMeasure μ) := by
    intro m n
    refine (integrable_fockInner (hmon m) (hmon n)).congr (Eventually.of_forall fun z ↦ ?_)
    simp only [hv]
    congr 3
    ring
  have hGint : ∀ N, ∫ w in S, (G N w : ℂ) ∂sigmaMeasure μ =
      ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * T n : ℝ) : ℂ) := by
    intro N
    have e : ∀ w, (G N w : ℂ) = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (a n * conj (a m)) * (w ^ m * conj (w ^ n) * (v w : ℂ)) := by
      intro w
      simp only [hG, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [map_mul, map_pow, Complex.conj_conj]
      ring
    simp_rw [e]
    have hi : ∀ n m : ℕ, Integrable (fun w ↦ (a n * conj (a m)) *
        (w ^ m * conj (w ^ n) * (v w : ℂ))) ((sigmaMeasure μ).restrict S) := fun n m ↦
      ((hint m n).const_mul _).restrict
    rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hi n m,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ hi n m, Finset.sum_eq_single n]
    · rw [integral_const_mul, Complex.mul_conj', hT, Complex.ofReal_mul, Complex.ofReal_pow,
        ← integral_complex_ofReal]
      congr 2
      funext w
      rw [Complex.mul_conj', norm_pow]
      simp only [hv, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [← pow_mul, mul_comm n 2]
    · intro m _ hmn
      rw [integral_const_mul, setIntegral_monomial_eq_zero hα hφ hSm
        (fun u z hu ↦ by simp only [hS, mem_compl_iff, mem_ball_zero_iff, norm_mul, hu, one_mul])
        hmn, mul_zero]
    · exact fun h ↦ absurd hn h
  have hGi : ∀ N, IntegrableOn (G N) S (sigmaMeasure μ) := by
    intro N
    have hi : Integrable (fun w ↦ (G N w : ℂ)) (sigmaMeasure μ) := by
      have e : (fun w ↦ (G N w : ℂ)) = fun w ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (a n * conj (a m)) * (w ^ m * conj (w ^ n) * (v w : ℂ)) := by
        funext w
        simp only [hG, Complex.ofReal_mul, Complex.ofReal_pow]
        rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp only [map_mul, map_pow, Complex.conj_conj]
        ring
      rw [e]
      exact integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
        (hint m n).const_mul _
    exact hi.re.integrableOn
  have hT0 : ∀ n, 0 ≤ ‖a n‖ ^ 2 * T n := fun n ↦ by
    rw [hT]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ by positivity)
  have hG0 : ∀ N w, 0 ≤ G N w := fun N w ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hGle : ∀ N, ∫⁻ w in S, ENNReal.ofReal (G N w) ∂sigmaMeasure μ ≤
      ENNReal.ofReal (∑' n, ‖a n‖ ^ 2 * T n) := by
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi N) (Eventually.of_forall (hG0 N))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hGint N
    rw [integral_complex_ofReal, Complex.ofReal_inj] at h
    rw [h]
    exact hsum.sum_le_tsum _ fun n _ ↦ hT0 n
  calc ∫⁻ w in S, ENNReal.ofReal (‖∑' n, a n * conj w ^ n‖ ^ 2 * v w) ∂sigmaMeasure μ
      = ∫⁻ w in S, liminf (fun N ↦ ENNReal.ofReal (G N w)) atTop ∂sigmaMeasure μ :=
        lintegral_congr fun w ↦ (hGlim w).liminf_eq.symm
    _ ≤ liminf (fun N ↦ ∫⁻ w in S, ENNReal.ofReal (G N w) ∂sigmaMeasure μ) atTop :=
        lintegral_liminf_le fun N ↦ (hGc N).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal (∑' n, ‖a n‖ ^ 2 * T n) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hGle)

/-- The kernels of the weights `L |z|^α / 2` have fast `L²` off-diagonal decay. -/
theorem hasFastDecay_rpow' (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    {K : ℝ → ℂ → ℂ → ℂ}
    (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ) (K L)) :
    HasFastDecay (fun z ↦ ‖z‖ ^ α / 2) μ K := by
  intro C r hC hr z₀
  obtain ⟨Cd, _, hd, _, _⟩ := rpow_data hα hφ
  obtain ⟨D, hD1, hD⟩ := fockNormSq_pow_bounds hα hφ
  obtain ⟨c, B, _, _, hbasis⟩ := isFockBasis_rpow' hα hφ
  set β : ℝ := 2 / α
  have hβ : 0 < β := by positivity
  obtain ⟨M, hM0, hM⟩ := tsum_rpow_div_Gamma_le hβ
  have hD0 : 0 < D := one_pos.trans_le hD1
  set N : ℕ → ℝ := fun n ↦ fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) with hNdef
  have eβ : ∀ n : ℕ, 2 * (n : ℝ) / α = β * n := fun n ↦ by ring
  set Γ : ℕ → ℝ := fun n ↦ Real.Gamma (β * n + 1)
  have hΓ : ∀ n : ℕ, 0 < Γ n := fun n ↦ Real.Gamma_pos_of_pos (by positivity)
  have hmon : ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) := fun n ↦ (hD n).1
  have hNl : ∀ n, D⁻¹ * Γ n ≤ N n := fun n ↦ by
    have := (hD n).2.1
    rwa [eβ] at this
  have hN : ∀ n, 0 < N n := fun n ↦ lt_of_lt_of_le (mul_pos (inv_pos.2 hD0) (hΓ n)) (hNl n)
  -- the constants `c n` are the norms of the monomials
  have hc2 : ∀ n, ((c n : ℂ) * (c n : ℂ)) = (N n : ℂ) := by
    intro n
    have h1 := (hbasis 1 one_pos).orthonormal n n
    have hsc : scaled 1 μ = μ := by rw [scaled, ENNReal.ofReal_one, one_smul]
    simp only [Real.one_rpow, Complex.ofReal_one, one_mul, hsc, ite_true] at h1
    have h2 : fockInner (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n / (c n : ℂ))
        (fun z ↦ z ^ n / (c n : ℂ)) = ((c n : ℂ) * c n)⁻¹ * (N n : ℂ) := by
      rw [hNdef]
      simp only
      rw [← fockInner_self, fockInner, fockInner, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [map_div₀, Complex.conj_ofReal, mul_inv]
      ring
    rw [h2] at h1
    have h3 : (c n : ℂ) * c n ≠ 0 := by
      intro h
      rw [h, inv_zero, zero_mul] at h1
      exact zero_ne_one h1
    rwa [inv_mul_eq_one₀ h3] at h1
  set r₀ : ℝ := ‖z₀‖ + r * massRadius μ z₀
  have hρ0 : 0 < massRadius μ z₀ := hd.massRadius_pos z₀
  have : 0 ≤ r₀ := by positivity
  set A : ℝ := 4 * (C + 1 + 2 * Real.exp 1 * r₀ ^ α) with hA
  have hA0 : 0 ≤ A := by positivity
  set R' : ℝ := max 1 (A ^ α⁻¹)
  have hR'1 : 1 ≤ R' := le_max_left _ _
  have hR'0 : 0 < R' := one_pos.trans_le hR'1
  have hR'α : A ≤ R' ^ α := by
    calc A = (A ^ α⁻¹) ^ α := by
          rw [← Real.rpow_mul hA0, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ R' ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) (le_max_right _ _) hα.le
  set E : ℝ := 2 * D ^ 3 * M with hE
  have hE0 : 0 < E := by positivity
  refine ⟨(‖z₀‖ + R') / massRadius μ z₀, max 1 (Real.log E), by positivity,
    lt_of_lt_of_le one_pos (le_max_left _ _), fun L hL z hz ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  set l : ℝ := L ^ α⁻¹ with hl
  have hl0 : 0 < l := Real.rpow_pos_of_pos hL0 _
  have hlc : ‖(l : ℂ)‖ = L ^ α⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hl0.le]
  set x : ℝ := L * ‖z‖ ^ α
  have hx0 : 0 ≤ x := by positivity
  set X : ℝ := L * R' ^ α
  set Y : ℝ := l * R' with hY
  have hYα : Y ^ α = X := by
    rw [hY, Real.mul_rpow hl0.le hR'0.le, hl, ← Real.rpow_mul hL0.le, inv_mul_cancel₀ hα.ne',
      Real.rpow_one]
  have : 1 ≤ X := one_le_mul_of_one_le_of_one_le hL1 (Real.one_le_rpow hR'1 hα.le)
  have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hL1 (inv_nonneg.2 hα.le)) hR'1
  set t : ℂ := (l : ℂ) * z with ht
  set a : ℕ → ℂ := fun n ↦ t ^ n / (N n : ℂ) with ha
  have hpow : ∀ (q : ℝ), 0 ≤ q → ∀ n : ℕ, (q ^ β⁻¹) ^ (β * n) = q ^ n := fun q hq n ↦ by
    rw [← Real.rpow_mul hq, inv_mul_cancel_left₀ hβ.ne', Real.rpow_natCast]
  have hasum : ∀ w : ℂ, Summable fun n ↦ a n * conj w ^ n := by
    intro w
    set q : ℝ := ‖t‖ * ‖w‖ with hq
    have hq0 : 0 ≤ q := by positivity
    refine Summable.of_norm_bounded
      ((hM _ (Real.rpow_nonneg hq0 β⁻¹)).1.mul_left D) fun n ↦ ?_
    rw [hpow q hq0, norm_mul, norm_div, norm_pow, norm_pow, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (hN n).le, div_mul_eq_mul_div, ← mul_pow, ← hq]
    calc q ^ n / N n ≤ q ^ n / (D⁻¹ * Γ n) :=
          div_le_div_of_nonneg_left (pow_nonneg hq0 _) (mul_pos (inv_pos.2 hD0) (hΓ n)) (hNl n)
      _ = D * (q ^ n / Γ n) := by rw [div_mul_eq_div_div, div_inv_eq_mul]; ring
  set T : ℕ → ℝ := fun n ↦ ∫ w in (ball (0 : ℂ) Y)ᶜ, ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α)
    ∂sigmaMeasure μ
  have eh : ∀ (n : ℕ) (w : ℂ),
      ‖w ^ n‖ ^ 2 * Real.exp (-2 * (‖w‖ ^ α / 2)) = ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α) := by
    intro n w
    rw [norm_pow, ← pow_mul, mul_comm n 2]
    ring_nf
  have hT0 : ∀ n, 0 ≤ T n := fun n ↦ integral_nonneg fun _ ↦ by positivity
  have hTN : ∀ n, T n ≤ N n := fun n ↦
    setIntegral_norm_pow_le_fockNormSq (hmon n) _
  have hTX : ∀ n, T n ≤ D * (2 ^ (β * n + 1) * Real.exp (-X / 2) * Γ n) := by
    intro n
    have h1 := (hD n).2.2.2 Y hY1
    simp_rw [eh, hYα, eβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (integral_Ioi_rpow_mul_exp_neg_le (by positivity) (by positivity)) hD0.le)
  have hterm : ∀ n, ‖a n‖ ^ 2 * T n ≤
      2 * D ^ 3 * Real.exp (-X / 4) * ((Real.exp 1 * x) ^ (β * n) / Γ n) := by
    intro n
    have htn : (‖t‖ ^ n) ^ 2 = x ^ (β * n) := by
      have : x = (‖t‖ ^ 2) ^ β⁻¹ := by
        have e1 : β⁻¹ = α / 2 := by rw [inv_div]
        rw [e1, ← Real.rpow_natCast ‖t‖, ← Real.rpow_mul (norm_nonneg _)]
        rw [show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring, ht, norm_mul, hlc,
          Real.mul_rpow (Real.rpow_nonneg hL0.le _) (norm_nonneg _), ← Real.rpow_mul hL0.le,
          inv_mul_cancel₀ hα.ne', Real.rpow_one]
      rw [this, hpow _ (sq_nonneg _), ← pow_mul, ← pow_mul, mul_comm]
    have han : ‖a n‖ ^ 2 * T n = x ^ (β * n) * (T n / N n ^ 2) := by
      rw [ha]
      simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hN n).le]
      rw [div_pow, htn]
      ring
    rw [han]
    exact term_bound hD1 hx0 (by positivity) (hΓ n) (hNl n) (hTN n) (hTX n)
  have hex0 : 0 ≤ Real.exp 1 * x := by positivity
  obtain ⟨hs, hsle⟩ := hM ((Real.exp 1 * x)) hex0
  have hmaj := hs.mul_left (2 * D ^ 3 * Real.exp (-X / 4))
  have hsum : Summable fun n ↦ ‖a n‖ ^ 2 * T n :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hT0 n)) hterm hmaj
  have htot : ∑' n, ‖a n‖ ^ 2 * T n ≤ Real.exp (-(C * L)) := by
    have h1 : ∑' n, ‖a n‖ ^ 2 * T n ≤ E * Real.exp (-X / 4 + 2 * (Real.exp 1 * x)) := by
      refine (hsum.tsum_le_tsum hterm hmaj).trans ?_
      rw [tsum_mul_left, Real.exp_add, hE]
      refine (mul_le_mul_of_nonneg_left hsle (by positivity)).trans_eq ?_
      ring
    have hzr : ‖z‖ ≤ r₀ := by
      have h2 : ‖z - z₀‖ < r * massRadius μ z₀ := by
        rw [← dist_eq_norm]; exact hz
      have := norm_le_norm_add_norm_sub' z z₀
      linarith
    have hxr : x ≤ L * r₀ ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hzr hα.le) hL0.le
    have hXA : L * A ≤ X := mul_le_mul_of_nonneg_left hR'α hL0.le
    have hexpo : -X / 4 + 2 * (Real.exp 1 * x) ≤ -(C * L) - L := by
      have := mul_le_mul_of_nonneg_left hxr (Real.exp_pos 1).le
      rw [hA] at hXA
      nlinarith
    have hEL : E ≤ Real.exp L := by
      rw [← Real.log_le_iff_le_exp hE0]
      exact (le_max_right _ _).trans hL
    refine h1.trans ?_
    calc E * Real.exp (-X / 4 + 2 * (Real.exp 1 * x))
        ≤ Real.exp L * Real.exp (-(C * L) - L) :=
          mul_le_mul hEL (Real.exp_le_exp.2 hexpo) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(C * L)) := by rw [← Real.exp_add]; ring_nf
  -- the kernel
  have hker : ∀ ζ : ℂ, K L z ζ = ∑' n, a n * conj ((l : ℂ) * ζ) ^ n := by
    intro ζ
    rw [← IsFockBasis.covKernel_eq (hφ.const_mul hL0) (hbasis L hL0) (hK L hL0), covKernel]
    refine tsum_congr fun n ↦ ?_
    rw [ha]
    simp only [← hl, ← ht, map_div₀, map_pow, Complex.conj_ofReal]
    rw [← hc2]
    ring
  set G : ℂ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (‖∑' n, a n * conj w ^ n‖ ^ 2 * Real.exp (-‖w‖ ^ α)) with hG
  have hsub : ∀ ζ ∈ (rhoBall μ z₀ ((‖z₀‖ + R') / massRadius μ z₀))ᶜ,
      (l : ℂ) * ζ ∈ (ball (0 : ℂ) Y)ᶜ := by
    intro ζ hζ
    rw [mem_compl_iff, rhoBall, div_mul_cancel₀ _ hρ0.ne', mem_ball, not_lt,
      dist_eq_norm] at hζ
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_mul, hlc, ← hl, hY]
    refine mul_le_mul_of_nonneg_left ?_ hl0.le
    have := norm_sub_le ζ z₀
    linarith
  have hwt : ∀ ζ : ℂ, L * (‖ζ‖ ^ α / 2) = ‖(l : ℂ) * ζ‖ ^ α / 2 := by
    intro ζ
    rw [norm_mul, hlc, Real.mul_rpow (Real.rpow_nonneg hL0.le _) (norm_nonneg _),
      ← Real.rpow_mul hL0.le, inv_mul_cancel₀ hα.ne', Real.rpow_one, mul_div_assoc]
  have hmp := measurePreserving_mul hα hφ hL0 hlc
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
  have hemb : MeasurableEmbedding fun ζ : ℂ ↦ (l : ℂ) * ζ :=
    (Homeomorph.mulLeft₀ (l : ℂ) hlC).measurableEmbedding
  have hint : ∫⁻ ζ in (rhoBall μ z₀ ((‖z₀‖ + R') / massRadius μ z₀))ᶜ,
      ENNReal.ofReal (‖K L z ζ‖ ^ 2 * Real.exp (-2 * (L * (‖ζ‖ ^ α / 2))))
        ∂sigmaMeasure (scaled L μ) ≤ ENNReal.ofReal (Real.exp (-(C * L))) := by
    have e : ∀ ζ, ENNReal.ofReal (‖K L z ζ‖ ^ 2 * Real.exp (-2 * (L * (‖ζ‖ ^ α / 2)))) =
        G ((l : ℂ) * ζ) := by
      intro ζ
      rw [hker, hG, hwt]
      congr 3
      ring
    simp_rw [e]
    refine (lintegral_mono_set (show (rhoBall μ z₀ ((‖z₀‖ + R') / massRadius μ z₀))ᶜ ⊆
      (fun ζ : ℂ ↦ (l : ℂ) * ζ) ⁻¹' (ball (0 : ℂ) Y)ᶜ from hsub)).trans ?_
    rw [hmp.setLIntegral_comp_preimage_emb hemb]
    exact (lintegral_norm_tsum_sq_le hα hφ hmon a hasum Y T (fun _ ↦ rfl) hsum).trans
      (ENNReal.ofReal_le_ofReal htot)
  have hpre : ENNReal.ofReal (Real.exp (-2 * (L * (‖z‖ ^ α / 2)))) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    have : 0 ≤ L * (‖z‖ ^ α / 2) := by positivity
    linarith
  exact (mul_le_mul' hpre hint).trans_eq (one_mul _)

end RandomZeros
