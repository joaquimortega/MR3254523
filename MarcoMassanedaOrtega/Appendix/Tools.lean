/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Complex.Wirtinger.Laplacian
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Appendix: auxiliary lemmas

Auxiliary lemmas for the appendix construction of peak functions: the cut-off
`t ↦ smoothTransition (2 - t)`, the `∂̄` of `(w - η) G(|w - η|²) e^{H(w)}`, the `∂∂̄` of
`log (|w - η|/c)` and `log (1 + (|w - η|/c)²)`, and an elementary inequality.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-! ## The cut-off `t ↦ smoothTransition (2 - t)` -/

theorem contDiff_smoothTransition_two_sub {n : ℕ∞} :
    ContDiff ℝ n (fun t : ℝ ↦ Real.smoothTransition (2 - t)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem smoothTransition_two_sub_eq_one {t : ℝ} (ht : t ≤ 1) :
    Real.smoothTransition (2 - t) = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem smoothTransition_two_sub_eq_zero {t : ℝ} (ht : 2 ≤ t) :
    Real.smoothTransition (2 - t) = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The derivative of the cut-off vanishes off `[1, 2]`. -/
theorem deriv_smoothTransition_two_sub_eq_zero {t : ℝ} (ht : t < 1 ∨ 2 < t) :
    deriv (fun t : ℝ ↦ Real.smoothTransition (2 - t)) t = 0 := by
  rcases ht with ht | ht
  · have h : (fun t : ℝ ↦ Real.smoothTransition (2 - t)) =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Iio_mem_nhds ht] with s hs
      exact smoothTransition_two_sub_eq_one (le_of_lt hs)
    rw [h.deriv_eq, deriv_const]
  · have h : (fun t : ℝ ↦ Real.smoothTransition (2 - t)) =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact smoothTransition_two_sub_eq_zero (le_of_lt hs)
    rw [h.deriv_eq, deriv_const]

/-- `t 𝒳'(t)` is bounded (continuous, vanishing off `[1, 2]`). -/
theorem exists_bound_mul_deriv_smoothTransition_two_sub :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ t : ℝ, |t * deriv (fun t : ℝ ↦ Real.smoothTransition (2 - t)) t| ≤ B := by
  have hc : Continuous fun t : ℝ ↦ t * deriv (fun t : ℝ ↦ Real.smoothTransition (2 - t)) t :=
    continuous_id.mul ((contDiff_smoothTransition_two_sub (n := ⊤)).continuous_deriv
      (by exact_mod_cast le_top))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨B, (norm_nonneg _).trans (hB 1 ⟨le_rfl, by norm_num⟩), fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (1 : ℝ) 2
  · simpa only [Real.norm_eq_abs] using hB t ht
  · have h : t < 1 ∨ 2 < t := by
      simp only [mem_Icc, not_and_or, not_le] at ht
      exact ht
    rw [deriv_smoothTransition_two_sub_eq_zero h, mul_zero, abs_zero]
    exact (norm_nonneg _).trans (hB 1 ⟨le_rfl, by norm_num⟩)

/-! ## `∂̄` of `(w - η) G(|w - η|²) e^{H(w)}` -/

/-- `∂̄[(w - η) G(|w - η|²) e^{H(w)}](z) = (z - η)² G'(|z - η|²) e^{H(z)}` for `H` holomorphic
at `z`. -/
theorem dbar_sub_mul_comp_normSq_mul_cexp {G : ℝ → ℝ} {H : ℂ → ℂ} {η z : ℂ}
    (hG : DifferentiableAt ℝ G (‖z - η‖ ^ 2)) (hH : DifferentiableAt ℂ H z) :
    dbar (fun w ↦ (w - η) * (G (‖w - η‖ ^ 2) : ℂ) * Complex.exp (H w)) z =
      (z - η) ^ 2 * ((deriv G (‖z - η‖ ^ 2) : ℝ) : ℂ) * Complex.exp (H z) := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ w - η) z := differentiableAt_id.sub_const η
  have h3 : DifferentiableAt ℂ (fun w ↦ Complex.exp (H w)) z := hH.cexp
  have hn : DifferentiableAt ℝ (fun w : ℂ ↦ ‖w - η‖ ^ 2) z :=
    ((contDiff_norm_sq ℝ (n := 1)).differentiable one_ne_zero _).comp z
      (differentiableAt_id.sub_const η)
  have h2 : DifferentiableAt ℝ (fun w : ℂ ↦ ((G (‖w - η‖ ^ 2) : ℝ) : ℂ)) z :=
    ofRealCLM.differentiableAt.comp z (hG.comp z hn)
  have h4 : dbar (fun w : ℂ ↦ ((G (‖w - η‖ ^ 2) : ℝ) : ℂ)) z =
      ((deriv G (‖z - η‖ ^ 2) : ℝ) : ℂ) * (z - η) := by
    have h := dbar_comp_sub (cplx fun u ↦ G (‖u‖ ^ 2)) η z
    rw [dbar_cplx_comp_norm_sq hG] at h
    exact h
  have h12 : DifferentiableAt ℝ (fun w : ℂ ↦ (w - η) * ((G (‖w - η‖ ^ 2) : ℝ) : ℂ)) z :=
    (h1.restrictScalars ℝ).mul h2
  rw [dbar_mul h12 (h3.restrictScalars ℝ),
    dbar_mul (h1.restrictScalars ℝ) h2, dbar_eq_zero_of_differentiableAt h1,
    dbar_eq_zero_of_differentiableAt h3, h4]
  ring

/-! ## The singular weight: smoothness and `∂∂̄` of the logarithmic terms -/

theorem contDiffAt_log_norm_sub_div {η z : ℂ} (hz : z ≠ η) {c : ℝ} (hc : c ≠ 0)
    {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun w : ℂ ↦ Real.log (‖w - η‖ / c)) z := by
  have h1 : ContDiffAt ℝ n (fun w : ℂ ↦ ‖w - η‖ / c) z :=
    ((contDiffAt_norm ℝ (sub_ne_zero.2 hz)).comp z (contDiffAt_id.sub contDiffAt_const)).div_const c
  have h2 : ‖z - η‖ / c ≠ 0 := div_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hz)) hc
  exact (Real.contDiffAt_log.2 h2).comp z h1

theorem contDiff_log_one_add_sq_norm_sub_div (η : ℂ) (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun w : ℂ ↦ Real.log (1 + (‖w - η‖ / c) ^ 2)) := by
  have he : (fun w : ℂ ↦ Real.log (1 + (‖w - η‖ / c) ^ 2)) =
      fun w ↦ Real.log (1 + ‖w - η‖ ^ 2 / c ^ 2) := by
    funext w
    rw [div_pow]
  rw [he, contDiff_iff_contDiffAt]
  intro z
  have h1 : ContDiffAt ℝ n (fun w : ℂ ↦ 1 + ‖w - η‖ ^ 2 / c ^ 2) z :=
    contDiffAt_const.add
      (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt.div_const _)
  have h2 : 1 + ‖z - η‖ ^ 2 / c ^ 2 ≠ 0 := by positivity
  exact (Real.contDiffAt_log.2 h2).comp z h1

theorem lap_const (a : ℝ) (z : ℂ) : ddbar (fun _ : ℂ ↦ a) z = 0 := by
  exact ddbar_const a z

/-- `log (|w - η|/c)` is harmonic off `η`. -/
theorem lap_log_norm_sub_div {η z : ℂ} (hz : z ≠ η) {c : ℝ} (hc : c ≠ 0) :
    ddbar (fun w : ℂ ↦ Real.log (‖w - η‖ / c)) z = 0 := by
  have hev : (fun w : ℂ ↦ Real.log (‖w - η‖ / c)) =ᶠ[𝓝 z]
      fun w ↦ (1 / 2 : ℝ) * (fun v : ℂ ↦ Real.log (‖v - η‖ ^ 2)) w + (fun _ ↦ -Real.log c) w := by
    filter_upwards [eventually_ne_nhds hz] with w hw
    have hw' : ‖w - η‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hw)
    rw [Real.log_div hw' hc, Real.log_pow]
    push_cast
    ring
  have hL : ContDiffAt ℝ 2 (fun v : ℂ ↦ Real.log (‖v - η‖ ^ 2)) z := by
    have h1 : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w - η‖ ^ 2) z :=
      ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
    have h2 : ‖z - η‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
    exact (Real.contDiffAt_log.2 h2).comp z h1
  have hL0 : ddbar (fun v : ℂ ↦ Real.log (‖v - η‖ ^ 2)) z = 0 :=
    (ddbar_comp_sub (fun v : ℂ ↦ Real.log (‖v‖ ^ 2)) η z).trans
      (ddbar_log_norm_sq (sub_ne_zero.2 hz))
  rw [ddbar_congr hev, ddbar_add (contDiffAt_const.mul hL) contDiffAt_const,
    ddbar_const_mul, hL0, lap_const]
  ring

/-- `∂∂̄ log (1 + |w|²/c²) = c²/(c² + |w|²)²`. -/
theorem lap_log_one_add_normSq_div {c : ℝ} (hc : c ≠ 0) (v : ℂ) :
    ddbar (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2 / c ^ 2)) v = c ^ 2 / (c ^ 2 + ‖v‖ ^ 2) ^ 2 := by
  have hc2 : 0 < c ^ 2 := by positivity
  set F : ℝ → ℝ := fun t ↦ Real.log (1 + t / c ^ 2)
  have hpos : ∀ t : ℝ, -c ^ 2 < t → 0 < 1 + t / c ^ 2 := by
    intro t ht
    have : -1 < t / c ^ 2 := by rw [lt_div_iff₀ hc2]; linarith
    linarith
  have ht0 : -c ^ 2 < ‖v‖ ^ 2 := by have := sq_nonneg ‖v‖; linarith
  have hF : ContDiffAt ℝ 2 F (‖v‖ ^ 2) := by
    have h1 : ContDiffAt ℝ 2 (fun t : ℝ ↦ 1 + t / c ^ 2) (‖v‖ ^ 2) :=
      contDiffAt_const.add (contDiffAt_id.div_const _)
    have hlog : ContDiffAt ℝ 2 Real.log (1 + ‖v‖ ^ 2 / c ^ 2) :=
      Real.contDiffAt_log.2 (hpos _ ht0).ne'
    have h3 := hlog.comp (‖v‖ ^ 2) h1
    exact h3
  have hderiv : ∀ t : ℝ, -c ^ 2 < t → HasDerivAt F (c ^ 2 + t)⁻¹ t := by
    intro t ht
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t / c ^ 2) (1 / c ^ 2) t :=
      ((hasDerivAt_id t).div_const _).const_add 1
    have := h1.log (hpos t ht).ne'
    convert this using 1
    have : c ^ 2 + t ≠ 0 := by linarith
    field_simp
  have hev : deriv F =ᶠ[𝓝 (‖v‖ ^ 2)] fun t ↦ (c ^ 2 + t)⁻¹ := by
    filter_upwards [Ioi_mem_nhds ht0] with t ht
    exact (hderiv t ht).deriv
  have h2 : HasDerivAt (fun t : ℝ ↦ (c ^ 2 + t)⁻¹) (-1 / (c ^ 2 + ‖v‖ ^ 2) ^ 2) (‖v‖ ^ 2) :=
    ((hasDerivAt_id _).const_add (c ^ 2)).inv (by simp only [id]; positivity)
  rw [show (fun w : ℂ ↦ Real.log (1 + ‖w‖ ^ 2 / c ^ 2)) = fun w ↦ F (‖w‖ ^ 2) from rfl,
    ddbar_comp_norm_sq hF, hev.deriv_eq, h2.deriv, (hderiv _ ht0).deriv]
  have : c ^ 2 + ‖v‖ ^ 2 ≠ 0 := by linarith
  field_simp
  ring

/-- `∂∂̄ log (1 + (|w - η|/c)²) = 1/(c² (1 + (|z - η|/c)²)²)`. -/
theorem lap_log_one_add_sq_norm_sub_div {c : ℝ} (hc : c ≠ 0) (η z : ℂ) :
    ddbar (fun w : ℂ ↦ Real.log (1 + (‖w - η‖ / c) ^ 2)) z =
      1 / (c ^ 2 * (1 + (‖z - η‖ / c) ^ 2) ^ 2) := by
  have he : (fun w : ℂ ↦ Real.log (1 + (‖w - η‖ / c) ^ 2)) =
      fun w ↦ (fun v : ℂ ↦ Real.log (1 + ‖v‖ ^ 2 / c ^ 2)) (w - η) := by
    funext w
    rw [div_pow]
  rw [he, ddbar_comp_sub (fun v : ℂ ↦ Real.log (1 + ‖v‖ ^ 2 / c ^ 2)) η z,
    lap_log_one_add_normSq_div hc]
  have : c ^ 2 + ‖z - η‖ ^ 2 ≠ 0 := by positivity
  field_simp

/-! ## The choice of `R` -/

/-- The elementary inequality behind the choice of `R`: if
`r ≤ A ρ (1 + R s)^{1-δ}`, `R ≥ 1` and `16 K (2 + N) A² ≤ R^{2δ}`, then
`4 K (2 + N) r² ≤ R² ρ² (1 + s²)²`. -/
theorem four_mul_sq_le_of_le_rpow {A δ K N R ρ r s : ℝ} (hA : 0 ≤ A) (hδ : 0 < δ) (hδ1 : δ < 1)
    (hK : 0 < K) (hN : 0 ≤ N) (hR : 1 ≤ R) (hρ : 0 < ρ) (hr0 : 0 ≤ r) (hs : 0 ≤ s)
    (hr : r ≤ A * ρ * (1 + R * s) ^ (1 - δ)) (hX : 16 * K * (2 + N) * A ^ 2 ≤ R ^ (2 * δ)) :
    4 * K * (2 + N) * r ^ 2 ≤ R ^ 2 * ρ ^ 2 * (1 + s ^ 2) ^ 2 := by
  have hR0 : 0 < R := by linarith
  set m : ℝ := max 1 s with hmdef
  have hm1 : 1 ≤ m := le_max_left _ _
  have hsm : s ≤ m := le_max_right _ _
  have hm : m ≤ 1 + s ^ 2 := by
    rcases le_total s 1 with h | h
    · rw [hmdef, max_eq_left h]
      nlinarith
    · rw [hmdef, max_eq_right h]
      nlinarith
  have h1 : 1 + R * s ≤ 2 * m * R := by nlinarith
  set P : ℝ := R ^ (1 - δ) with hPdef
  have h2 : (1 + R * s) ^ (1 - δ) ≤ 2 * m * P := by
    calc (1 + R * s) ^ (1 - δ) ≤ (2 * m * R) ^ (1 - δ) :=
          Real.rpow_le_rpow (by positivity) h1 (by linarith)
      _ = (2 * m) ^ (1 - δ) * P := Real.mul_rpow (by positivity) hR0.le
      _ ≤ 2 * m * P := by
          gcongr
          exact Real.rpow_le_self_of_one_le (by linarith) (by linarith)
  have h3 : r ≤ 2 * A * ρ * (1 + s ^ 2) * P := by
    calc r ≤ A * ρ * (2 * m * P) := hr.trans (by gcongr)
      _ = 2 * A * ρ * m * P := by ring
      _ ≤ 2 * A * ρ * (1 + s ^ 2) * P := by gcongr
  have hRP : R ^ (2 * δ) * P ^ 2 = R ^ 2 := by
    rw [hPdef, ← Real.rpow_natCast, ← Real.rpow_mul hR0.le, ← Real.rpow_add hR0,
      ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h4 : r ^ 2 ≤ (2 * A * ρ * (1 + s ^ 2) * P) ^ 2 := pow_le_pow_left₀ hr0 h3 2
  calc 4 * K * (2 + N) * r ^ 2 ≤ 4 * K * (2 + N) * (2 * A * ρ * (1 + s ^ 2) * P) ^ 2 := by
        gcongr
    _ = 16 * K * (2 + N) * A ^ 2 * (ρ ^ 2 * (1 + s ^ 2) ^ 2 * P ^ 2) := by ring
    _ ≤ R ^ (2 * δ) * (ρ ^ 2 * (1 + s ^ 2) ^ 2 * P ^ 2) := by gcongr
    _ = R ^ 2 * ρ ^ 2 * (1 + s ^ 2) ^ 2 := by rw [← hRP]; ring

end MMO
