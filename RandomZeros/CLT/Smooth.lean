/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The regularized logarithm as a function of `s = |x|²`
-/

open Set Filter Topology

@[expose] public section

namespace RandomZeros

/-- Differentiability of a function glued at `a` from two functions with the same value and
derivative there. -/
theorem hasDerivAt_ite_le {f h f' h' : ℝ → ℝ} {a : ℝ}
    (hf : ∀ s, a ≤ s → HasDerivAt f (f' s) s) (hh : ∀ s, s ≤ a → HasDerivAt h (h' s) s)
    (h0 : f a = h a) (h1 : f' a = h' a) (s : ℝ) :
    HasDerivAt (fun t ↦ if a ≤ t then f t else h t) (if a ≤ s then f' s else h' s) s := by
  rcases lt_trichotomy s a with hs | rfl | hs
  · rw [ite_eq_right (not_le.2 hs)]
    refine (hh s hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with t ht
    rw [ite_eq_right (not_le.2 ht)]
  · rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt (fun t ↦ if s ≤ t then f t else h t) (f' s) (Iic s) s := by
      rw [h1]
      refine (hh s le_rfl).hasDerivWithinAt.congr (fun t ht ↦ ?_) (by simpa using h0)
      rcases (mem_Iic.1 ht).lt_or_eq with ht | rfl
      · rw [ite_eq_right (not_le.2 ht)]
      · simpa using h0
    have hr : HasDerivWithinAt (fun t ↦ if s ≤ t then f t else h t) (f' s) (Ici s) s :=
      (hf s le_rfl).hasDerivWithinAt.congr (fun t ht ↦ ite_eq_left ht) (ite_eq_left le_rfl)
    simpa [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  · rw [ite_eq_left hs.le]
    refine (hf s hs.le).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with t ht
    rw [ite_eq_left (le_of_lt ht)]

/-- The regularization of `½ log s` below `δ²`. -/
noncomputable def logReg (δ s : ℝ) : ℝ :=
  if δ ^ 2 ≤ s then Real.log s / 2
  else Real.log δ + (s - δ ^ 2) / (2 * δ ^ 2) - (s - δ ^ 2) ^ 2 / (4 * δ ^ 4)

/-- The derivative of `logReg δ`. -/
noncomputable def logReg₁ (δ s : ℝ) : ℝ :=
  if δ ^ 2 ≤ s then s⁻¹ / 2 else 1 / (2 * δ ^ 2) - (s - δ ^ 2) / (2 * δ ^ 4)

/-- The second derivative of `logReg δ`. -/
noncomputable def logReg₂ (δ s : ℝ) : ℝ :=
  if δ ^ 2 ≤ s then -(s ^ 2)⁻¹ / 2 else -1 / (2 * δ ^ 4)

/-- The derivative of `logReg δ`. -/
theorem hasDerivAt_logReg {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (logReg δ) (logReg₁ δ s) s := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  refine hasDerivAt_ite_le (f := fun s ↦ Real.log s / 2) (f' := fun s ↦ s⁻¹ / 2)
    (h := fun s ↦ Real.log δ + (s - δ ^ 2) / (2 * δ ^ 2) - (s - δ ^ 2) ^ 2 / (4 * δ ^ 4))
    (h' := fun s ↦ 1 / (2 * δ ^ 2) - (s - δ ^ 2) / (2 * δ ^ 4)) (fun s hs ↦ ?_) (fun s _ ↦ ?_)
    ?_ ?_ s
  · exact (Real.hasDerivAt_log (hδ2.trans_le hs).ne').div_const 2
  · have h := (hasDerivAt_id s).sub_const (δ ^ 2)
    refine (((h.div_const (2 * δ ^ 2)).const_add (Real.log δ)).sub
      ((h.pow 2).div_const (4 * δ ^ 4))).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  · simp [Real.log_pow]
  · simp only [sub_self, zero_div, sub_zero]
    field_simp

/-- The derivative of `logReg₁ δ`. -/
theorem hasDerivAt_logReg₁ {δ : ℝ} (hδ : 0 < δ) (s : ℝ) :
    HasDerivAt (logReg₁ δ) (logReg₂ δ s) s := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  refine hasDerivAt_ite_le (f := fun s ↦ s⁻¹ / 2) (f' := fun s ↦ -(s ^ 2)⁻¹ / 2)
    (h := fun s ↦ 1 / (2 * δ ^ 2) - (s - δ ^ 2) / (2 * δ ^ 4))
    (h' := fun _ ↦ -1 / (2 * δ ^ 4)) (fun s hs ↦ ?_) (fun s _ ↦ ?_) ?_ ?_ s
  · exact (hasDerivAt_inv (hδ2.trans_le hs).ne').div_const 2
  · have h := (hasDerivAt_id s).sub_const (δ ^ 2)
    refine ((h.div_const (2 * δ ^ 4)).const_sub (1 / (2 * δ ^ 2))).congr_deriv ?_
    ring
  · simp only [sub_self, zero_div, sub_zero]
    field_simp
  · field_simp

/-- The second derivative of `logReg δ` is continuous. -/
theorem continuous_logReg₂ {δ : ℝ} (hδ : 0 < δ) : Continuous (logReg₂ δ) := by
  have hδ2 : 0 < δ ^ 2 := by positivity
  refine continuous_if_le continuous_const continuous_id ?_ continuousOn_const fun s hs ↦ ?_
  · refine ((ContinuousOn.inv₀ (by fun_prop) fun s hs ↦ ?_).neg).div_const 2
    exact pow_ne_zero 2 (hδ2.trans_le hs).ne'
  · subst hs
    field_simp

/-- `logReg δ` is of class `C²`. -/
theorem contDiff_logReg {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 2 (logReg δ) := by
  have h1 : deriv (logReg δ) = logReg₁ δ := funext fun s ↦ (hasDerivAt_logReg hδ s).deriv
  have h2 : deriv (logReg₁ δ) = logReg₂ δ := funext fun s ↦ (hasDerivAt_logReg₁ hδ s).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_logReg hδ s).differentiableAt, by simp, ?_⟩
  rw [h1, contDiff_one_iff_deriv, h2]
  exact ⟨fun s ↦ (hasDerivAt_logReg₁ hδ s).differentiableAt, continuous_logReg₂ hδ⟩

end RandomZeros
