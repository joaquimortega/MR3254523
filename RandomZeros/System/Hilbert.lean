/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import AnalysisToolkit.Complex.Wirtinger.Laplacian

/-!
# Hilbert space lemmas for covariance kernels

`Δ log ‖A‖²` for a holomorphic Hilbert space valued function `A`, and the extremal problem
`max {|⟪c, x⟫|² : ‖c‖ ≤ 1, ⟪c, a⟫ = 0}`.
-/

open Complex Filter Topology AnalysisToolkit
open scoped ComplexConjugate Laplacian

public section

namespace RandomZeros

/-! ### `Δ log ‖U‖²` for a holomorphic Hilbert space valued `U` -/
section Lap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {A B : ℂ → E} {z : ℂ}

/-- The real derivative of `⟪A, B⟫` for holomorphic `A`, `B`. -/
private theorem hasFDerivAt_inner (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z)
    (v : ℂ) :
    DifferentiableAt ℝ (fun w ↦ inner ℂ (A w) (B w)) z ∧
    fderiv ℝ (fun w ↦ inner ℂ (A w) (B w)) z v =
      v * inner ℂ (A z) (deriv B z) + conj v * inner ℂ (deriv A z) (B z) := by
  have a := hA.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have b := hB.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  refine ⟨a.differentiableAt.inner ℂ b.differentiableAt, ?_⟩
  rw [fderiv_inner_apply ℂ a.differentiableAt b.differentiableAt, a.fderiv, b.fderiv]
  simp [inner_smul_left, inner_smul_right]

/-- `∂⟪A, B⟫ = ⟪A, B'⟫` for holomorphic `A`, `B`. -/
theorem dz_inner (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z) :
    dz (fun w ↦ inner ℂ (A w) (B w)) z = inner ℂ (A z) (deriv B z) := by
  rw [dz, (hasFDerivAt_inner hA hB _).2, (hasFDerivAt_inner hA hB _).2]
  simp only [map_one, conj_I]
  linear_combination (-(1 / 2 : ℂ) * (inner ℂ (A z) (deriv B z) - inner ℂ (deriv A z) (B z))) * I_sq

/-- `∂̄⟪A, B⟫ = ⟪A', B⟫` for holomorphic `A`, `B`. -/
theorem dbar_inner (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z) :
    dbar (fun w ↦ inner ℂ (A w) (B w)) z = inner ℂ (deriv A z) (B z) := by
  rw [dbar, (hasFDerivAt_inner hA hB _).2, (hasFDerivAt_inner hA hB _).2]
  simp only [map_one, conj_I]
  linear_combination ((1 / 2 : ℂ) * (inner ℂ (A z) (deriv B z) - inner ℂ (deriv A z) (B z))) * I_sq

/-- `Δ log ‖A‖²` for a holomorphic function `A` with values in a Hilbert space. -/
theorem laplacian_log_norm_sq [CompleteSpace E] (hA : Differentiable ℂ A) (hz : A z ≠ 0) :
    Δ (fun w ↦ Real.log (‖A w‖ ^ 2)) z =
      4 * (‖A z‖ ^ 2 * ‖deriv A z‖ ^ 2 - ‖(inner ℂ (A z) (deriv A z) : ℂ)‖ ^ 2) / ‖A z‖ ^ 4 := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) A := (hA.contDiff (n := (⊤ : ℕ∞))).restrict_scalars ℝ
  have hh : ContDiff ℝ 2 fun w ↦ ‖A w‖ ^ 2 :=
    (hs.norm_sq ℂ).of_le (WithTop.coe_le_coe.2 le_top)
  have h0 : ∀ᶠ w in 𝓝 z, A w ≠ 0 := hA.continuous.continuousAt.eventually_ne hz
  have hA' : Differentiable ℂ (deriv A) :=
    ((hA.contDiff (n := 2)).differentiable_deriv_two)
  set φ : ℂ → ℝ := fun w ↦ Real.log (‖A w‖ ^ 2)
  have hφ2 : ContDiffAt ℝ 2 φ z := hh.contDiffAt.log (by positivity)
  have hH : ∀ w, (inner ℂ (A w) (A w) : ℂ) = ((‖A w‖ ^ 2 : ℝ) : ℂ) := fun w ↦ by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  -- `∂̄ φ · H = ∂̄ H`
  have h1 : ∀ᶠ w in 𝓝 z, dbar (cplx φ) w * inner ℂ (A w) (A w) = inner ℂ (deriv A w) (A w) := by
    filter_upwards [h0] with w hw
    have hn : ‖A w‖ ^ 2 ≠ 0 := by positivity
    have hd : DifferentiableAt ℝ (fun w ↦ ‖A w‖ ^ 2) w := (hh.differentiable (by simp)) w
    have e1 : ∀ v, fderiv ℝ (cplx φ) w v = ((‖A w‖ ^ 2 : ℝ) : ℂ)⁻¹ *
        fderiv ℝ (fun w ↦ (inner ℂ (A w) (A w) : ℂ)) w v := by
      intro v
      have a1 : HasFDerivAt (cplx φ) (ofRealCLM.comp ((‖A w‖ ^ 2)⁻¹ • fderiv ℝ _ w)) w :=
        ofRealCLM.hasFDerivAt.comp w (hd.hasFDerivAt.log hn)
      have a2 : HasFDerivAt (fun w ↦ (inner ℂ (A w) (A w) : ℂ))
          (ofRealCLM.comp (fderiv ℝ (fun w ↦ ‖A w‖ ^ 2) w)) w := by
        simp only [hH]
        exact ofRealCLM.hasFDerivAt.comp w hd.hasFDerivAt
      rw [a1.fderiv, a2.fderiv]; simp
    rw [← dbar_inner (hA w) (hA w), dbar, dbar, e1, e1, hH]
    have : ((‖A w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have h2 : dz (fun w ↦ dbar (cplx φ) w * inner ℂ (A w) (A w)) z =
      inner ℂ (deriv A z) (deriv A z) := by
    rw [dz_congr h1, dz_inner (hA' z) (hA z)]
  have hdb : DifferentiableAt ℝ (dbar (cplx φ)) z := by
    have : (fun w ↦ dbar (cplx φ) w) =ᶠ[𝓝 z]
        fun w ↦ (inner ℂ (deriv A w) (A w) : ℂ) * (inner ℂ (A w) (A w) : ℂ)⁻¹ := by
      filter_upwards [h1, h0] with w hw hw0
      rw [← hw, mul_assoc, mul_inv_cancel₀ (inner_self_ne_zero.2 hw0), mul_one]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ this
    exact (hasFDerivAt_inner (hA' z) (hA z) 0).1.mul
      ((hasFDerivAt_inner (hA z) (hA z) 0).1.inv (inner_self_ne_zero.2 hz))
  rw [dz_mul hdb (hasFDerivAt_inner (hA z) (hA z) 0).1, dz_dbar_cplx hφ2,
    dz_inner (hA z) (hA z)] at h2
  have h3 := h1.self_of_nhds
  rw [hH] at h2 h3
  have hc : (inner ℂ (deriv A z) (A z) : ℂ) * inner ℂ (A z) (deriv A z) =
      ((‖(inner ℂ (A z) (deriv A z) : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm (deriv A z) (A z), Complex.conj_mul']; push_cast; rfl
  have h4 : (inner ℂ (deriv A z) (deriv A z) : ℂ) = ((‖deriv A z‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have : 0 < ‖A z‖ ^ 2 := by positivity
  have key : ddbar φ z * (‖A z‖ ^ 2) ^ 2 + ‖(inner ℂ (A z) (deriv A z) : ℂ)‖ ^ 2 =
      ‖deriv A z‖ ^ 2 * ‖A z‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast at *
    rw [← h4, ← h2, ← hc, ← h3]; ring
  rw [laplacian_eq_four_mul_ddbar, eq_div_iff (by positivity)]
  linear_combination 4 * key
end Lap

/-! ### The extremal problems -/
section Extremal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- the component of `x` orthogonal to `a` (`x` itself if `a = 0`) -/
noncomputable def orth (a x : E) : E := x - (inner ℂ a x / (‖a‖ ^ 2 : ℝ) : ℂ) • a

/-- Pairing with a vector orthogonal to `a` does not see the projection onto `a`. -/
theorem inner_orth (a x c : E) (hc : inner ℂ c a = 0) : inner ℂ c (orth a x) = inner ℂ c x := by
  rw [orth, inner_sub_right, inner_smul_right, hc, mul_zero, sub_zero]

/-- `orth a x` is orthogonal to `a`. -/
theorem inner_orth_self (a x : E) : inner ℂ (orth a x) a = 0 := by
  have h := Submodule.starProjection_inner_eq_zero (K := ℂ ∙ a) x a
    (Submodule.mem_span_singleton_self a)
  rwa [Submodule.starProjection_singleton] at h

/-- Pythagoras for `orth a x`. -/
theorem norm_orth_sq (a x : E) :
    ‖orth a x‖ ^ 2 = ‖x‖ ^ 2 - ‖(inner ℂ a x : ℂ)‖ ^ 2 / ‖a‖ ^ 2 := by
  apply Complex.ofReal_injective
  have h1 : (inner ℂ (orth a x) (orth a x) : ℂ) = ((‖orth a x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [← h1, inner_orth _ _ _ (inner_orth_self a x), orth, inner_sub_left, inner_smul_left,
    inner_self_eq_norm_sq_to_K, map_div₀, conj_ofReal]
  have : (conj (inner ℂ a x : ℂ)) * inner ℂ a x = ((‖(inner ℂ a x : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; rfl
  rw [div_mul_eq_mul_div, this]; push_cast; rfl

/-- A vector orthogonal to `a` pairs with `x` at most with the distance of `x` to `ℂ a`. -/
theorem extremal_le (a x c : E) (hc : inner ℂ c a = 0) :
    ‖(inner ℂ c x : ℂ)‖ ^ 2 ≤ ‖c‖ ^ 2 * (‖x‖ ^ 2 - ‖(inner ℂ a x : ℂ)‖ ^ 2 / ‖a‖ ^ 2) := by
  rw [← norm_orth_sq, ← inner_orth a x c hc, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- The distance of `x` to `ℂ a` is attained by a unit vector orthogonal to `a`. -/
theorem extremal_exists (a x : E) : ∃ c : E, ‖c‖ ≤ 1 ∧ inner ℂ c a = 0 ∧
    ‖(inner ℂ c x : ℂ)‖ ^ 2 = ‖x‖ ^ 2 - ‖(inner ℂ a x : ℂ)‖ ^ 2 / ‖a‖ ^ 2 := by
  set v := orth a x
  refine ⟨((‖v‖⁻¹ : ℝ) : ℂ) • v, ?_, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm]; exact inv_mul_le_one
  · rw [inner_smul_left, inner_orth_self, mul_zero]
  · rw [inner_smul_left, ← inner_orth a x v (inner_orth_self a x), inner_self_eq_norm_sq_to_K,
      ← norm_orth_sq]
    change _ = ‖v‖ ^ 2
    rcases eq_or_ne ‖v‖ 0 with h | h
    · simp [h]
    · simp only [conj_ofReal, norm_mul, norm_pow, Complex.norm_real, norm_inv, norm_norm,
        RCLike.norm_ofReal, abs_norm]
      field_simp
end Extremal

end RandomZeros
