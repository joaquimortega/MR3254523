/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import AnalysisToolkit.Weights.Mollifier
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Translates of a smooth kernel and scaling of `mollifierKernel`

General facts used by `Regularization.lean`:

* for a locally finite measure `ν` and a smooth compactly supported `g`, the function
  `x ↦ ∫ g(x - ζ) dν(ζ)` is `C^∞`, its derivative is `x ↦ ∫ Dg(x - ζ) dν(ζ)` (differentiation under
  the integral sign; Mathlib's `HasCompactSupport.hasFDerivAt_convolution_right` needs an invariant
  measure, which `ν` is not), and `‖D^n (∫ g(· - ζ) dν)(x)‖ ≤ ∫ ‖D^n g(x - ζ)‖ dν(ζ)`;
* the scaling `k_t(y) = t⁻² k_1(y/t)` of `mollifierKernel`, hence `‖D^j k_t‖ ≤ M_j t^{-j-2}`.
-/

open MeasureTheory Metric Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

section Translates

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `x ↦ ∫ g(x - ζ) dν(ζ)` is the convolution `1 ⋆ g`. -/
theorem integral_comp_sub_eq_convolution (ν : Measure ℂ) (g : ℂ → F) :
    (fun x ↦ ∫ ζ, g (x - ζ) ∂ν) =
      convolution (fun _ ↦ (1 : ℝ)) g (ContinuousLinearMap.lsmul ℝ ℝ) ν := by
  funext x
  simp [convolution_def]

theorem contDiff_integral_comp_sub {ν : Measure ℂ} [IsLocallyFiniteMeasure ν] {g : ℂ → F}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ ∫ ζ, g (x - ζ) ∂ν) := by
  rw [integral_comp_sub_eq_convolution]
  exact hc.contDiff_convolution_right _ (locallyIntegrable_const 1) hg

theorem hasFDerivAt_integral_comp_sub {ν : Measure ℂ} [IsLocallyFiniteMeasure ν] {g : ℂ → F}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) (x₀ : ℂ) :
    HasFDerivAt (fun x ↦ ∫ ζ, g (x - ζ) ∂ν) (∫ ζ, fderiv ℝ g (x₀ - ζ) ∂ν) x₀ := by
  obtain ⟨T, hT⟩ : ∃ T, tsupport g ⊆ closedBall 0 T :=
    hc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv one_ne_zero)
  set K := closedBall x₀ (T + 1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hcont : ∀ x : ℂ, Continuous fun ζ ↦ g (x - ζ) := fun x ↦
    hg.continuous.comp (continuous_const.sub continuous_id)
  have hcont' : Continuous fun ζ ↦ fderiv ℝ g (x₀ - ζ) :=
    (hg.continuous_fderiv one_ne_zero).comp (continuous_const.sub continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := ball x₀ 1)
    (F := fun x ζ ↦ g (x - ζ)) (F' := fun x ζ ↦ fderiv ℝ g (x - ζ))
    (bound := K.indicator fun _ ↦ M) (ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall fun x ↦ (hcont x).aestronglyMeasurable) ?_
    hcont'.aestronglyMeasurable ?_ ?_ ?_
  · exact (hcont x₀).integrable_of_hasCompactSupport (hc.comp_homeomorph (Homeomorph.subLeft x₀))
  · refine Eventually.of_forall fun ζ x hx ↦ ?_
    by_cases hζ : ζ ∈ K
    · rw [indicator_of_mem hζ]
      exact hM _
    · rw [indicator_of_notMem hζ]
      have hnot : x - ζ ∉ tsupport g := by
        intro h
        have h1 := hT h
        rw [mem_closedBall, dist_zero_right] at h1
        apply hζ
        rw [mem_closedBall]
        rw [mem_ball] at hx
        calc dist ζ x₀ ≤ dist ζ x + dist x x₀ := dist_triangle _ _ _
          _ ≤ T + 1 := by
            rw [dist_comm, dist_eq_norm]
            linarith
      have h0 : fderiv ℝ g (x - ζ) = 0 := by
        by_contra hne
        exact hnot (support_fderiv_subset ℝ hne)
      simp [h0]
  · exact (integrable_indicator_iff hK.measurableSet).2
      (integrableOn_const (hK.measure_lt_top).ne)
  · refine Eventually.of_forall fun ζ x _ ↦ ?_
    have h1 : HasFDerivAt g (fderiv ℝ g (x - ζ)) (x - ζ) :=
      (hg.differentiable one_ne_zero (x - ζ)).hasFDerivAt
    have h2 := h1.comp x ((hasFDerivAt_id x).sub_const ζ)
    simp only [ContinuousLinearMap.comp_id] at h2
    exact h2

theorem fderiv_integral_comp_sub {ν : Measure ℂ} [IsLocallyFiniteMeasure ν] {g : ℂ → F}
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    fderiv ℝ (fun x ↦ ∫ ζ, g (x - ζ) ∂ν) = fun x ↦ ∫ ζ, fderiv ℝ g (x - ζ) ∂ν :=
  funext fun x ↦ (hasFDerivAt_integral_comp_sub hg hc x).fderiv

/-- `‖D^n (∫ g(· - ζ) dν)(x)‖ ≤ ∫ ‖D^n g(x - ζ)‖ dν(ζ)`. -/
theorem norm_iteratedFDeriv_integral_comp_sub_le {ν : Measure ℂ} [IsLocallyFiniteMeasure ν]
    (n : ℕ) {g : ℂ → F} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hc : HasCompactSupport g) (x : ℂ) :
    ‖iteratedFDeriv ℝ n (fun x ↦ ∫ ζ, g (x - ζ) ∂ν) x‖ ≤
      ∫ ζ, ‖iteratedFDeriv ℝ n g (x - ζ)‖ ∂ν := by
  induction n generalizing F with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact norm_integral_le_integral_norm _
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv,
      fderiv_integral_comp_sub (hg.of_le (by exact_mod_cast le_top)) hc]
    have hg' : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (by simp)
    refine (ih hg' (hc.fderiv ℝ)).trans (le_of_eq ?_)
    simp_rw [norm_iteratedFDeriv_fderiv]

end Translates

/-! ## Scaling of `mollifierKernel` -/

/-- `k_t(y) = t⁻² k_1(t⁻¹ y)`. -/
theorem bumpKernel_eq_comp {t : ℝ} (ht : 0 < t) :
    mollifierKernel t = fun y ↦ (t ^ 2)⁻¹ * mollifierKernel 1 ((t⁻¹ : ℝ) • y) := by
  funext y
  have h := mollifierKernel_scale 1 ht y
  rw [mul_one] at h
  have e : y / (t : ℂ) = (t⁻¹ : ℝ) • y := by
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  rw [h, e, div_eq_inv_mul]

theorem tsupport_bumpKernel_subset {t : ℝ} (ht : 0 < t) :
    tsupport (mollifierKernel t) ⊆ closedBall 0 t := by
  refine closure_minimal (fun y hy ↦ ?_) isClosed_closedBall
  rw [mem_closedBall, dist_zero_right]
  by_contra h
  exact hy (mollifierKernel_eq_zero ht (not_le.1 h).le)

theorem iteratedFDeriv_bumpKernel_eq_zero {t : ℝ} (ht : 0 < t) (j : ℕ) {y : ℂ}
    (hy : t < ‖y‖) : iteratedFDeriv ℝ j (mollifierKernel t) y = 0 := by
  by_contra hne
  have h := tsupport_bumpKernel_subset ht (support_iteratedFDeriv_subset j hne)
  rw [mem_closedBall, dist_zero_right] at h
  linarith

/-- `‖D^j k_t‖ ≤ M_j t^{-j-2}`. -/
theorem exists_norm_iteratedFDeriv_bumpKernel_le (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 < t → ∀ y : ℂ,
      ‖iteratedFDeriv ℝ j (mollifierKernel t) y‖ ≤ M / t ^ (j + 2) := by
  have h1 := contDiff_mollifierKernel 1
  obtain ⟨M, hM⟩ := ((hasCompactSupport_mollifierKernel one_pos).iteratedFDeriv (𝕜 := ℝ)
      j).exists_bound_of_continuous
    (h1.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, fun t ht y ↦ ?_⟩
  set L : ℂ →L[ℝ] ℂ := (t⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℂ
  have hL : ‖L‖ ≤ t⁻¹ := by
    refine (norm_smul_le (t⁻¹ : ℝ) (ContinuousLinearMap.id ℝ ℂ)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)]
    calc t⁻¹ * ‖ContinuousLinearMap.id ℝ ℂ‖ ≤ t⁻¹ * 1 := by
          gcongr
          exact ContinuousLinearMap.norm_id_le
      _ = t⁻¹ := mul_one _
  have heq : mollifierKernel t = (t ^ 2)⁻¹ • (mollifierKernel 1 ∘ L) := by
    rw [bumpKernel_eq_comp ht]
    funext y
    simp [L, smul_eq_mul]
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (mollifierKernel 1 ∘ L) := h1.comp L.contDiff
  rw [heq, iteratedFDeriv_const_smul_apply (hcd.contDiffAt.of_le (by exact_mod_cast le_top)),
    L.iteratedFDeriv_comp_right h1 y (by exact_mod_cast le_top), norm_smul]
  have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ j (mollifierKernel 1) (L y)) (fun _ : Fin j ↦ L)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hcomp
  have hLj : ‖L‖ ^ j ≤ t⁻¹ ^ j := pow_le_pow_left₀ (norm_nonneg _) hL j
  rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
  calc (t ^ 2)⁻¹ * ‖(iteratedFDeriv ℝ j (mollifierKernel 1) (L y)).compContinuousLinearMap
        fun _ ↦ L‖ ≤ (t ^ 2)⁻¹ * (M * t⁻¹ ^ j) := by
        gcongr
        exact hcomp.trans (mul_le_mul (hM _) hLj (by positivity) hM0)
    _ = M / t ^ (j + 2) := by
        rw [inv_pow, pow_add]
        field_simp

end MMO
