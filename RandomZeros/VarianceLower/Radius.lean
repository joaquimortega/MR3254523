/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.MeanVariance

/-!
# The radii of the rescaled measure

On a bounded set the radius `ρ_L` of `L μ` lies between two negative powers of `L`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- On a bounded set the radii of `L μ` decay at least like a power of `L`, and at most like
another power. -/
theorem massRadius_scaled_bounds (Cd : ℝ≥0) : ∃ γ γ' : ℝ, 0 < γ ∧ 0 < γ' ∧
    ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ R : ℝ, ∃ C : ℝ, 0 < C ∧
    ∀ L : ℝ, 1 ≤ L → ∀ z ∈ closedBall (0 : ℂ) R,
      C⁻¹ * L ^ (-γ') ≤ massRadius (scaled L μ) z ∧ massRadius (scaled L μ) z ≤ C * L ^ (-γ) := by
  obtain ⟨γ, A, hγ, hγ1, hA, hb⟩ := measure_rhoBall_bounds Cd
  refine ⟨γ, 1 / γ, hγ, one_div_pos.2 hγ, fun μ hμ R ↦ ?_⟩
  have hρc := continuous_massRadius μ
  obtain ⟨z₀, -, hmin⟩ := (isCompact_closedBall (0 : ℂ) |R|).exists_isMinOn
    (nonempty_closedBall.2 (abs_nonneg R)) hρc.continuousOn
  obtain ⟨z₁, -, hmax⟩ := (isCompact_closedBall (0 : ℂ) |R|).exists_isMaxOn
    (nonempty_closedBall.2 (abs_nonneg R)) hρc.continuousOn
  set m := massRadius μ z₀
  set M := massRadius μ z₁
  have hm0 : 0 < m := hμ.massRadius_pos z₀
  set C := max (M * A ^ γ) (m * A ^ (-(1 / γ)))⁻¹
  have hC : 0 < C := lt_max_of_lt_right (inv_pos.2 (mul_pos hm0 (Real.rpow_pos_of_pos hA _)))
  refine ⟨C, hC, fun L hL z hz ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hzR : z ∈ closedBall (0 : ℂ) |R| := closedBall_subset_closedBall (le_abs_self R) hz
  have hD : IsDoublingMeasure (scaled L μ) Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 hL0).ne' ENNReal.ofReal_ne_top
  set ρ := massRadius μ z
  set ρL := massRadius (scaled L μ) z
  have hρ : 0 < ρ := hμ.massRadius_pos z
  have hρL : 0 < ρL := hD.massRadius_pos z
  have hle : ρL ≤ ρ := by
    refine (hD.one_le_measure_ball_iff z).1 ?_
    rw [scaled, smul_apply, smul_eq_mul, hμ.measure_ball_massRadius z, mul_one]
    exact ENNReal.one_le_ofReal.2 hL
  set t := ρL / ρ with ht
  have ht0 : 0 < t := div_pos hρL hρ
  have ht1 : t ≤ 1 := (div_le_one hρ).2 hle
  have hball : μ (rhoBall μ z t) = ENNReal.ofReal L⁻¹ := by
    have h1 := hD.measure_ball_massRadius z
    rw [scaled, smul_apply, smul_eq_mul] at h1
    rw [rhoBall, ht, div_mul_cancel₀ _ hρ.ne', ENNReal.ofReal_inv_of_pos hL0]
    exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)
  have hpow : t ^ (1 / γ) ≤ t ^ γ :=
    Real.rpow_le_rpow_of_exponent_ge ht0 ht1
      (hγ1.trans (by rw [le_div_iff₀ hγ]; linarith))
  obtain ⟨h1, h2⟩ := hb μ hμ z t ht0
  rw [hball, min_eq_right hpow, ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 hL0.le)] at h1
  rw [hball, max_eq_left hpow, ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hA.le (Real.rpow_nonneg ht0.le _))] at h2
  have hup : t ≤ A ^ γ * L ^ (-γ) := by
    have h3 : t ^ (1 / γ) ≤ A * L⁻¹ := by
      rwa [inv_mul_le_iff₀ hA] at h1
    have h4 := Real.rpow_le_rpow (Real.rpow_nonneg ht0.le _) h3 hγ.le
    rwa [← Real.rpow_mul ht0.le, one_div_mul_cancel hγ.ne', Real.rpow_one,
      Real.mul_rpow hA.le (inv_nonneg.2 hL0.le), Real.inv_rpow hL0.le,
      ← Real.rpow_neg hL0.le] at h4
  have hlo : A ^ (-(1 / γ)) * L ^ (-(1 / γ)) ≤ t := by
    have h3 : (A * L)⁻¹ ≤ t ^ γ := by
      rw [mul_inv, inv_mul_le_iff₀ hA]
      exact h2
    have h4 := Real.rpow_le_rpow (inv_nonneg.2 (mul_pos hA hL0).le) h3 (one_div_pos.2 hγ).le
    rwa [← Real.rpow_mul ht0.le, mul_one_div_cancel hγ.ne', Real.rpow_one,
      Real.inv_rpow (mul_pos hA hL0).le, ← Real.rpow_neg (mul_pos hA hL0).le,
      Real.mul_rpow hA.le hL0.le] at h4
  have htρ : ρL = t * ρ := (div_mul_cancel₀ _ hρ.ne').symm
  have hmρ : m ≤ ρ := hmin hzR
  have hρM : ρ ≤ M := hmax hzR
  constructor
  · have h5 : C⁻¹ ≤ m * A ^ (-(1 / γ)) := inv_le_of_inv_le₀
      (mul_pos hm0 (Real.rpow_pos_of_pos hA _)) (le_max_right _ _)
    calc C⁻¹ * L ^ (-(1 / γ)) ≤ m * A ^ (-(1 / γ)) * L ^ (-(1 / γ)) := by gcongr
      _ = A ^ (-(1 / γ)) * L ^ (-(1 / γ)) * m := by ring
      _ ≤ t * ρ := mul_le_mul hlo hmρ hm0.le ht0.le
      _ = ρL := htρ.symm
  · calc ρL = t * ρ := htρ
      _ ≤ A ^ γ * L ^ (-γ) * M :=
        mul_le_mul hup hρM hρ.le (mul_nonneg (Real.rpow_nonneg hA.le _)
          (Real.rpow_nonneg hL0.le _))
      _ = M * A ^ γ * L ^ (-γ) := by ring
      _ ≤ C * L ^ (-γ) := by
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL0.le _)

end RandomZeros
