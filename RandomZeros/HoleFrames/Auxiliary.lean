/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.VarianceLower

/-!
# Hole probability: elementary estimates

Growth of the mass of the discs of radius `D L ^ β`, and smallness of negative powers of `L`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- The mass of the disc of radius `D L ^ β` grows at most like a power of `L`. -/
theorem measure_ball_rpow_le (Cd : ℝ≥0) : ∃ q : ℝ, 0 < q ∧ ∀ μ : Measure ℂ,
    IsDoublingMeasure μ Cd → ∀ β : ℝ, 0 ≤ β → ∀ D : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ L : ℝ, 1 ≤ L →
      μ.real (ball 0 (D * L ^ β)) ≤ A * L ^ (q * β) := by
  obtain ⟨γ, A, hγ, hγ1, hA, hbd⟩ := measure_rhoBall_bounds Cd
  refine ⟨1 / γ, by positivity, fun μ hμ β hβ D ↦ ?_⟩
  have hρ := hμ.massRadius_pos 0
  set E := max 1 (D / massRadius μ 0)
  have hE1 : 1 ≤ E := le_max_left _ _
  refine ⟨A * E ^ (1 / γ), by positivity, fun L hL ↦ ?_⟩
  have hLβ : 1 ≤ L ^ β := Real.one_le_rpow hL hβ
  have hr1 : 1 ≤ E * L ^ β := one_le_mul_of_one_le_of_one_le hE1 hLβ
  have hsub : ball (0 : ℂ) (D * L ^ β) ⊆ rhoBall μ 0 (E * L ^ β) := by
    refine ball_subset_ball ?_
    have : D ≤ E * massRadius μ 0 := (div_le_iff₀ hρ).1 (le_max_right _ _)
    calc D * L ^ β ≤ E * massRadius μ 0 * L ^ β := by gcongr
      _ = _ := by ring
  have hγγ : γ ≤ 1 / γ := by rw [le_div_iff₀ hγ]; nlinarith
  have h2 := (measure_mono hsub).trans (hbd μ hμ 0 _ (by linarith)).2
  rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hr1 hγγ)] at h2
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    mul_comm β, mul_assoc]

/-- A negative power of `L`, times a constant, is eventually smaller than any positive number. -/
theorem eventually_mul_rpow_neg_le (C : ℝ) {γ r : ℝ} (hγ : 0 < γ) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, C * L ^ (-γ) ≤ r := by
  have h := (tendsto_rpow_neg_atTop hγ).const_mul C
  rw [mul_zero] at h
  exact (h.eventually_lt_const hr).mono fun _ h ↦ h.le

end RandomZeros
