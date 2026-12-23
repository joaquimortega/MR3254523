/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Regularization

/-!
# The regularized weight (Proposition 2.9)

For a doubling weight `(φ, μ)` there is a smooth weight `Φ` with `|φ - Φ| ≤ A` whose Laplacian is
a doubling density with `ΔΦ ≃ ρ_Φ⁻² ≃ ρ_φ⁻²`, the constants depending only on the doubling
constant of `μ`.  This is Proposition 2.9 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates
for the Bergman kernel of the weighted Fock space*, J. Geom. Anal. **19** (2009), 890–910, which
quotes Theorem 14 of [MMO03].  The properties are packaged in `IsRegularization`.

## Implementation notes

The weight is `Φ = φ + smoothingPot μ` and the density `w = smoothedDens μ` of
`MMO.theorem14_regular`.  The identity `ΔΦ = w` is proved by testing against smooth compactly
supported functions (Green's formula); all the fields of `IsRegularization` then follow with
`A = max 1 (max C (K C²))`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- `Φ` is a regularization of the doubling weight `(φ, μ)` with constants `Cd'` and `A`: it is
smooth, `|φ - Φ| ≤ A`, `ΔΦ` is doubling with constant `Cd'`, and `ΔΦ ≃ ρ_Φ⁻² ≃ ρ_φ⁻²`. -/
structure IsRegularization (φ : ℂ → ℝ) (μ : Measure ℂ) (Φ : ℂ → ℝ) (Cd' : ℝ≥0) (A : ℝ) :
    Prop where
  contDiff : ContDiff ℝ (⊤ : ℕ∞) Φ
  one_le : 1 ≤ A
  abs_sub_le : ∀ z, |φ z - Φ z| ≤ A
  le_laplacian : ∀ z, A⁻¹ / massRadius μ z ^ 2 ≤ Laplacian.laplacian Φ z
  laplacian_le : ∀ z, Laplacian.laplacian Φ z ≤ A / massRadius μ z ^ 2
  isDoublingWeight : IsDoublingWeight Φ (densityMeasure (Laplacian.laplacian Φ))
  isDoublingWith : IsDoublingWith (densityMeasure (Laplacian.laplacian Φ)) Cd'
  massRadius_le : ∀ z, massRadius (densityMeasure (Laplacian.laplacian Φ)) z ≤ A * massRadius μ z
  le_massRadius : ∀ z, massRadius μ z ≤ A * massRadius (densityMeasure (Laplacian.laplacian Φ)) z

/-- The Laplacian of a `C²` subharmonic weight whose Riesz measure is `w dm`, with `w` continuous
and nonnegative, is `w`. -/
private theorem laplacian_eq_of_densityMeasure {Φ w : ℂ → ℝ} (hΦ2 : ContDiff ℝ 2 Φ)
    (hw : Continuous w) (hw0 : ∀ z, 0 ≤ w z)
    (h : IsSubharmonicWeight univ Φ (densityMeasure w)) : Laplacian.laplacian Φ = w := by
  have hΔ : Continuous (Laplacian.laplacian Φ) :=
    continuousOn_univ.1 (hΦ2.contDiffOn.continuousOn_laplacian isOpen_univ)
  refine (hΔ.ae_eq_iff_eq volume hw).1 ?_
  refine ae_eq_of_integral_contDiff_smul_eq hΔ.locallyIntegrable hw.locallyIntegrable
    fun χ hχ hc ↦ ?_
  simp only [smul_eq_mul]
  have h1 := h.integral_mul_laplacian χ hχ hc (subset_univ _)
  rw [integral_densityMeasure hw.measurable hw0,
    integral_mul_laplacian_eq_integral_laplacian_mul (μ := volume) isOpen_univ hΦ2.contDiffOn
      (hχ.of_le (WithTop.coe_le_coe.2 le_top)) hc (subset_univ _)] at h1
  simpa only [mul_comm] using h1

/-- **Proposition 2.9** ([MMO03, Theorem 14]), with constants that depend only on
the doubling constant. -/
theorem proposition2_9 (Cd : ℝ≥0) :
    ∃ (Cd' : ℝ≥0) (A : ℝ), 1 ≤ A ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd → ∃ Φ : ℂ → ℝ, IsRegularization φ μ Φ Cd' A := by
  obtain ⟨Cd', K, C, h⟩ := theorem14_regular Cd
  refine ⟨Cd', max 1 (max C (K * C ^ 2)), le_max_left _ _, fun φ μ hφ hd ↦ ?_⟩
  obtain ⟨hR, hcomp, hwc, hΦc, -⟩ := h φ μ hφ hd
  have hΔ := laplacian_eq_of_densityMeasure (hΦc.of_le (WithTop.coe_le_coe.2 le_top))
    hwc.continuous smoothedDens_nonneg
    hR.doublingWeight.weight
  set Φ : ℂ → ℝ := fun z ↦ φ z + smoothingPot μ z
  set A := max 1 (max C (K * C ^ 2))
  have hCA : C ≤ A := le_max_of_le_right (le_max_left _ _)
  have hKA : K * C ^ 2 ≤ A := le_max_of_le_right (le_max_right _ _)
  have hC : 0 < C := zero_lt_one.trans_le hcomp.one_le
  have hK : 0 < K := zero_lt_one.trans_le hR.one_le
  have hμ := hφ.isDoublingMeasure hd
  have hν := hR.doublingWeight.isDoublingMeasure hR.doublingWith
  have hρμ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  have hρν : ∀ z, 0 < massRadius (densityMeasure (smoothedDens μ)) z := hν.massRadius_pos
  refine ⟨Φ, ⟨hΦc, le_max_left _ _, fun z ↦ (hcomp.abs_sub_le z).trans hCA,
    fun z ↦ ?_, fun z ↦ ?_, ?_, ?_, fun z ↦ ?_, fun z ↦ ?_⟩⟩
  · rw [hΔ]
    have h1 := hρν z
    have h2 := hcomp.massRadius_le z
    calc A⁻¹ / massRadius μ z ^ 2 ≤ (K * C ^ 2)⁻¹ / massRadius μ z ^ 2 := by
          have := hρμ z
          gcongr
      _ = K⁻¹ / (C * massRadius μ z) ^ 2 := by field_simp
      _ ≤ K⁻¹ / massRadius (densityMeasure (smoothedDens μ)) z ^ 2 := by gcongr
      _ ≤ smoothedDens μ z := hR.le_density z
  · rw [hΔ]
    have h1 := hρμ z
    have h2 := hρν z
    have h3 := hcomp.le_massRadius z
    calc smoothedDens μ z ≤ K / massRadius (densityMeasure (smoothedDens μ)) z ^ 2 :=
          hR.density_le z
      _ = K * C ^ 2 / (C * massRadius (densityMeasure (smoothedDens μ)) z) ^ 2 := by field_simp
      _ ≤ K * C ^ 2 / massRadius μ z ^ 2 := by gcongr
      _ ≤ A / massRadius μ z ^ 2 := by gcongr
  · rw [hΔ]; exact hR.doublingWeight
  · rw [hΔ]; exact hR.doublingWith
  · rw [hΔ]
    exact (hcomp.massRadius_le z).trans (mul_le_mul_of_nonneg_right hCA (hρμ z).le)
  · rw [hΔ]
    exact (hcomp.le_massRadius z).trans (mul_le_mul_of_nonneg_right hCA (hρν z).le)

end WeightedFock
