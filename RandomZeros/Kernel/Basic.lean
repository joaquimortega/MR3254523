/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Defs
public import WeightedFock.BergmanSpace
public import MarcoMassanedaOrtega.Local

/-!
# The Fock space with the measure `dm / ρ²`

The space `F²_φ` of the paper has the norm `∫ |f|² e^{-2φ} dm / ρ²`.  It is the space of
J. Marzo and J. Ortega-Cerdà (norm `∫ |f|² e^{-2φ'} dm`) for the continuous weight
`φ' = φ + log ρ`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {K : ℂ → ℂ → ℂ} {f g : ℂ → ℂ}

/-- The weight `φ + log ρ`: the norm of `F²_φ` is `∫ |f|² e^{-2(φ + log ρ)} dm`. -/
@[expose] noncomputable def fockWeight (φ : ℂ → ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ :=
  φ z + Real.log (massRadius μ z)

/-- The weight `L φ`, with the measure `L μ`. -/
theorem _root_.MMO.IsDoublingWeight.scaled (hφ : IsDoublingWeight φ μ) {L : ℝ} (hL : 0 < L) :
    IsDoublingWeight (fun z ↦ L * φ z) (scaled L μ) :=
  hφ.const_mul hL

theorem _root_.MMO.IsDoublingWith.scaled {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (L : ℝ) :
    IsDoublingWith (scaled L μ) Cd :=
  isDoublingWith_smul h _

theorem exists_isDoublingMeasure (hφ : IsDoublingWeight φ μ) :
    ∃ Cd : ℝ≥0, IsDoublingMeasure μ Cd := by
  sorry

theorem massRadius_pos (hφ : IsDoublingWeight φ μ) (z : ℂ) : 0 < massRadius μ z := by
  sorry

theorem continuous_fockWeight (hφ : IsDoublingWeight φ μ) : Continuous (fockWeight φ μ) := by
  sorry

theorem memFockSpace_iff (hφ : IsDoublingWeight φ μ) :
    MemFockSpace φ μ f ↔ MemFock (fockWeight φ μ) 2 f := by
  sorry

theorem fockInner_eq_integral (hφ : IsDoublingWeight φ μ) (f g : ℂ → ℂ) :
    fockInner φ μ f g =
      ∫ z, f z * conj (g z) * (Real.exp (-2 * fockWeight φ μ z) : ℂ) := by
  sorry

theorem fockNormSq_eq_integral (hφ : IsDoublingWeight φ μ) (f : ℂ → ℂ) :
    fockNormSq φ μ f = ∫ z, ‖f z‖ ^ 2 * Real.exp (-2 * fockWeight φ μ z) := by
  sorry

theorem fockNormSq_nonneg (φ : ℂ → ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) : 0 ≤ fockNormSq φ μ f := by
  sorry

theorem fockInner_self (φ : ℂ → ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) :
    fockInner φ μ f f = (fockNormSq φ μ f : ℂ) := by
  sorry

theorem MemFockSpace.add (hf : MemFockSpace φ μ f) (hg : MemFockSpace φ μ g) :
    MemFockSpace φ μ (f + g) := by
  sorry

theorem MemFockSpace.const_mul (hf : MemFockSpace φ μ f) (c : ℂ) :
    MemFockSpace φ μ fun z ↦ c * f z := by
  sorry

theorem MemFockSpace.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, MemFockSpace φ μ (F i)) : MemFockSpace φ μ fun z ↦ ∑ i ∈ s, F i z := by
  sorry

/-- An entire function with `|f| ≤ B e^{φ(z)} (1 + |z - η| / ρ(η))^{-M}`, `M` large, is in `F²_φ`,
with norm at most `C B`.  It applies to the test functions `appendix_peak`, `appendix_claim`. -/
theorem memFockSpace_of_decay (Cd : ℝ≥0) : ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (f : ℂ → ℂ) (η : ℂ) (B : ℝ), Differentiable ℂ f →
      (∀ z, ‖f z‖ ≤ B * Real.exp (φ z) * (1 + qdist μ η z) ^ (-M)) →
      MemFockSpace φ μ f ∧ fockNormSq φ μ f ≤ C * B ^ 2 := by
  sorry

/-- The point evaluations are bounded: `|f(z)|² e^{-2φ(z)} ≤ C ‖f‖²`. -/
theorem norm_sq_le_fockNormSq (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ f, MemFockSpace φ μ f → ∀ z,
      ‖f z‖ ^ 2 ≤ C * Real.exp (2 * φ z) * fockNormSq φ μ f := by
  sorry

theorem isFockKernel_iff (hφ : IsDoublingWeight φ μ) :
    IsFockKernel φ μ K ↔ IsBergmanKernel (fockWeight φ μ) K := by
  sorry

theorem existsUnique_isFockKernel' (hφ : IsDoublingWeight φ μ) :
    ∃! K : ℂ → ℂ → ℂ, IsFockKernel φ μ K := by
  sorry

theorem IsFockKernel.conj_symm (hφ : IsDoublingWeight φ μ) (hK : IsFockKernel φ μ K) (z w : ℂ) :
    conj (K z w) = K w z := by
  sorry

theorem IsFockKernel.self_eq (hφ : IsDoublingWeight φ μ) (hK : IsFockKernel φ μ K) (w : ℂ) :
    K w w = (fockNormSq φ μ (fun z ↦ K z w) : ℂ) := by
  sorry

theorem exists_isFockBasis' (hφ : IsDoublingWeight φ μ) :
    ∃ e : ℕ → ℂ → ℂ, IsFockBasis φ μ e := by
  sorry

end RandomZeros
