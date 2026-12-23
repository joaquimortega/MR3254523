/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Kernel.Basic
public import WeightedFock.Regularization
public import WeightedFock.Psi
public import MarcoMassanedaOrtega.Examples
import all WeightedFock.Psi
import all MarcoMassanedaOrtega.Examples

/-!
# Regularization of the weight `φ + log ρ`

The weight `φ + log ρ` is at bounded distance of a smooth weight whose Laplacian is comparable to
`ρ⁻²`.

## Implementation notes

* The weight is `Φ = M Φ₁ - ½ log s`, where `Φ₁` is the regularization of the weight `φ / M` given
  by `WeightedFock.proposition2_9`, `s` is the smoothed density of `μ / M`, and `M` is large.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- If `s ≥ K⁻¹ / r²`, `|Ds| ≤ C / r³` and `|D²s| ≤ C / r⁴` at `z`, then
`|Δ log s (z)| ≤ 4 K² C² / r²`. -/
private theorem norm_D2_log_le {s : ℂ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) s) {K C r : ℝ} (hK : 1 ≤ K)
    (hC : 1 ≤ C) (hr : 0 < r) (z : ℂ) (hpos : ∀ w, 0 < s w)
    (h1 : K⁻¹ / r ^ 2 ≤ s z) (hd1 : ‖fderiv ℝ s z‖ ≤ C / r ^ 3)
    (hd2 : ‖iteratedFDeriv ℝ 2 s z‖ ≤ C / r ^ 4) :
    |Δ (fun w ↦ Real.log (s w)) z| ≤ 4 * K ^ 2 * C ^ 2 / r ^ 2 := by
  have hs2 : ContDiff ℝ 2 s := hs.of_le (WithTop.coe_le_coe.2 le_top)
  set f : ℂ → ℝ := fun w ↦ (s z)⁻¹ • s w with hf
  have hz := hpos z
  have hf2 : ContDiff ℝ 2 f := hs2.const_smul _
  have hr1 : (s z)⁻¹ ≤ K * r ^ 2 := by
    have : (s z)⁻¹ ≤ (K⁻¹ / r ^ 2)⁻¹ := inv_anti₀ (by positivity) h1
    refine this.trans_eq (by field_simp)
  have hb1 : ‖iteratedFDeriv ℝ 1 f z‖ ≤ (K * C / r) ^ 1 := by
    rw [hf, iteratedFDeriv_const_smul_apply' ((hs2.of_le one_le_two).contDiffAt), norm_smul,
      norm_iteratedFDeriv_one, Real.norm_of_nonneg (by positivity)]
    calc (s z)⁻¹ * ‖fderiv ℝ s z‖ ≤ K * r ^ 2 * (C / r ^ 3) := by gcongr
      _ = _ := by field_simp
  have hb2 : ‖iteratedFDeriv ℝ 2 f z‖ ≤ (K * C / r) ^ 2 := by
    rw [hf, iteratedFDeriv_const_smul_apply' hs2.contDiffAt, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    calc (s z)⁻¹ * ‖iteratedFDeriv ℝ 2 s z‖ ≤ K * r ^ 2 * (C / r ^ 4) := by gcongr
      _ = 1 * (K * C) / r ^ 2 := by field_simp
      _ ≤ (K * C) * (K * C) / r ^ 2 := by
          have : 1 ≤ K * C := one_le_mul_of_one_le_of_one_le hK hC
          gcongr
      _ = _ := by ring
  have hfz : f z = 1 := by simp [hf, hz.ne']
  have hran : Set.range f ⊆ Ioi (0 : ℝ) := by
    rintro _ ⟨w, rfl⟩; exact mul_pos (inv_pos.2 hz) (hpos w)
  have hlog : ContDiffOn ℝ 2 Real.log (Ioi 0) := fun x hx ↦
    (Real.contDiffAt_log.2 (ne_of_gt hx)).contDiffWithinAt
  have key := norm_iteratedFDeriv_comp_le' (n := 2) hran (uniqueDiffOn_Ioi 0) hlog hf2 le_rfl z
    (C := 1) (D := K * C / r) (fun i hi ↦ ?_) (fun i h1 h2 ↦ ?_)
  · have e : (fun w ↦ Real.log (s w)) = fun w ↦ (Real.log ∘ f) w + Real.log (s z) := by
      ext w
      simp only [hf, Function.comp, smul_eq_mul]
      rw [Real.log_mul (inv_pos.2 hz).ne' (hpos w).ne', Real.log_inv]; ring
    have hc : ContDiff ℝ 2 (Real.log ∘ f) := hf2.log fun w ↦ (hran ⟨w, rfl⟩).ne'
    have e2 : Δ (fun w ↦ Real.log (s w)) z = Δ (Real.log ∘ f) z := by
      rw [e]
      have := ContDiffAt.laplacian_add (hc.contDiffAt (x := z))
        (contDiffAt_const (c := Real.log (s z)))
      refine this.trans ?_
      simp
    rw [e2]
    refine (MMO.Calc.abs_laplacian_le _ z).trans ?_
    calc _ ≤ 2 * ((2).factorial * 1 * (K * C / r) ^ 2) := by gcongr
      _ = _ := by simp [Nat.factorial]; ring
  · rw [hfz, iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 from one_pos),
      norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    interval_cases i
    · simp
    · simp
    · simp [iteratedDeriv_succ, iteratedDeriv_zero]
  · interval_cases i
    · exact hb1
    · exact hb2

/-- `M Φ - ½ log s` is smooth, and its Laplacian is computed term by term. -/
private theorem laplacian_log_formula {s : ℂ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) s) (hpos : ∀ w, 0 < s w)
    {Φ : ℂ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (M : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ M * Φ w - 1 / 2 * Real.log (s w)) ∧ ∀ z,
    Δ (fun w ↦ M * Φ w - 1 / 2 * Real.log (s w)) z =
      M * Δ Φ z - 1 / 2 * Δ (fun w ↦ Real.log (s w)) z := by
  have hl : ContDiff ℝ (⊤ : ℕ∞) fun w ↦ Real.log (s w) := hs.log fun w ↦ (hpos w).ne'
  refine ⟨(contDiff_const.mul hΦ).sub (contDiff_const.mul hl), fun z ↦ ?_⟩
  have a := (hΦ.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 Φ).contDiffAt (x := z)
  have b := (hl.of_le (WithTop.coe_le_coe.2 le_top) :
    ContDiff ℝ 2 fun w ↦ Real.log (s w)).contDiffAt (x := z)
  have h1 := ContDiffAt.laplacian_sub (a.const_smul M) (b.const_smul (1 / 2 : ℝ))
  have h2 := InnerProductSpace.laplacian_smul M a
  have h3 := InnerProductSpace.laplacian_smul (1 / 2 : ℝ) b
  refine h1.trans ?_
  exact congrArg₂ (· - ·) h2 h3

/-- `Δ (M Φ) = M Δ Φ`. -/
private theorem laplacian_mul {Φ : ℂ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (M : ℝ) (z : ℂ) :
    Δ (fun w ↦ M * Φ w) z = M * Δ Φ z :=
  InnerProductSpace.laplacian_smul M
    ((hΦ.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 Φ).contDiffAt (x := z))

theorem isRegularization_fockWeight (Cd : ℝ≥0) : ∃ (Cd' : ℝ≥0) (A : ℝ), 1 ≤ A ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∃ Φ : ℂ → ℝ, IsRegularization (fockWeight φ μ) μ Φ Cd' A := by
  obtain ⟨Cd₁, A₁, hA₁, h1⟩ := proposition2_9 Cd
  obtain ⟨K, hK, hKs⟩ := smoothedDens_bounds Cd
  obtain ⟨C₀, hC₀, hCs⟩ := smoothedDens_deriv_bounds Cd
  set C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  set C₂ := 2 * K ^ 2 * C ^ 2 with hC₂
  have hC₂0 : 0 < C₂ := by positivity
  set M := 4 * A₁ * C₂ with hM
  have : 0 < A₁ := by positivity
  have hM0 : 0 < M := by positivity
  obtain ⟨A₂, hA₂, h2⟩ := massRadius_smul_comparison Cd (1 / M) (by positivity)
  obtain ⟨B, hB, h3⟩ := exists_isDoublingWeight_of_laplacian_mem Cd₁
  obtain ⟨A₃, hA₃, h4⟩ := massRadius_smul_comparison Cd₁ (5 / 4 * M) (by positivity)
  have hA₂0 : 0 < A₂ := by positivity
  have hA₃0 : 0 < A₃ := by positivity
  have : 0 < B := by positivity
  set A := max (M * A₁ + 1 / 2 * Real.log K + Real.log A₂) (max (4 * A₁ * A₂ ^ 2 / (3 * M))
    (max (5 / 4 * M * A₁ * A₂ ^ 2) (B * A₃ * A₁ * A₂)))
  have a1 : M * A₁ + 1 / 2 * Real.log K + Real.log A₂ ≤ A := le_max_left _ _
  have a2 : 4 * A₁ * A₂ ^ 2 / (3 * M) ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have a3 : 5 / 4 * M * A₁ * A₂ ^ 2 ≤ A :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have a4 : B * A₃ * A₁ * A₂ ≤ A :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hA : 1 ≤ A := by
    refine le_trans ?_ a4
    have := one_le_mul_of_one_le_of_one_le hB hA₃
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this hA₁) hA₂
  refine ⟨2 * Cd₁, A, hA, fun φ μ hφ hd ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  set μM := ENNReal.ofReal (1 / M) • μ
  have hφM := hφ.const_mul (c := 1 / M) (by positivity)
  have hdM : IsDoublingWith μM Cd := isDoublingWith_smul hd _
  have hμM : IsDoublingMeasure μM Cd := hφM.isDoublingMeasure hdM
  obtain ⟨Φ₁, hΦ₁⟩ := h1 _ μM hφM hdM
  have hs := contDiff_smoothedDens hμM
  have hρ := hμ.massRadius_pos
  have hρM := hμM.massRadius_pos
  have hpos : ∀ w, 0 < smoothedDens μM w := fun w ↦ by
    have := hρM w
    exact lt_of_lt_of_le (by positivity) (hKs μM hμM w).1
  have hlog : ∀ z, |Δ (fun w ↦ Real.log (smoothedDens μM w)) z| ≤ 2 * C₂ / massRadius μM z ^ 2 := by
    intro z
    have := hρM z
    refine (norm_D2_log_le hs hK hC (hρM z) z hpos (hKs μM hμM z).1
      ((hCs μM hμM z).1.trans (by gcongr; exact le_max_left _ _))
      ((hCs μM hμM z).2.trans (by gcongr; exact le_max_left _ _))).trans_eq ?_
    rw [hC₂]; ring
  obtain ⟨hΦs, hΦΔ⟩ := laplacian_log_formula hs hpos hΦ₁.contDiff M
  set Φ : ℂ → ℝ := fun w ↦ M * Φ₁ w - 1 / 2 * Real.log (smoothedDens μM w) with hΦdef
  have hkey : ∀ z, 3 / 4 * M * Δ Φ₁ z ≤ Δ Φ z ∧ Δ Φ z ≤ 5 / 4 * M * Δ Φ₁ z := by
    intro z
    have hz := hρM z
    have e1 := abs_le.1 (hlog z)
    have e2 := hΦ₁.le_laplacian z
    have e3 : C₂ / massRadius μM z ^ 2 ≤ 1 / 4 * M * Δ Φ₁ z := by
      calc C₂ / massRadius μM z ^ 2 = 1 / 4 * M * (A₁⁻¹ / massRadius μM z ^ 2) := by
            rw [hM]; field_simp
        _ ≤ _ := by gcongr
    have e4 : 2 * C₂ / massRadius μM z ^ 2 = 2 * (C₂ / massRadius μM z ^ 2) := by ring
    rw [e4] at e1
    rw [hΦΔ z]
    constructor <;> linarith [e1.1, e1.2]
  -- the comparison weight
  have hμ₁ := hΦ₁.isDoublingWeight.isDoublingMeasure hΦ₁.isDoublingWith
  set c : ℝ := 5 / 4 * M with hc
  have hc0 : 0 < c := by positivity
  have hden : densityMeasure (Δ (fun w ↦ c * Φ₁ w)) =
      ENNReal.ofReal c • densityMeasure (Δ Φ₁) := by
    rw [densityMeasure, densityMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext z
    rw [laplacian_mul hΦ₁.contDiff c z, ENNReal.ofReal_mul hc0.le]; rfl
  have hν₁ : IsDoublingMeasure (densityMeasure (Δ (fun w ↦ c * Φ₁ w))) Cd₁ := by
    rw [hden]; exact hμ₁.smul (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top
  have hΦ₁0 : ∀ z, 0 ≤ Δ Φ₁ z := fun z ↦ by
    have := hρM z
    exact le_trans (by positivity) (hΦ₁.le_laplacian z)
  obtain ⟨ν, hν, hνd, hνρ⟩ := h3 (fun w ↦ c * Φ₁ w) Φ (hΦs.of_le (WithTop.coe_le_coe.2 le_top)) hν₁
    (fun z ↦ by
      rw [laplacian_mul hΦ₁.contDiff c z, hc]
      have := hΦ₁0 z
      nlinarith [(hkey z).1, mul_nonneg hM0.le this])
    (fun z ↦ by rw [laplacian_mul hΦ₁.contDiff c z]; exact (hkey z).2)
  have hνe : ν = densityMeasure (Δ Φ) := by
    refine hν.weight.measure_unique isOpen_univ ?_
    have := isSubharmonicWeight_of_contDiffOn isOpen_univ (u := Φ)
      (hΦs.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 Φ).contDiffOn
      (fun z _ ↦ le_trans (by have := hΦ₁0 z; positivity) (hkey z).1)
    rwa [Measure.restrict_univ] at this
  have r1 : ∀ z, massRadius μM z ≤ A₂ * massRadius μ z := fun z ↦ (h2 μ hμ z).2
  have r2 : ∀ z, massRadius μ z ≤ A₂ * massRadius μM z := fun z ↦ by
    have := (h2 μ hμ z).1; rwa [inv_mul_le_iff₀ hA₂0] at this
  refine ⟨Φ, hΦs, hA, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, hνe ▸ hν, hνe ▸ hνd, fun z ↦ ?_,
    fun z ↦ ?_⟩
  · refine le_trans ?_ a1
    have hz := hρ z; have hzM := hρM z
    have b1 : |φ z - M * Φ₁ z| ≤ M * A₁ := by
      have := hΦ₁.abs_sub_le z
      calc |φ z - M * Φ₁ z| = M * |1 / M * φ z - Φ₁ z| := by
            rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0]; congr 1; field_simp
        _ ≤ _ := by gcongr
    have b2 : |1 / 2 * Real.log (smoothedDens μM z) + Real.log (massRadius μM z)| ≤
        1 / 2 * Real.log K := by
      have k := hKs μM hμM z
      have l1 := Real.log_le_log (by positivity) k.1
      have l2 := Real.log_le_log (hpos z) k.2
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at l1 l2
      rw [Real.log_inv] at l1
      push_cast at l1 l2
      rw [abs_le]; constructor <;> linarith
    have b3 : |Real.log (massRadius μ z) - Real.log (massRadius μM z)| ≤ Real.log A₂ := by
      have l1 := Real.log_le_log hzM (r1 z)
      have l2 := Real.log_le_log hz (r2 z)
      rw [Real.log_mul (by positivity) (by positivity)] at l1 l2
      rw [abs_le]; constructor <;> linarith
    simp only [hΦdef, fockWeight]
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  · have hz := hρ z; have hzM := hρM z
    have e := hΦ₁.le_laplacian z
    refine le_trans ?_ (hkey z).1
    calc A⁻¹ / massRadius μ z ^ 2 ≤ (4 * A₁ * A₂ ^ 2 / (3 * M))⁻¹ / massRadius μ z ^ 2 := by
          gcongr
      _ = 3 / 4 * M * (A₁⁻¹ / (A₂ * massRadius μ z) ^ 2) := by field_simp
      _ ≤ 3 / 4 * M * (A₁⁻¹ / (massRadius μM z) ^ 2) := by gcongr; exact r1 z
      _ ≤ _ := by gcongr
  · have hz := hρ z; have hzM := hρM z
    refine (hkey z).2.trans ?_
    calc 5 / 4 * M * Δ Φ₁ z ≤ 5 / 4 * M * (A₁ / massRadius μM z ^ 2) := by
          gcongr; exact hΦ₁.laplacian_le z
      _ = 5 / 4 * M * A₁ * A₂ ^ 2 / (A₂ * massRadius μM z) ^ 2 := by field_simp
      _ ≤ A / massRadius μ z ^ 2 := by gcongr; exact r2 z
  · rw [← hνe]
    have q := (h4 _ hμ₁ z).2
    rw [← hden] at q
    have hz := hρ z
    calc massRadius ν z ≤ B * (A₃ * (A₁ * (A₂ * massRadius μ z))) := by
          refine (hνρ z).2.trans ?_
          gcongr
          refine q.trans ?_
          gcongr
          refine (hΦ₁.massRadius_le z).trans ?_
          gcongr
          exact r1 z
      _ = B * A₃ * A₁ * A₂ * massRadius μ z := by ring
      _ ≤ _ := by gcongr
  · rw [← hνe]
    have q := (h4 _ hμ₁ z).1
    rw [← hden, inv_mul_le_iff₀ hA₃0] at q
    have hz := (hν.isDoublingMeasure hνd).massRadius_pos z
    calc massRadius μ z ≤ A₂ * (A₁ * (A₃ * massRadius ν z)) := by
          refine (r2 z).trans ?_
          gcongr
          refine (hΦ₁.le_massRadius z).trans ?_
          gcongr
          refine q.trans ?_
          gcongr
          exact (hνρ z).1
      _ = 1 * A₃ * A₁ * A₂ * massRadius ν z := by ring
      _ ≤ B * A₃ * A₁ * A₂ * massRadius ν z := by gcongr
      _ ≤ _ := by gcongr

end RandomZeros
