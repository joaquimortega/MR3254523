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
private theorem abs_laplacian_log_le {s : ℂ → ℝ} (hs : ContDiff ℝ (⊤ : ℕ∞) s) {K C r : ℝ}
    (hK : 1 ≤ K) (hC : 1 ≤ C) (hr : 0 < r) (z : ℂ) (hpos : ∀ w, 0 < s w)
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
      _ = _ := by norm_num [Nat.factorial]; ring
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

/-- `Δ (M Φ) = M Δ Φ` for smooth `Φ`. -/
private theorem laplacian_const_mul {Φ : ℂ → ℝ} (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (M : ℝ) (z : ℂ) :
    Δ (fun w ↦ M * Φ w) z = M * Δ Φ z :=
  InnerProductSpace.laplacian_smul M
    ((hΦ.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 Φ).contDiffAt (x := z))

/-- The smoothed density `s` of a doubling measure is smooth, `s ≃ ρ⁻²` and
`|Δ log s| ≤ C ρ⁻²`. -/
private theorem exists_smoothedDens_estimates (Cd : ℝ≥0) : ∃ K C : ℝ, 0 < K ∧ 0 < C ∧
    ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ContDiff ℝ (⊤ : ℕ∞) (smoothedDens μ) ∧ (∀ z, 0 < smoothedDens μ z) ∧
      ∀ z, K⁻¹ / massRadius μ z ^ 2 ≤ smoothedDens μ z ∧
        smoothedDens μ z ≤ K / massRadius μ z ^ 2 ∧
        |Δ (fun w ↦ Real.log (smoothedDens μ w)) z| ≤ C / massRadius μ z ^ 2 := by
  obtain ⟨K, hK, hKs⟩ := smoothedDens_bounds Cd
  obtain ⟨C₀, hC₀, hCs⟩ := smoothedDens_deriv_bounds Cd
  set C := max C₀ 1
  have hC : 1 ≤ C := le_max_right _ _
  have hK0 : 0 < K := by positivity
  refine ⟨K, 4 * K ^ 2 * C ^ 2, hK0, by positivity, fun μ hμ ↦ ?_⟩
  have hs := contDiff_smoothedDens hμ
  have hρ := hμ.massRadius_pos
  have hpos : ∀ w, 0 < smoothedDens μ w := fun w ↦ by
    have := hρ w
    exact lt_of_lt_of_le (by positivity) (hKs μ hμ w).1
  refine ⟨hs, hpos, fun z ↦ ⟨(hKs μ hμ z).1, (hKs μ hμ z).2, ?_⟩⟩
  refine abs_laplacian_log_le (C := C) hs hK hC (hρ z) z hpos (hKs μ hμ z).1
    ?_ ?_
  · exact (hCs μ hμ z).1.trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (hρ z).le _))
  · exact (hCs μ hμ z).2.trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (hρ z).le _))

/-- A smooth weight `Φ` whose Laplacian is comparable to `M ΔΦ₁`, where `ΔΦ₁ dm` is doubling, is a
doubling weight, and the radii of `ΔΦ dm` and `ΔΦ₁ dm` are comparable. -/
private theorem exists_isDoublingWeight_of_laplacian_between (Cd₁ : ℝ≥0) {M : ℝ} (hM0 : 0 < M) :
    ∃ B A₃ : ℝ, 1 ≤ B ∧ 1 ≤ A₃ ∧ ∀ Φ₁ Φ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) Φ₁ →
      ContDiff ℝ (⊤ : ℕ∞) Φ → (∀ z, 0 ≤ Δ Φ₁ z) → IsDoublingWeight Φ₁ (densityMeasure (Δ Φ₁)) →
      IsDoublingWith (densityMeasure (Δ Φ₁)) Cd₁ →
      (∀ z, 3 / 4 * M * Δ Φ₁ z ≤ Δ Φ z ∧ Δ Φ z ≤ 5 / 4 * M * Δ Φ₁ z) →
      IsDoublingWeight Φ (densityMeasure (Δ Φ)) ∧
        IsDoublingWith (densityMeasure (Δ Φ)) (2 * Cd₁) ∧
        ∀ z, massRadius (densityMeasure (Δ Φ)) z ≤
              B * A₃ * massRadius (densityMeasure (Δ Φ₁)) z ∧
            massRadius (densityMeasure (Δ Φ₁)) z ≤
              A₃ * massRadius (densityMeasure (Δ Φ)) z := by
  obtain ⟨B, hB, h3⟩ := exists_isDoublingWeight_of_laplacian_mem Cd₁
  obtain ⟨A₃, hA₃, h4⟩ := massRadius_smul_comparison Cd₁ (5 / 4 * M) (by positivity)
  refine ⟨B, A₃, hB, hA₃, fun Φ₁ Φ hΦ₁ hΦs hΦ₁0 hw hdw hkey ↦ ?_⟩
  have : 0 < B := by positivity
  have hμ₁ := hw.isDoublingMeasure hdw
  set c : ℝ := 5 / 4 * M with hc
  have hc0 : 0 < c := by positivity
  have hden : densityMeasure (Δ (fun w ↦ c * Φ₁ w)) =
      ENNReal.ofReal c • densityMeasure (Δ Φ₁) := by
    rw [densityMeasure, densityMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext z
    rw [laplacian_const_mul hΦ₁ c z, ENNReal.ofReal_mul hc0.le]; rfl
  have hν₁ : IsDoublingMeasure (densityMeasure (Δ (fun w ↦ c * Φ₁ w))) Cd₁ := by
    rw [hden]; exact hμ₁.smul (ENNReal.ofReal_pos.2 hc0).ne' ENNReal.ofReal_ne_top
  obtain ⟨ν, hν, hνd, hνρ⟩ := h3 (fun w ↦ c * Φ₁ w) Φ (hΦs.of_le (WithTop.coe_le_coe.2 le_top)) hν₁
    (fun z ↦ by
      rw [laplacian_const_mul hΦ₁ c z, hc]
      have := hΦ₁0 z
      nlinarith [(hkey z).1, mul_nonneg hM0.le this])
    (fun z ↦ by rw [laplacian_const_mul hΦ₁ c z]; exact (hkey z).2)
  have hνe : ν = densityMeasure (Δ Φ) := by
    refine hν.weight.measure_unique isOpen_univ ?_
    have := isSubharmonicWeight_of_contDiffOn isOpen_univ (u := Φ)
      (hΦs.of_le (WithTop.coe_le_coe.2 le_top) : ContDiff ℝ 2 Φ).contDiffOn
      (fun z _ ↦ le_trans (by have := hΦ₁0 z; positivity) (hkey z).1)
    rwa [Measure.restrict_univ] at this
  subst hνe
  refine ⟨hν, hνd, fun z ↦ ⟨?_, ?_⟩⟩
  · have q := (h4 _ hμ₁ z).2
    rw [← hden] at q
    exact (hνρ z).2.trans ((mul_le_mul_of_nonneg_left q (by positivity)).trans_eq
      (mul_assoc _ _ _).symm)
  · have q := (h4 _ hμ₁ z).1
    rw [← hden, inv_mul_le_iff₀ (by positivity)] at q
    exact q.trans (mul_le_mul_of_nonneg_left (hνρ z).1 (by positivity))

/-- The distance of `φ + log ρ` to `M Φ₁ - ½ log s`, when `M Φ₁` is close to `φ`, `s ≃ ρ'⁻²` and
`ρ' ≃ ρ`. -/
private theorem abs_add_log_sub_le {a b r r' s K A B : ℝ} (hab : |a - b| ≤ B) (hr : 0 < r)
    (hr' : 0 < r') (hK : 0 < K) (hA : 0 < A) (h1 : K⁻¹ / r' ^ 2 ≤ s) (h2 : s ≤ K / r' ^ 2)
    (h3 : r' ≤ A * r) (h4 : r ≤ A * r') :
    |a + Real.log r - (b - 1 / 2 * Real.log s)| ≤ B + 1 / 2 * Real.log K + Real.log A := by
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h1
  have l1 := Real.log_le_log (by positivity) h1
  have l2 := Real.log_le_log hs h2
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at l1 l2
  rw [Real.log_inv] at l1
  push_cast at l1 l2
  have l3 := Real.log_le_log hr' h3
  have l4 := Real.log_le_log hr h4
  rw [Real.log_mul hA.ne' (by positivity)] at l3 l4
  rw [abs_le] at *
  constructor <;> linarith [hab.1, hab.2]

/-- The weight `φ + log ρ` of a doubling weight has a regularization at the scale of `μ`. -/
theorem isRegularization_fockWeight (Cd : ℝ≥0) : ∃ (Cd' : ℝ≥0) (A : ℝ), 1 ≤ A ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∃ Φ : ℂ → ℝ, IsRegularization (fockWeight φ μ) μ Φ Cd' A := by
  obtain ⟨Cd₁, A₁, hA₁, h1⟩ := proposition2_9 Cd
  obtain ⟨K, C, hK, hC, hest⟩ := exists_smoothedDens_estimates Cd
  set M := 2 * A₁ * C with hM
  have : 0 < A₁ := by positivity
  have hM0 : 0 < M := by positivity
  obtain ⟨A₂, hA₂, h2⟩ := massRadius_smul_comparison Cd (1 / M) (by positivity)
  obtain ⟨B, A₃, hB, hA₃, h3⟩ := exists_isDoublingWeight_of_laplacian_between Cd₁ hM0
  have hA₂0 : 0 < A₂ := by positivity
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
  obtain ⟨hs, hpos, hsb⟩ := hest μM hμM
  have hρ := hμ.massRadius_pos
  have hρM := hμM.massRadius_pos
  obtain ⟨hΦs, hΦΔ⟩ := laplacian_log_formula hs hpos hΦ₁.contDiff M
  set Φ : ℂ → ℝ := fun w ↦ M * Φ₁ w - 1 / 2 * Real.log (smoothedDens μM w)
  have hkey : ∀ z, 3 / 4 * M * Δ Φ₁ z ≤ Δ Φ z ∧ Δ Φ z ≤ 5 / 4 * M * Δ Φ₁ z := by
    intro z
    have hz := hρM z
    have e1 := abs_le.1 (hsb z).2.2
    have e2 : C / massRadius μM z ^ 2 ≤ 1 / 2 * M * Δ Φ₁ z := by
      calc C / massRadius μM z ^ 2 = 1 / 2 * M * (A₁⁻¹ / massRadius μM z ^ 2) := by
            rw [hM]; field_simp
        _ ≤ _ := by gcongr; exact hΦ₁.le_laplacian z
    rw [hΦΔ z]
    constructor <;> linarith [e1.1, e1.2]
  have hΦ₁0 : ∀ z, 0 ≤ Δ Φ₁ z := fun z ↦ by
    have := hρM z
    exact le_trans (by positivity) (hΦ₁.le_laplacian z)
  obtain ⟨hν, hνd, hνρ⟩ :=
    h3 Φ₁ Φ hΦ₁.contDiff hΦs hΦ₁0 hΦ₁.isDoublingWeight hΦ₁.isDoublingWith hkey
  have r1 : ∀ z, massRadius μM z ≤ A₂ * massRadius μ z := fun z ↦ (h2 μ hμ z).2
  have r2 : ∀ z, massRadius μ z ≤ A₂ * massRadius μM z := fun z ↦ by
    have := (h2 μ hμ z).1; rwa [inv_mul_le_iff₀ hA₂0] at this
  refine ⟨Φ, hΦs, hA, fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_, hν, hνd, fun z ↦ ?_,
    fun z ↦ ?_⟩
  · have b1 : |φ z - M * Φ₁ z| ≤ M * A₁ := by
      calc |φ z - M * Φ₁ z| = M * |1 / M * φ z - Φ₁ z| := by
            rw [← abs_of_pos hM0, ← abs_mul, abs_of_pos hM0]; congr 1; field_simp
        _ ≤ _ := by gcongr; exact hΦ₁.abs_sub_le z
    exact (abs_add_log_sub_le b1 (hρ z) (hρM z) hK hA₂0 (hsb z).1 (hsb z).2.1
      (r1 z) (r2 z)).trans a1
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
  · have hz := hρ z
    calc massRadius (densityMeasure (Δ Φ)) z ≤ B * A₃ * (A₁ * (A₂ * massRadius μ z)) := by
          refine (hνρ z).1.trans ?_
          gcongr
          refine (hΦ₁.massRadius_le z).trans ?_
          gcongr
          exact r1 z
      _ = B * A₃ * A₁ * A₂ * massRadius μ z := by ring
      _ ≤ _ := by gcongr
  · have hz := (hν.isDoublingMeasure hνd).massRadius_pos z
    calc massRadius μ z ≤ A₂ * (A₁ * (A₃ * massRadius (densityMeasure (Δ Φ)) z)) := by
          refine (r2 z).trans ?_
          gcongr
          refine (hΦ₁.le_massRadius z).trans ?_
          gcongr
          exact (hνρ z).2
      _ = 1 * A₃ * A₁ * A₂ * massRadius (densityMeasure (Δ Φ)) z := by ring
      _ ≤ B * A₃ * A₁ * A₂ * massRadius (densityMeasure (Δ Φ)) z := by gcongr
      _ ≤ _ := by gcongr

end RandomZeros
