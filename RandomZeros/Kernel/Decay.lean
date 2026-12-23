/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Kernel.Regularization
public import WeightedFock.MainEstimate
import all WeightedFock.MainEstimate
import all WeightedFock.Psi
import all WeightedFock.Diagonal

/-!
# Off-diagonal decay of the reproducing kernel of `F²_φ`

The proof of Theorem 1.1 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman
kernel of the weighted Fock space*, for a continuous weight with a regularization, and Proposition
2.9 (a) of the paper.

## Implementation notes

* The proofs of `WeightedFock/Psi.lean` and `WeightedFock/MainEstimate.lean` are repeated here with
  the continuous weight `χ` in place of a doubling weight: the mean value estimates are applied to
  the regularization `Φ`, with `|χ - Φ| ≤ A`, and only the upper bound of `K(z, z)` is needed.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- Lemma 3.3 of Marzo and Ortega-Cerdà for a weight with a regularization: `Φ - ψ` is a
doubling weight, with radius comparable to `ρ`.  Adapted from `WeightedFock/Psi.lean`. -/
private theorem isDoublingWeight_sub_psi (Cd Cd' : ℝ≥0) (A : ℝ) :
    ∃ (ε₀ : ℝ) (Cd'' : ℝ≥0) (A' : ℝ), 0 < ε₀ ∧ ε₀ < 1 ∧ 1 ≤ A' ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingMeasure μ Cd →
        ∀ Φ : ℂ → ℝ, IsRegularization φ μ Φ Cd' A → ∀ ζ : ℂ, ∃ ν : Measure ℂ,
          IsDoublingWeight (fun w ↦ Φ w - psi μ ε ζ w) ν ∧ IsDoublingWith ν Cd'' ∧
            ∀ w, massRadius ν w ≤ A' * massRadius μ w ∧ massRadius μ w ≤ A' * massRadius ν w := by
  set A₁ : ℝ := max A 1
  have hA₁1 : 1 ≤ A₁ := le_max_right _ _
  have hA₁0 : 0 < A₁ := one_pos.trans_le hA₁1
  obtain ⟨ε₀, hε₀, hε₀1, h32⟩ := lemma3_2 Cd (κ := A₁⁻¹ / 8) (by positivity)
  obtain ⟨B, hB, hbetween⟩ := exists_isDoublingWeight_of_laplacian_mem Cd'
  refine ⟨ε₀, 2 * Cd', B * A₁, hε₀, hε₀1, one_le_mul_of_one_le_of_one_le hB hA₁1,
    fun ε hε hεle φ μ hμ Φ hΦ ζ ↦ ?_⟩
  have hAA : A₁ = A := max_eq_left hΦ.one_le
  have hΦ2 : ContDiff ℝ 2 Φ := hΦ.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
  have hψ2 : ContDiff ℝ 2 (psi μ ε ζ) := contDiff_psi μ hε ζ
  have hΔ : ∀ z, 1 / 2 * Laplacian.laplacian Φ z ≤
        Laplacian.laplacian (fun w ↦ Φ w - psi μ ε ζ w) z ∧
      Laplacian.laplacian (fun w ↦ Φ w - psi μ ε ζ w) z ≤ Laplacian.laplacian Φ z := by
    intro z
    obtain ⟨-, h0, h1⟩ := h32 ε hε hεle μ hμ ζ z
    have hlow := hΦ.le_laplacian z
    rw [← hAA] at hlow
    have h2 : 4 * (A₁⁻¹ / 8 / massRadius μ z ^ 2) = 1 / 2 * (A₁⁻¹ / massRadius μ z ^ 2) := by
      ring
    exact laplacian_sub_mem hΦ2 hψ2 z h0 (by linarith)
  obtain ⟨ν, hwν, hdν, hρ⟩ := hbetween Φ _ (hΦ2.sub hψ2)
    (hΦ.isDoublingWeight.isDoublingMeasure hΦ.isDoublingWith) (fun z ↦ (hΔ z).1)
    (fun z ↦ (hΔ z).2)
  have hν : IsDoublingMeasure ν (2 * Cd') := hwν.isDoublingMeasure hdν
  refine ⟨ν, hwν, hdν, fun w ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hρ w
  have h4 := hAA ▸ hΦ.massRadius_le w
  have h5 := hAA ▸ hΦ.le_massRadius w
  constructor
  · calc massRadius ν w ≤ B * massRadius (densityMeasure (Laplacian.laplacian Φ)) w := h2
      _ ≤ B * (A₁ * massRadius μ w) := by gcongr
      _ = B * A₁ * massRadius μ w := (mul_assoc _ _ _).symm
  · calc massRadius μ w ≤ A₁ * massRadius ν w := h5.trans (by gcongr)
      _ ≤ B * A₁ * massRadius ν w :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hA₁0.le hB)
            (hν.massRadius_pos w).le


/-- Mean value estimate of `|f|² e^{-2χ}` for a weight `χ` with a regularization. -/
private theorem norm_sq_le_lintegral_rhoBall (Cd' : ℝ≥0) (A : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : ℂ → ℝ) (μ : Measure ℂ) (Φ : ℂ → ℝ), (∀ z, 0 < massRadius μ z) →
      IsRegularization χ μ Φ Cd' A → ∀ (f : ℂ → ℂ) (z : ℂ), DifferentiableOn ℂ f (rhoBall μ z r) →
        ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * χ z)) ≤
          ENNReal.ofReal (C / massRadius μ z ^ 2) *
            ∫⁻ w in rhoBall μ z r, ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * χ w)) := by
  set B := max A 1
  have hB : 0 < B := lt_max_of_lt_right one_pos
  obtain ⟨C, hC, h⟩ := lemma2_8a Cd' (r := r / B) (by positivity)
  refine ⟨Real.exp (4 * B) * C * B ^ 2, by positivity, fun χ μ Φ hρ hΦ f z hf ↦ ?_⟩
  have hBA : B = A := max_eq_left hΦ.one_le
  set ν := densityMeasure (Laplacian.laplacian Φ)
  have hν := hΦ.isDoublingWeight.isDoublingMeasure hΦ.isDoublingWith
  have hs : rhoBall ν z (r / B) ⊆ rhoBall μ z r := by
    refine ball_subset_ball ?_
    have := hBA ▸ hΦ.massRadius_le z
    calc r / B * massRadius ν z ≤ r / B * (B * massRadius μ z) := by gcongr
      _ = _ := by field_simp
  have hab : ∀ w, |χ w - Φ w| ≤ B := fun w ↦ hBA ▸ hΦ.abs_sub_le w
  have h1 := h Φ ν hΦ.isDoublingWeight hΦ.isDoublingWith f z (hf.mono hs)
  have e : ∀ w, ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * Φ w)) ≤
      ENNReal.ofReal (Real.exp (2 * B)) * ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * χ w)) := by
    intro w
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
    have := (abs_le.1 (hab w)).2
    gcongr
    linarith
  have e' : ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * χ z)) ≤
      ENNReal.ofReal (Real.exp (2 * B)) * ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * Φ z)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), mul_left_comm, ← Real.exp_add]
    have := (abs_le.1 (hab z)).1
    gcongr
    linarith
  have hr1 : C / massRadius ν z ^ 2 ≤ C * B ^ 2 / massRadius μ z ^ 2 := by
    have h1 := hρ z
    have h2 := hν.massRadius_pos z
    have h3 := hBA ▸ hΦ.le_massRadius z
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc C * massRadius μ z ^ 2 ≤ C * (B * massRadius ν z) ^ 2 := by gcongr
      _ = _ := by ring
  refine e'.trans ?_
  calc _ ≤ ENNReal.ofReal (Real.exp (2 * B)) * (ENNReal.ofReal (C * B ^ 2 / massRadius μ z ^ 2) *
        ∫⁻ w in rhoBall μ z r, ENNReal.ofReal (Real.exp (2 * B)) *
          ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * χ w))) := by
        refine mul_le_mul_right (h1.trans ?_) _
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal hr1)
          ((lintegral_mono_set hs).trans (lintegral_mono fun w ↦ e w))
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [show 4 * B = 2 * B + 2 * B by ring, Real.exp_add]; ring

/-- The bound of the Bergman kernel without decay. -/
private theorem norm_bergmanKernel_le_diag (Cd' : ℝ≥0) (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : ℂ → ℝ) (μ : Measure ℂ) (Φ : ℂ → ℝ), (∀ z, 0 < massRadius μ z) →
      IsRegularization χ μ Φ Cd' A → ∀ K, IsBergmanKernel χ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (Real.exp (χ z + χ ζ) / (massRadius μ z * massRadius μ ζ)) := by
  obtain ⟨C, hC, h⟩ := norm_sq_le_lintegral_rhoBall Cd' A one_pos
  refine ⟨C, hC, fun χ μ Φ hρ hΦ K hK z ζ ↦ ?_⟩
  have hsq : ∀ z ζ, ‖K z ζ‖ ^ 2 * Real.exp (-2 * χ ζ) ≤ C / massRadius μ ζ ^ 2 * ‖K z z‖ := by
    intro z ζ
    have h1 := h χ μ Φ hρ hΦ _ ζ (hK.memFock z).1.differentiableOn
    simp only [RCLike.norm_conj] at h1
    have h2 := h1.trans (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans_eq
      (lintegral_kernel_sq hK z)) _)
    have h0 : 0 ≤ C / massRadius μ ζ ^ 2 := by positivity
    rw [← ENNReal.ofReal_mul h0] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg h0 (norm_nonneg _))).1 h2
  have hd : ‖K z z‖ ≤ C * (Real.exp (2 * χ z) / massRadius μ z ^ 2) := by
    have hz := hρ z
    rcases (norm_nonneg (K z z)).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    have h2 := hsq z z
    have h3 : ‖K z z‖ * Real.exp (-2 * χ z) ≤ C / massRadius μ z ^ 2 := by
      refine le_of_mul_le_mul_left ?_ h0
      linarith [h2, sq (‖K z z‖), mul_assoc ‖K z z‖ ‖K z z‖ (Real.exp (-2 * χ z)),
        mul_comm (C / massRadius μ z ^ 2) ‖K z z‖]
    have e : Real.exp (-2 * χ z) * Real.exp (2 * χ z) = 1 := by rw [← Real.exp_add]; simp
    calc ‖K z z‖ = ‖K z z‖ * Real.exp (-2 * χ z) * Real.exp (2 * χ z) := by
          rw [mul_assoc, e, mul_one]
      _ ≤ C / massRadius μ z ^ 2 * Real.exp (2 * χ z) := by gcongr
      _ = _ := by ring
  have hz := hρ z
  have hζ := hρ ζ
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  have hE : Real.exp (-2 * χ ζ) * Real.exp (2 * χ ζ) = 1 := by rw [← Real.exp_add]; simp
  have hE2 : Real.exp (χ z + χ ζ) ^ 2 = Real.exp (2 * χ z) * Real.exp (2 * χ ζ) := by
    rw [← Real.exp_natCast_mul, ← Real.exp_add]; ring_nf
  calc ‖K z ζ‖ ^ 2 = ‖K z ζ‖ ^ 2 * Real.exp (-2 * χ ζ) * Real.exp (2 * χ ζ) := by
        rw [mul_assoc, hE, mul_one]
    _ ≤ C / massRadius μ ζ ^ 2 * (C * (Real.exp (2 * χ z) / massRadius μ z ^ 2)) *
          Real.exp (2 * χ ζ) := by
        have h0 : 0 ≤ C / massRadius μ ζ ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_right ((hsq z ζ).trans (mul_le_mul_of_nonneg_left hd h0))
          (Real.exp_nonneg _)
    _ = _ := by rw [mul_pow, div_pow, hE2]; field_simp

/-- The estimate (17) of Marzo and Ortega-Cerdà: if `D(z) ∩ D(ζ) = ∅` then
`|K(z, ζ)|² ≤ C ρ(z)⁻² ρ(ζ)⁻² e^{2φ(z)+2φ(ζ)-2ψ(z)}`, where `ψ` is centred at `ζ`. -/
private theorem norm_sq_le_exp_neg_psi_of_disjoint (Cd Cd' : ℝ≥0) (A : ℝ) (hA1 : 1 ≤ A) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), Continuous φ →
      IsDoublingMeasure μ Cd → ∀ Φ : ℂ → ℝ, IsRegularization φ μ Φ Cd' A →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ, Disjoint (rhoBall μ z 1) (rhoBall μ ζ 1) →
        ‖K z ζ‖ ^ 2 ≤ C * (1 / (massRadius μ z ^ 2 * massRadius μ ζ ^ 2)) *
          Real.exp (2 * φ z + 2 * φ ζ - 2 * psi μ ε ζ z) := by
  have hA : 0 < A := one_pos.trans_le hA1
  set κ : ℝ := A⁻¹ * Real.exp (-(4 * A)) / 64 with hκ
  obtain ⟨ε₁, hε₁, hε₁1, h32⟩ := lemma3_2 Cd (κ := κ) (by positivity)
  obtain ⟨ε₂, Cd'', A', hε₂, -, hA'1, h33⟩ := isDoublingWeight_sub_psi Cd Cd' A
  have hA' : 0 < A' := one_pos.trans_le hA'1
  set ε := min ε₁ ε₂
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt hε₁1
  obtain ⟨C₁, hC₁, h28a⟩ := norm_sq_le_lintegral_rhoBall Cd' A (r := 1 / 2) (by norm_num)
  obtain ⟨C₂, hC₂, h28b⟩ := lemma2_8a Cd'' (r := 1 / A') (by positivity)
  obtain ⟨A₃, γ, hA₃1, -, hcor⟩ := corollary3 Cd
  have hA₃ : 0 < A₃ := one_pos.trans_le hA₃1
  obtain ⟨Cc, hCc, hcut⟩ := exists_cutoff
  set C₄ : ℝ := 4 * Real.exp (4 * A) * (4 * A * Cc * A₃ ^ 2 * Real.exp 4)
  have : 0 < C₄ := by positivity
  set C₅ : ℝ := Real.exp (4 * A) * C₂ * A' ^ 2 * C₄ with hC₅
  have hC₅0 : 0 < C₅ := by positivity
  refine ⟨C₁ * C₅, ε, by positivity, hε0, hε1, fun φ μ hφc hμ Φ hΦ K hK z ζ hdisj ↦ ?_⟩
  have hρ := hμ.massRadius_pos
  obtain ⟨ν, hν, hνd, hρν⟩ := h33 ε hε0 (min_le_right _ _) φ μ hμ Φ hΦ ζ
  have hνμ := hν.isDoublingMeasure hνd
  obtain ⟨χ, hχ, hχ01, hχ1, hχs, hχd⟩ := hcut ζ (massRadius μ ζ) (hρ ζ)
  have hzU : z ∈ rhoBall μ z 1 := by
    rw [rhoBall, one_mul]; exact mem_ball_self (hρ z)
  have hχU : ∀ w ∈ rhoBall μ z 1, χ w = 0 := fun w hw ↦ by
    refine image_eq_zero_of_notMem_tsupport fun h ↦ Set.disjoint_left.1 hdisj hw ?_
    rw [rhoBall, one_mul]; exact hχs h
  obtain ⟨u, huC, huL, huo, hud, huh, huz⟩ :=
    exists_orthogonal_solution hφc hK z hχ hχ01 (U := rhoBall μ z 1) hzU hχU
  set I₀ : ℝ := ∫ w, ‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w)
  have hint := integrable_norm_sq_mul_cutoff hφc hK z hχ.continuous hχ01
  have hnn : ∀ w, 0 ≤ ‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w) := fun w ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (hχ01 w).1) (Real.exp_nonneg _)
  have hI0 : 0 ≤ I₀ := integral_nonneg hnn
  have hlint : ∫⁻ w, ENNReal.ofReal (‖K z w‖ ^ 2 * χ w * Real.exp (-2 * φ w)) =
      ENNReal.ofReal I₀ :=
    (ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)).symm
  -- step 3
  set ψ : ℂ → ℝ := psi μ ε ζ
  have hψ32 := fun w ↦ h32 ε hε0 (min_le_left _ _) μ hμ ζ w
  have hsupp : ∀ w, χ w ≠ 0 → massRadius μ w ≤ A₃ * massRadius μ ζ ∧ ψ w ≤ 2 := fun w ↦
    le_of_cutoff_ne_zero hρ hA₃ (fun r hr h ↦ (hcor μ hμ ζ w r hr h).1) hε0 hε1.le hχs
  have h3 : ∫⁻ w, ENNReal.ofReal (‖u w‖ ^ 2 * Real.exp (-2 * φ w + 2 * ψ w)) ≤
      ENNReal.ofReal (4 * Real.exp (4 * A) * (4 * A * Cc * A₃ ^ 2 * Real.exp 4) * I₀) :=
    lintegral_norm_sq_solution_le hφc hΦ (contDiff_psi μ hε0 ζ) (fun w ↦ avgPow_nonneg _ _)
      hρ hA hCc.le hκ
      (fun w ↦ (hψ32 w).1) (fun w ↦ (hψ32 w).2.1) huC huL huo hud (fun w ↦ (hχ01 w).1)
      hsupp hχd (by simpa only [RCLike.norm_conj] using hlint)
  -- step 4
  have hrν : rhoBall ν z (1 / A') ⊆ rhoBall μ z 1 := by
    refine ball_subset_ball ?_
    rw [one_mul, one_div, inv_mul_le_iff₀ hA']
    exact (hρν z).1
  have h4 : ‖u z‖ ^ 2 * Real.exp (-2 * φ z + 2 * ψ z) ≤
      Real.exp (4 * A) * C₂ * A' ^ 2 * (C₄ * I₀) / massRadius μ z ^ 2 :=
    norm_sq_le_of_meanValue_sub (s := rhoBall ν z (1 / A')) (S := univ) hC₂.le (hρ z)
      (hνμ.massRadius_pos z)
      (hρν z).2 hΦ.abs_sub_le (by positivity) (subset_univ _)
      (h28b _ ν hν hνd u z (huh.mono hrν)) (by rwa [Measure.restrict_univ])
  have h5 : I₀ ≤ C₅ * Real.exp (2 * φ z - 2 * ψ z) / massRadius μ z ^ 2 := by
    refine le_of_sq_mul_exp_neg_le hI0 hC₅0.le (hρ z) ?_
    have e : -(2 * φ z - 2 * ψ z) = -2 * φ z + 2 * ψ z := by ring
    rw [huz] at h4
    rw [e]
    refine h4.trans_eq ?_
    rw [hC₅]; ring
  have h1 : ‖K z ζ‖ ^ 2 * Real.exp (-2 * φ ζ) ≤ C₁ / massRadius μ ζ ^ 2 * I₀ :=
    norm_sq_mul_exp_le_of_meanValue hC₁.le (hρ ζ) hI0 (fun w hw ↦ hχ1 w hw) hlint
      (by simpa only [RCLike.norm_conj] using
        h28a φ μ Φ hρ hΦ (fun w ↦ conj (K z w)) ζ (hK.memFock z).1.differentiableOn)
  exact le_mul_exp_of_step_bounds hC₁.le (hρ z) (hρ ζ) h1 h5

/-- **Theorem 1.1** of Marzo and Ortega-Cerdà.  There are `C, ε > 0`, depending only on the
constants, with `|K(z, ζ)| ≤ C (ρ(z) ρ(ζ))⁻¹ e^{χ(z)+χ(ζ)} / exp((|z - ζ|/ρ(z))^ε)`. -/
private theorem norm_bergmanKernel_le_qdist (Cd Cd' : ℝ≥0) (A : ℝ) (hA1 : 1 ≤ A) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), Continuous φ →
      IsDoublingMeasure μ Cd → ∀ Φ : ℂ → ℝ, IsRegularization φ μ Φ Cd' A →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
          (Real.exp (φ z + φ ζ) / Real.exp ((dist z ζ / massRadius μ z) ^ ε)) := by
  obtain ⟨C₀, ε, hC₀, hε0, hε1, H⟩ := norm_sq_le_exp_neg_psi_of_disjoint Cd Cd' A hA1
  obtain ⟨C₁, hC₁, H1⟩ := norm_bergmanKernel_le_diag Cd' A
  obtain ⟨Ac, γ, hAc1, hγ0, hcor⟩ := corollary3 Cd
  have : 0 < Ac := one_pos.trans_le hAc1
  set B : ℝ := 1 + Ac * 2 ^ γ with hB
  have : 0 ≤ B := by positivity
  refine ⟨√C₀ + C₁ * Real.exp (B ^ ε), ε, by positivity, hε0, hε1,
    fun φ μ hφc hμ Φ hΦ K hK z ζ ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hρζ := hμ.massRadius_pos ζ
  set q : ℝ := dist z ζ / massRadius μ z with hq
  have hq0 : 0 ≤ q := div_nonneg dist_nonneg hρz.le
  by_cases hdisj : Disjoint (rhoBall μ z 1) (rhoBall μ ζ 1)
  · have h := H φ μ hφc hμ Φ hΦ K hK ζ z hdisj.symm
    have hsym : ‖K ζ z‖ = ‖K z ζ‖ := by rw [← hK.conj_symm z ζ, RCLike.norm_conj]
    have hψ : q ^ ε ≤ psi μ ε z ζ := by
      have h1 := rpow_le_avgPow hε0 ((ζ - z) / (massRadius μ z : ℂ))
      rwa [norm_div, Complex.norm_real, Real.norm_of_nonneg hρz.le, ← dist_eq_norm,
        dist_comm] at h1
    set X : ℝ := 1 / (massRadius μ z * massRadius μ ζ) *
      (Real.exp (φ z + φ ζ) / Real.exp (q ^ ε)) with hX
    have : 0 ≤ X := by positivity
    have h2 : ‖K z ζ‖ ^ 2 ≤ (√C₀ * X) ^ 2 := by
      rw [← hsym, mul_pow, Real.sq_sqrt hC₀.le]
      refine h.trans ?_
      have h3 : Real.exp (2 * φ ζ + 2 * φ z - 2 * psi μ ε z ζ) ≤
          (Real.exp (φ z + φ ζ) / Real.exp (q ^ ε)) ^ 2 := by
        rw [← Real.exp_sub, ← Real.exp_natCast_mul]
        refine Real.exp_le_exp.2 ?_
        push_cast; linarith
      have h4 : 1 / (massRadius μ ζ ^ 2 * massRadius μ z ^ 2) =
          (1 / (massRadius μ z * massRadius μ ζ)) ^ 2 := by ring
      rw [hX, mul_pow, ← h4, ← mul_assoc]
      gcongr
    have h5 := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h2
    refine h5.trans ?_
    rw [mul_assoc (√C₀ + _), ← hX]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · obtain ⟨w, hwz, hwζ⟩ := Set.not_disjoint_iff.1 hdisj
    rw [rhoBall, one_mul, mem_ball] at hwz hwζ
    have hd1 : dist z ζ < massRadius μ z + massRadius μ ζ :=
      (dist_triangle_left z ζ w).trans_lt (add_lt_add hwz hwζ)
    have hqB : q ≤ B := by
      rw [hq, div_le_iff₀ hρz]
      have h2γ : massRadius μ ζ ≤ Ac * 2 ^ γ * massRadius μ z := by
        rcases le_or_gt (massRadius μ ζ) (massRadius μ z) with h | h
        · refine h.trans (le_mul_of_one_le_left hρz.le ?_)
          have hγ : (1 : ℝ) ≤ 2 ^ γ := Real.one_le_rpow one_le_two hγ0.le
          exact one_le_mul_of_one_le_of_one_le hAc1 hγ
        · have h1 := (hcor μ hμ ζ z 2 one_le_two (by rw [dist_comm]; linarith)).2
          rwa [div_le_iff₀ hρz] at h1
      rw [hB]; linarith
    have hexp : 1 ≤ Real.exp (B ^ ε) / Real.exp (q ^ ε) := by
      rw [one_le_div (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (Real.rpow_le_rpow hq0 hqB hε0.le)
    set Y : ℝ := 1 / (massRadius μ z * massRadius μ ζ) * Real.exp (φ z + φ ζ) with hY
    have : 0 ≤ Y := by positivity
    calc ‖K z ζ‖ ≤ C₁ * Y := by
          refine (H1 φ μ Φ hμ.massRadius_pos hΦ K hK z ζ).trans_eq ?_
          rw [hY]; ring
      _ ≤ C₁ * Y * (Real.exp (B ^ ε) / Real.exp (q ^ ε)) :=
          le_mul_of_one_le_right (by positivity) hexp
      _ = C₁ * Real.exp (B ^ ε) * (1 / (massRadius μ z * massRadius μ ζ)) *
            (Real.exp (φ z + φ ζ) / Real.exp (q ^ ε)) := by rw [hY]; ring
      _ ≤ _ := by
          gcongr
          exact le_add_of_nonneg_left (Real.sqrt_nonneg _)

/-- Theorem 1.1 in terms of the distance `d_μ`, the estimate (3). -/
private theorem norm_bergmanKernel_le_phiDist (Cd Cd' : ℝ≥0) (A : ℝ) (hA1 : 1 ≤ A) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), Continuous φ →
      IsDoublingMeasure μ Cd → ∀ Φ : ℂ → ℝ, IsRegularization φ μ Φ Cd' A →
      ∀ K, IsBergmanKernel φ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
          (Real.exp (φ z + φ ζ) / Real.exp (phiDist μ z ζ ^ ε)) := by
  obtain ⟨C, ε, hC, hε0, hε1, H⟩ := norm_bergmanKernel_le_qdist Cd Cd' A hA1
  obtain ⟨A, δ, hAA1, hδ0, hδ1, hg⟩ := phiDist_global Cd
  have hA : 0 < A := one_pos.trans_le hAA1
  have hδε : 0 < δ * ε := mul_pos hδ0 hε0
  have hδε1 : δ * ε < 1 := by
    nlinarith
  obtain ⟨C', hC', H'⟩ := exists_exp_neg_mul_rpow_le (ε := δ * ε) (ε' := δ * ε / 2)
    (c := A⁻¹ ^ (δ * ε)) (by linarith) (by linarith) (by positivity)
  refine ⟨C * (Real.exp 1 * C'), δ * ε / 2, by positivity, by linarith, by linarith,
    fun φ μ hφc hμ Φ hΦ K hK z ζ ↦ ?_⟩
  have hρz := hμ.massRadius_pos z
  have hρζ := hμ.massRadius_pos ζ
  refine (H φ μ hφc hμ Φ hΦ K hK z ζ).trans ?_
  set q : ℝ := dist z ζ / massRadius μ z
  have hq0 : 0 ≤ q := div_nonneg dist_nonneg hρz.le
  set d := phiDist μ z ζ
  have hd0 : 0 ≤ d := phiDist_nonneg μ z ζ
  have h1 : (A⁻¹ * d) ^ (δ * ε) ≤ 1 + q ^ ε := by
    have h2 : 1 + d ≤ A * (1 + q) ^ (1 / δ) := (hg μ hμ z ζ).2
    have h3 : A⁻¹ * d ≤ (1 + q) ^ (1 / δ) := by
      rw [inv_mul_le_iff₀ hA]; linarith
    have h4 := Real.rpow_le_rpow (by positivity) h3 hδε.le
    rw [← Real.rpow_mul (by positivity)] at h4
    have e : 1 / δ * (δ * ε) = ε := by field_simp
    rw [e] at h4
    refine h4.trans ?_
    have h5 := Real.rpow_add_le_add_rpow zero_le_one hq0 hε0.le hε1.le
    rwa [Real.one_rpow] at h5
  have h6 : Real.exp (-q ^ ε) ≤ Real.exp 1 * C' * Real.exp (-d ^ (δ * ε / 2)) := by
    have h7 := H' d hd0
    rw [← Real.mul_rpow (by positivity) hd0] at h7
    calc Real.exp (-q ^ ε) ≤ Real.exp 1 * Real.exp (-(A⁻¹ * d) ^ (δ * ε)) := by
          rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [mul_assoc]; gcongr
  simp only [div_eq_mul_inv, ← Real.exp_neg]
  calc C * (1 / (massRadius μ z * massRadius μ ζ)) *
        (Real.exp (φ z + φ ζ) * Real.exp (-q ^ ε))
      ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
        (Real.exp (φ z + φ ζ) * (Real.exp 1 * C' * Real.exp (-d ^ (δ * ε / 2)))) := by
        gcongr
    _ = _ := by ring_nf


/-- The estimate of the Bergman kernel for a continuous weight `χ` that has a regularization at the
scale of a doubling measure `μ`. -/
theorem norm_bergmanKernel_le_of_isRegularization (Cd Cd' : ℝ≥0) (A : ℝ) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (χ : ℂ → ℝ) (μ : Measure ℂ), Continuous χ →
      IsDoublingMeasure μ Cd → ∀ Φ : ℂ → ℝ, IsRegularization χ μ Φ Cd' A →
      ∀ K, IsBergmanKernel χ K → ∀ z ζ,
        ‖K z ζ‖ ≤ C * (1 / (massRadius μ z * massRadius μ ζ)) *
          (Real.exp (χ z + χ ζ) / Real.exp (phiDist μ z ζ ^ ε)) := by
  by_cases hA : 1 ≤ A
  · exact norm_bergmanKernel_le_phiDist Cd Cd' A hA
  · exact ⟨1, 1 / 2, one_pos, by norm_num, by norm_num,
      fun χ μ _ _ Φ hΦ ↦ absurd hΦ.one_le hA⟩

/-- **Proposition 2.9 (a).** -/
theorem norm_fockKernel_le (Cd : ℝ≥0) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ K : ℂ → ℂ → ℂ, IsFockKernel φ μ K → ∀ z w,
      ‖K z w‖ ≤ C * Real.exp (φ z + φ w) * Real.exp (-phiDist μ z w ^ ε) := by
  obtain ⟨Cd', A, -, hreg⟩ := isRegularization_fockWeight Cd
  obtain ⟨C, ε, hC, hε0, hε1, H⟩ := norm_bergmanKernel_le_of_isRegularization Cd Cd' A
  refine ⟨C, ε, hC, hε0, hε1, fun φ μ hφ hd K hK z w ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨Φ, hΦ⟩ := hreg φ μ hφ hd
  refine (H _ μ (continuous_fockWeight hφ) hμ Φ hΦ K ((isFockKernel_iff hφ).1 hK) z w).trans_eq ?_
  have hz := massRadius_pos hφ z
  have hw := massRadius_pos hφ w
  have e : Real.exp (fockWeight φ μ z + fockWeight φ μ w) =
      Real.exp (φ z + φ w) * (massRadius μ z * massRadius μ w) := by
    rw [fockWeight, fockWeight, add_add_add_comm, Real.exp_add, Real.exp_add (Real.log _),
      Real.exp_log hz, Real.exp_log hw]
  rw [e, Real.exp_neg]
  field_simp

end RandomZeros
