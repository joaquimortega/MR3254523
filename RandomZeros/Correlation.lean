/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.System

/-!
# Facts on the normalized correlation

Symmetry and continuity of `|θ|`, the integrability of `h(z)² |θ(z, w)|`, and the
decomposition of a quadratic form with a symmetric kernel into a diagonal term and a difference
term.  They are used for the bounds of the variance and for the asymptotic normality.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- The normalized correlation is Hermitian. -/
theorem conj_corr (u : ℕ → ℂ → ℂ) (z w : ℂ) : conj (corr u z w) = corr u w z := by
  rw [corr, corr, map_div₀, conj_covKernel, Complex.conj_ofReal, mul_comm]

/-- The modulus of the normalized correlation is symmetric. -/
theorem norm_corr_comm (u : ℕ → ℂ → ℂ) (z w : ℂ) : ‖corr u w z‖ = ‖corr u z w‖ := by
  rw [← conj_corr u z w, RCLike.norm_conj]

/-- `|θ|` is continuous when the kernel does not vanish on the diagonal. -/
theorem continuous_norm_corr {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖ := by
  have h2 : Continuous fun w ↦ covKernel u w w :=
    hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id)
  refine (hu.continuous_covKernel.div (Complex.continuous_ofReal.comp
    (((Complex.continuous_re.comp (h2.comp continuous_fst)).mul
      (Complex.continuous_re.comp (h2.comp continuous_snd))).sqrt)) fun q ↦ ?_).norm
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos (hK q.1) (hK q.2))).ne'

/-- `h(z)² |θ(z, w)|` is integrable, with integral at most `C₁ ∫ h² ρ²`. -/
theorem integrable_sq_mul_norm_corr {u : ℕ → ℂ → ℂ} {μ : Measure ℂ} {h : ℂ → ℝ} {C₁ : ℝ}
    (hh : Continuous h) (hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖)
    (hhρ : Integrable fun z ↦ h z ^ 2 * massRadius μ z ^ 2)
    (H : ∀ z, (Integrable fun w ↦ ‖corr u z w‖) ∧ ∫ w, ‖corr u z w‖ ≤ C₁ * massRadius μ z ^ 2) :
    Integrable (fun p : ℂ × ℂ ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖) (volume.prod volume) ∧
      ∫ p : ℂ × ℂ, h p.1 ^ 2 * ‖corr u p.1 p.2‖ ∂volume.prod volume ≤
        C₁ * ∫ z, h z ^ 2 * massRadius μ z ^ 2 := by
  set F : ℂ × ℂ → ℝ := fun p ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖ with hF
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    (((hh.comp continuous_fst).pow 2).mul hcorr).aestronglyMeasurable
  have hFi : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hFm]
    refine ⟨.of_forall fun z ↦ ((H z).1.const_mul (h z ^ 2)), ?_⟩
    refine (hhρ.const_mul C₁).mono' hFm.norm.integral_prod_right' (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have e (w : ℂ) : ‖F (z, w)‖ = h z ^ 2 * ‖corr u z w‖ := Real.norm_of_nonneg (by positivity)
    simp only [e]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (H z).2 (sq_nonneg _)).trans_eq (by ring)
  have hFint : ∫ p, F p ∂volume.prod volume ≤ C₁ * ∫ z, h z ^ 2 * massRadius μ z ^ 2 := by
    rw [integral_prod _ hFi, ← integral_const_mul]
    refine integral_mono hFi.integral_prod_left (hhρ.const_mul _) fun z ↦ ?_
    simp only [hF]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (H z).2 (sq_nonneg _)).trans_eq (by ring)
  exact ⟨hFi, hFint⟩

/-- Since `|θ| ≤ 1`, the integrability of `h(z)² |θ(z, w)|` gives that of
`h(z)² |θ(z, w)|^m` for `m ≠ 0`. -/
theorem integrable_sq_mul_norm_corr_pow {u : ℕ → ℂ → ℂ} {h : ℂ → ℝ} (hh : Continuous h)
    (hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖) (h1θ : ∀ z w, ‖corr u z w‖ ≤ 1)
    (hF : Integrable (fun p : ℂ × ℂ ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖) (volume.prod volume))
    {m : ℕ} (hm : m ≠ 0) :
    Integrable (fun p : ℂ × ℂ ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ m) (volume.prod volume) := by
  refine hF.mono' (((hh.comp continuous_fst).pow 2).mul
    (hcorr.pow _)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) (h1θ _ _) hm) (sq_nonneg _)

/-- For a symmetric kernel `K` the quadratic form `∬ a(z) a(w) K(z, w)` is the diagonal term
`∬ a(z)² K(z, w)` minus half of the difference term `∬ (a(z) - a(w))² K(z, w)`. -/
theorem integral_integral_mul_mul_eq_sub {X : Type*} [MeasurableSpace X] {ν : Measure X}
    [SFinite ν] {a : X → ℝ} {K : X → X → ℝ} (hK : ∀ z w, K w z = K z w)
    (hG : Integrable (fun p : X × X ↦ a p.1 ^ 2 * K p.1 p.2) (ν.prod ν))
    (hD : Integrable (fun p : X × X ↦ (a p.1 - a p.2) ^ 2 * K p.1 p.2) (ν.prod ν)) :
    ∫ z, ∫ w, a z * a w * K z w ∂ν ∂ν =
      (∫ p, a p.1 ^ 2 * K p.1 p.2 ∂ν.prod ν) -
        (∫ p, (a p.1 - a p.2) ^ 2 * K p.1 p.2 ∂ν.prod ν) / 2 := by
  set G : X × X → ℝ := fun p ↦ a p.1 ^ 2 * K p.1 p.2 with hGdef
  set D : X × X → ℝ := fun p ↦ (a p.1 - a p.2) ^ 2 * K p.1 p.2 with hDdef
  have hGs : Integrable (fun p ↦ G p.swap) (ν.prod ν) := hG.swap
  have e : (fun p : X × X ↦ a p.1 * a p.2 * K p.1 p.2) =
      fun p ↦ (G p + G p.swap) / 2 - D p / 2 := by
    funext p
    simp only [hGdef, hDdef, Prod.fst_swap, Prod.snd_swap, hK p.1 p.2]
    ring
  have hGG : Integrable (fun p ↦ (G p + G p.swap) / 2) (ν.prod ν) := (hG.add hGs).div_const 2
  have hi : Integrable (fun p : X × X ↦ a p.1 * a p.2 * K p.1 p.2) (ν.prod ν) := by
    rw [e]; exact hGG.sub (hD.div_const 2)
  rw [← integral_prod _ hi, e, integral_sub hGG (hD.div_const 2), integral_div, integral_div,
    integral_add hG hGs, integral_prod_swap G]
  ring

end RandomZeros
