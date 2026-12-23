/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.VarianceLower.Correlation
import RandomZeros.VarianceLower.Positivity

/-!
# The estimate for one term of the variance series

For `n ≥ 1` and `a = Δψ` the form `∬ a a |θ|^{2n}` is split into a diagonal term, bounded from
below by `(c/n) ∫ a² ρ²`, and a difference term, bounded from above by
`C qⁿ ∫ a² ρ² + (C/n²) ∫ A² ρ⁴`.

## Implementation notes

* In `le_integral_mul_corr_pow` the far part is bounded using only `∫ |θ(z, w)| dm(w)`, by symmetry.
  The hypothesis `0 ≤ A z` of the statement is not used.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- The lower bound `∫ |θ(z, w)|^{2n} dm(w) ≥ π ρ(z)² / (4 C n)`, from `1 - |θ|² ≤ C q²`. -/
theorem le_integral_norm_corr_pow {u : ℕ → ℂ → ℂ} {μ : Measure ℂ} {z : ℂ} {C₀ : ℝ}
    {n : ℕ} (hC₀0 : 0 < C₀) (hn0 : (0 : ℝ) < n) (hρ : 0 < massRadius μ z)
    (hcont : Continuous fun w ↦ ‖corr u z w‖) (hint : Integrable fun w ↦ ‖corr u z w‖)
    (hpow : ∀ w, ‖corr u z w‖ ^ (2 * n) ≤ ‖corr u z w‖)
    (hsub : ∀ w, 1 - ‖corr u z w‖ ^ 2 ≤ C₀ * qdist μ z w ^ 2) :
    Real.pi / (4 * C₀) / n * massRadius μ z ^ 2 ≤ ∫ w, ‖corr u z w‖ ^ (2 * n) := by
  set r := massRadius μ z / √(2 * C₀ * n) with hr
  have h2Cn : 0 < 2 * C₀ * n := by positivity
  have hr0 : 0 < r := div_pos hρ (Real.sqrt_pos.2 h2Cn)
  have hr2 : r ^ 2 = massRadius μ z ^ 2 / (2 * C₀ * n) := by
    rw [hr, div_pow, Real.sq_sqrt h2Cn.le]
  have hi : Integrable fun w ↦ ‖corr u z w‖ ^ (2 * n) :=
    hint.mono' (hcont.pow
      _).aestronglyMeasurable (.of_forall fun w ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpow w)
  have hhalf : ∀ w ∈ ball z r, (1 : ℝ) / 2 ≤ ‖corr u z w‖ ^ (2 * n) := by
    intro w hw
    rw [mem_ball'] at hw
    have h1 : 1 - ‖corr u z w‖ ^ 2 ≤ (2 * n : ℝ)⁻¹ := by
      have h2 : qdist μ z w ^ 2 ≤ (2 * C₀ * n)⁻¹ := by
        have h3 : dist z w ^ 2 ≤ r ^ 2 := by
          have := dist_nonneg (x := z) (y := w)
          gcongr
        rw [qdist, div_pow, div_le_iff₀ (pow_pos hρ 2)]
        exact h3.trans_eq (hr2.trans (by ring))
      refine (hsub w).trans ?_
      refine (mul_le_mul_of_nonneg_left h2 hC₀0.le).trans_eq ?_
      field_simp
    have hb := one_add_mul_le_pow (a := ‖corr u z w‖ ^ 2 - 1)
      (by nlinarith [norm_nonneg (corr u z w)]) n
    rw [add_sub_cancel, ← pow_mul] at hb
    refine le_trans ?_ hb
    have h4 : (n : ℝ) * (1 - ‖corr u z w‖ ^ 2) ≤ 1 / 2 := by
      refine (mul_le_mul_of_nonneg_left h1 hn0.le).trans_eq ?_
      field_simp
    linarith
  have h5 : ∫ _ in ball z r, (1 : ℝ) / 2 ≤ ∫ w in ball z r, ‖corr u z w‖ ^ (2 * n) :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hi.integrableOn
      measurableSet_ball hhalf
  have h6 := h5.trans (setIntegral_le_integral hi (.of_forall fun w ↦ by positivity))
  rw [setIntegral_const, smul_eq_mul, measureReal_def, volume_ball_eq_ofReal z hr0.le,
    ENNReal.toReal_ofReal (by positivity), hr2] at h6
  refine le_trans (le_of_eq ?_) h6
  field_simp
  ring

/-- The lower bound of the diagonal term: `∬ h(z)² |θ(z, w)|^{2n} ≥ (π / (4 C n)) ∫ h² ρ²`. -/
theorem le_integral_sq_mul_norm_corr_pow {u : ℕ → ℂ → ℂ} {μ : Measure ℂ} {h : ℂ → ℝ} {C₀ : ℝ}
    {n : ℕ} (hC₀0 : 0 < C₀) (hn : 1 ≤ n) (hρ0 : ∀ z, 0 < massRadius μ z)
    (hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖) (h1θ : ∀ z w, ‖corr u z w‖ ≤ 1)
    (hint : ∀ z, Integrable fun w ↦ ‖corr u z w‖)
    (hsub : ∀ z w, 1 - ‖corr u z w‖ ^ 2 ≤ C₀ * qdist μ z w ^ 2)
    (hhρ : Integrable fun z ↦ h z ^ 2 * massRadius μ z ^ 2)
    (hGi : Integrable (fun p : ℂ × ℂ ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ (2 * n))
      (volume.prod volume)) :
    Real.pi / (4 * C₀) / n * (∫ z, h z ^ 2 * massRadius μ z ^ 2) ≤
      ∫ p : ℂ × ℂ, h p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ (2 * n) ∂volume.prod volume := by
  rw [integral_prod _ hGi, ← integral_const_mul]
  refine integral_mono (hhρ.const_mul _) hGi.integral_prod_left fun z ↦ ?_
  simp only
  rw [integral_const_mul]
  have key := le_integral_norm_corr_pow (C₀ := C₀) (n := n) hC₀0 (by exact_mod_cast hn) (hρ0 z)
    (hcorr.comp (continuous_const.prodMk continuous_id)) (hint z)
    (fun w ↦ pow_le_of_le_one (norm_nonneg _) (h1θ z w) (by omega)) (hsub z)
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left key (sq_nonneg (h z)))

/-- Near the diagonal, `|θ(z, w)|^{2n}` is at most a Gaussian of variance `≃ ρ(z)²/n`. -/
private theorem norm_corr_pow_le_exp {u : ℕ → ℂ → ℂ} {μ : Measure ℂ} {C₀ : ℝ} {z w : ℂ}
    (hρ : 0 < massRadius μ z)
    (hlow : C₀⁻¹ * min 1 (qdist μ z w) ^ 2 ≤ 1 - ‖corr u z w‖ ^ 2)
    (hzw : dist z w < massRadius μ z / 4) (n : ℕ) :
    ‖corr u z w‖ ^ (2 * n) ≤ Real.exp (-(n / (C₀ * massRadius μ z ^ 2)) * ‖z - w‖ ^ 2) := by
  have hq4 : qdist μ z w < 1 / 4 := by
    rw [qdist, div_lt_iff₀ hρ]; linarith
  rw [min_eq_right (by linarith)] at hlow
  have h1 : ‖corr u z w‖ ^ 2 ≤ Real.exp (-(C₀⁻¹ * qdist μ z w ^ 2)) := by
    have := Real.add_one_le_exp (-(C₀⁻¹ * qdist μ z w ^ 2))
    linarith
  rw [pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h1 n).trans_eq ?_
  rw [← Real.exp_natCast_mul, qdist, dist_eq_norm]
  congr 1
  ring

/-- Far from the diagonal, `|θ(z, w)|^{2n}` is at most `q^{n-1} |θ(z, w)|` with `q < 1`. -/
private theorem norm_corr_pow_le_geom {u : ℕ → ℂ → ℂ} {μ : Measure ℂ} {C₀ : ℝ} {z w : ℂ}
    (hC₀0 : 0 < C₀) (hρ : 0 < massRadius μ z)
    (hlow : C₀⁻¹ * min 1 (qdist μ z w) ^ 2 ≤ 1 - ‖corr u z w‖ ^ 2)
    (hzw : massRadius μ z / 4 ≤ dist z w) (h1θ : ‖corr u z w‖ ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    ‖corr u z w‖ ^ (2 * n) ≤ (1 - (16 * C₀)⁻¹) ^ (n - 1) * ‖corr u z w‖ := by
  have hq4 : 1 / 4 ≤ qdist μ z w := by
    rw [qdist, le_div_iff₀ hρ]; linarith
  have h1 : ‖corr u z w‖ ^ 2 ≤ 1 - (16 * C₀)⁻¹ := by
    have h2 : (1 / 4 : ℝ) ^ 2 ≤ min 1 (qdist μ z w) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (le_min (by norm_num) hq4) 2
    have h3 := (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hC₀0.le)).trans hlow
    have h4 : C₀⁻¹ * (1 / 4 : ℝ) ^ 2 = (16 * C₀)⁻¹ := by
      rw [mul_inv]; ring
    linarith
  have e : ‖corr u z w‖ ^ (2 * n) = (‖corr u z w‖ ^ 2) ^ (n - 1) * ‖corr u z w‖ ^ 2 := by
    rw [← pow_succ, ← pow_mul]; congr 1; omega
  rw [e]
  exact mul_le_mul (pow_le_pow_left₀ (sq_nonneg _) h1 _)
    (pow_le_of_le_one (norm_nonneg _) h1θ two_ne_zero) (sq_nonneg _)
    (pow_nonneg ((sq_nonneg _).trans h1) _)

/-- The second moment of a Gaussian, centred at `z`. -/
private theorem integral_norm_sub_sq_mul_exp (z : ℂ) {b : ℝ} (hb : 0 < b) :
    (Integrable fun w : ℂ ↦ ‖z - w‖ ^ 2 * Real.exp (-b * ‖z - w‖ ^ 2)) ∧
      ∫ w : ℂ, ‖z - w‖ ^ 2 * Real.exp (-b * ‖z - w‖ ^ 2) = Real.pi / b ^ 2 := by
  have h1 := Complex.integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2) one_le_two
    (by norm_num) hb
  have e : (2 * Real.pi / 2) * b ^ (-(2 + 2) / 2 : ℝ) * Real.Gamma ((2 + 2) / 2) =
      Real.pi / b ^ 2 := by
    rw [show ((2 : ℝ) + 2) / 2 = 2 by norm_num, Real.Gamma_two,
      show (-(2 + 2) / 2 : ℝ) = -2 by norm_num, Real.rpow_neg hb.le, Real.rpow_two]
    ring
  rw [e] at h1
  simp only [Real.rpow_two] at h1
  have h2 : Integrable fun x : ℂ ↦ ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2) := by
    by_contra hc
    rw [integral_undef hc] at h1
    exact (div_pos Real.pi_pos (pow_pos hb 2)).ne h1
  exact ⟨h2.comp_sub_left z, (integral_sub_left_eq_self
    (fun x : ℂ ↦ ‖x‖ ^ 2 * Real.exp (-b * ‖x‖ ^ 2)) volume z).trans h1⟩

/-- The integral of `A(z)²` against the second moments of the Gaussians of variance `≃ ρ(z)²/n`
is `(π C² / n²) ∫ A² ρ⁴`. -/
private theorem integral_sq_mul_gaussian {μ : Measure ℂ} {A : ℂ → ℝ} {C₀ : ℝ} {n : ℕ}
    (hC₀0 : 0 < C₀) (hn0 : (0 : ℝ) < n) (hρ0 : ∀ z, 0 < massRadius μ z) (hAm : Measurable A)
    (hAi : Integrable fun z ↦ A z ^ 2 * massRadius μ z ^ 4) :
    Integrable (fun p : ℂ × ℂ ↦ A p.1 ^ 2 * (‖p.1 - p.2‖ ^ 2 *
        Real.exp (-(n / (C₀ * massRadius μ p.1 ^ 2)) * ‖p.1 - p.2‖ ^ 2))) (volume.prod volume) ∧
      ∫ p : ℂ × ℂ, A p.1 ^ 2 * (‖p.1 - p.2‖ ^ 2 *
        Real.exp (-(n / (C₀ * massRadius μ p.1 ^ 2)) * ‖p.1 - p.2‖ ^ 2)) ∂volume.prod volume =
        Real.pi * C₀ ^ 2 / n ^ 2 * ∫ z, A z ^ 2 * massRadius μ z ^ 4 := by
  set Bn : ℂ × ℂ → ℝ := fun p ↦ A p.1 ^ 2 *
    (‖p.1 - p.2‖ ^ 2 * Real.exp (-(n / (C₀ * massRadius μ p.1 ^ 2)) * ‖p.1 - p.2‖ ^ 2)) with hBn
  have hBn0 (p : ℂ × ℂ) : 0 ≤ Bn p := by positivity
  have hBnm : AEStronglyMeasurable Bn (volume.prod volume) := by
    have h1 : Measurable fun p : ℂ × ℂ ↦ massRadius μ p.1 :=
      (continuous_massRadius μ).measurable.comp measurable_fst
    have h2 : Measurable fun p : ℂ × ℂ ↦ ‖p.1 - p.2‖ ^ 2 :=
      (measurable_fst.sub measurable_snd).norm.pow_const 2
    exact (((hAm.comp measurable_fst).pow_const 2).mul (h2.mul
      (((measurable_const.div (measurable_const.mul (h1.pow_const 2))).neg.mul
        h2).exp))).aestronglyMeasurable
  have hBnz (z : ℂ) : (Integrable fun w ↦ Bn (z, w)) ∧
      ∫ w, Bn (z, w) = Real.pi * C₀ ^ 2 / n ^ 2 * (A z ^ 2 * massRadius μ z ^ 4) := by
    have hρz := hρ0 z
    obtain ⟨h1, h2⟩ := integral_norm_sub_sq_mul_exp z (b := n / (C₀ * massRadius μ z ^ 2))
      (div_pos hn0 (mul_pos hC₀0 (pow_pos hρz 2)))
    refine ⟨h1.const_mul (A z ^ 2), ?_⟩
    simp only [hBn]
    rw [integral_const_mul, h2]
    field_simp
  have hBni : Integrable Bn (volume.prod volume) := by
    rw [integrable_prod_iff hBnm]
    refine ⟨.of_forall fun z ↦ (hBnz z).1, ?_⟩
    refine (hAi.const_mul (Real.pi * C₀ ^ 2 / n ^ 2)).congr (.of_forall fun z ↦ ?_)
    simp only [Real.norm_of_nonneg (hBn0 _)]
    exact (hBnz z).2.symm
  refine ⟨hBni, ?_⟩
  rw [integral_prod _ hBni, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun z ↦ (hBnz z).2)

/-- The upper bound of the difference term
`∬ (h(z) - h(w))² |θ(z, w)|^{2n} ≤ 4 q^{n-1} ∬ h(z)² |θ| + (π C² / n²) ∫ A² ρ⁴`, with
`q = 1 - 1/(16 C)`: near the diagonal `h` is Lipschitz, far from it `|θ|` is small. -/
private theorem integral_sq_sub_mul_norm_corr_pow_le {u : ℕ → ℂ → ℂ} {μ : Measure ℂ}
    {h A : ℂ → ℝ} {C₀ T : ℝ} {n : ℕ} (hC₀1 : 1 ≤ C₀) (hn : 1 ≤ n)
    (hρ0 : ∀ z, 0 < massRadius μ z) (hh : Continuous h)
    (hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖) (h1θ : ∀ z w, ‖corr u z w‖ ≤ 1)
    (hlow : ∀ z w, C₀⁻¹ * min 1 (qdist μ z w) ^ 2 ≤ 1 - ‖corr u z w‖ ^ 2)
    (hFi : Integrable (fun p : ℂ × ℂ ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖) (volume.prod volume))
    (hFint : ∫ p : ℂ × ℂ, h p.1 ^ 2 * ‖corr u p.1 p.2‖ ∂volume.prod volume ≤ T)
    (hAm : Measurable A)
    (hA : ∀ z w, dist z w < massRadius μ z / 4 → |h z - h w| ≤ A z * dist z w)
    (hAi : Integrable fun z ↦ A z ^ 2 * massRadius μ z ^ 4) :
    Integrable (fun p : ℂ × ℂ ↦ (h p.1 - h p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ (2 * n))
        (volume.prod volume) ∧
      ∫ p : ℂ × ℂ, (h p.1 - h p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ (2 * n) ∂volume.prod volume ≤
        4 * (1 - (16 * C₀)⁻¹) ^ (n - 1) * T +
          Real.pi * C₀ ^ 2 / n ^ 2 * ∫ z, A z ^ 2 * massRadius μ z ^ 4 := by
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀1
  set q : ℝ := 1 - (16 * C₀)⁻¹ with hq
  have hq0 : 0 ≤ q := sub_nonneg.2 (inv_le_one_of_one_le₀ (by linarith))
  set F : ℂ × ℂ → ℝ := fun p ↦ h p.1 ^ 2 * ‖corr u p.1 p.2‖ with hF
  set D : ℂ × ℂ → ℝ := fun p ↦ (h p.1 - h p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ (2 * n)
  set Bf : ℂ × ℂ → ℝ := fun p ↦ 2 * q ^ (n - 1) * (F p + F p.swap) with hBf
  set Bn : ℂ × ℂ → ℝ := fun p ↦ A p.1 ^ 2 *
    (‖p.1 - p.2‖ ^ 2 * Real.exp (-(n / (C₀ * massRadius μ p.1 ^ 2)) * ‖p.1 - p.2‖ ^ 2))
  obtain ⟨hBni, hBnint⟩ := integral_sq_mul_gaussian (n := n) hC₀0 (by exact_mod_cast hn) hρ0 hAm
    hAi
  have hBfi : Integrable Bf (volume.prod volume) := (hFi.add hFi.swap).const_mul _
  have hBfint : ∫ p, Bf p ∂volume.prod volume ≤ 4 * q ^ (n - 1) * T := by
    rw [hBf, integral_const_mul, integral_add hFi (by exact hFi.swap), integral_prod_swap F]
    refine (mul_le_mul_of_nonneg_left (add_le_add hFint hFint)
      (mul_nonneg zero_le_two (pow_nonneg hq0 _))).trans_eq ?_
    ring
  have hDle (p : ℂ × ℂ) : D p ≤ Bf p + Bn p := by
    obtain ⟨z, w⟩ := p
    have hBf0 : 0 ≤ Bf (z, w) :=
      mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hq0 _))
        (add_nonneg (by positivity) (by simp only [hF, Prod.swap]; positivity))
    have hBn0 : 0 ≤ Bn (z, w) := by positivity
    by_cases hzw : dist z w < massRadius μ z / 4
    · have h2 := norm_corr_pow_le_exp (hρ0 z) (hlow z w) hzw n
      have h3 : (h z - h w) ^ 2 ≤ A z ^ 2 * ‖z - w‖ ^ 2 := by
        rw [← sq_abs (h z - h w), ← mul_pow, ← dist_eq_norm]
        exact pow_le_pow_left₀ (abs_nonneg _) (hA z w hzw) 2
      refine le_trans ?_ (le_add_of_nonneg_left hBf0)
      exact (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq (mul_assoc _ _ _)
    · have h2 := norm_corr_pow_le_geom hC₀0 (hρ0 z) (hlow z w) (not_lt.1 hzw) (h1θ z w) hn
      rw [← hq] at h2
      have h3 : (h z - h w) ^ 2 ≤ 2 * (h z ^ 2 + h w ^ 2) := by
        nlinarith [sq_nonneg (h z + h w)]
      refine le_trans ?_ (le_add_of_nonneg_right hBn0)
      refine (mul_le_mul h3 h2 (by positivity) (by positivity)).trans_eq ?_
      simp only [hBf, hF, Prod.swap, norm_corr_comm u z w]
      ring
  have hDi : Integrable D (volume.prod volume) := by
    refine (hBfi.add hBni).mono' ((((hh.comp continuous_fst).sub (hh.comp continuous_snd)).pow
      2).mul (hcorr.pow _)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hDle p
  refine ⟨hDi, (integral_mono hDi (g := fun p ↦ Bf p + Bn p) (hBfi.add hBni) hDle).trans ?_⟩
  rw [integral_add hBfi hBni, hBnint]
  exact add_le_add hBfint le_rfl

/-- The estimate for one term: with `a = Δψ` and `A z` a bound for the gradient of `a` on
`D(z, ρ(z)/4)`,
`∬ a a |θ|^{2n} ≥ (c/n - C qⁿ) ∫ a² ρ² - (C/n²) ∫ A² ρ⁴`. -/
theorem le_integral_mul_corr_pow (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' C' q : ℝ, 0 < c' ∧ 0 < C' ∧
    0 < q ∧ q < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε → ∀ n : ℕ, 1 ≤ n →
    ∀ h A : ℂ → ℝ, Continuous h → HasCompactSupport h → Measurable A → (∀ z, 0 ≤ A z) →
      (∀ z w, dist z w < massRadius μ z / 4 → |h z - h w| ≤ A z * dist z w) →
      (Integrable fun z ↦ A z ^ 2 * massRadius μ z ^ 4) →
      (c' / n - C' * q ^ n) * (∫ z, h z ^ 2 * massRadius μ z ^ 2) -
          C' / n ^ 2 * (∫ z, A z ^ 2 * massRadius μ z ^ 4) ≤
        ∫ z, ∫ w, h z * h w * ‖corr u z w‖ ^ (2 * n) := by
  obtain ⟨C₁, -, H⟩ := integral_norm_corr_le Cd C c ε
  set C₀ := max C 1
  have hC₀1 : 1 ≤ C₀ := le_max_right _ _
  have hC₀0 : 0 < C₀ := one_pos.trans_le hC₀1
  set q : ℝ := 1 - (16 * C₀)⁻¹ with hq
  have hq0 : 0 < q := by
    have : (16 * C₀)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hq1 : q < 1 := by
    have : 0 < (16 * C₀)⁻¹ := inv_pos.2 (by linarith)
    linarith
  set C' := max (2 * C₁ / q) (Real.pi * C₀ ^ 2)
  have hC'0 : 0 < C' := lt_max_of_lt_right (mul_pos Real.pi_pos (pow_pos hC₀0 2))
  refine ⟨Real.pi / (4 * C₀), C', q, div_pos Real.pi_pos (by linarith), hC'0, hq0, hq1, ?_⟩
  intro φ μ hφ hμ u hu n hn h A hh hhc hAm _ hA hAi
  have hg := hu.isGAFSystem hφ
  have hC : 0 < C := one_pos.trans_le hu.one_le
  have hCC : C₀ = C := max_eq_left hu.one_le
  have hK (z : ℂ) : 0 < (covKernel u z z).re :=
    (mul_pos (inv_pos.2 hC) (Real.exp_pos _)).trans_le (hu.le_diag z)
  have hρ0 := (hφ.isDoublingMeasure hμ).massRadius_pos
  have hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖ := continuous_norm_corr hg hK
  have h1θ (z w : ℂ) : ‖corr u z w‖ ≤ 1 := norm_corr_le_one hg.summable z w
  have hhρ : Integrable fun z ↦ h z ^ 2 * massRadius μ z ^ 2 :=
    ((hh.pow 2).mul ((continuous_massRadius μ).pow 2)).integrable_of_hasCompactSupport
      (by rw [sq h]; exact hhc.mul_right.mul_right)
  set X := ∫ z, h z ^ 2 * massRadius μ z ^ 2 with hX
  set Y := ∫ z, A z ^ 2 * massRadius μ z ^ 4 with hY
  have hX0 : 0 ≤ X := integral_nonneg fun z ↦ by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun z ↦ by positivity
  obtain ⟨hFi, hFint⟩ := integrable_sq_mul_norm_corr hh hcorr hhρ (H φ μ hφ hμ u hu)
  have hGi := integrable_sq_mul_norm_corr_pow hh hcorr h1θ hFi (m := 2 * n) (by omega)
  have hmain := le_integral_sq_mul_norm_corr_pow hC₀0 hn hρ0 hcorr h1θ
    (fun z ↦ (H φ μ hφ hμ u hu z).1) (fun z w ↦ (hu.one_sub_le z w).trans_eq (by rw [hCC]))
    hhρ hGi
  obtain ⟨hDi, hDint⟩ := integral_sq_sub_mul_norm_corr_pow_le (n := n) hC₀1 hn hρ0 hh hcorr h1θ
    (fun z w ↦ by rw [hCC]; exact hu.le_one_sub z w) hFi hFint hAm hA hAi
  rw [← hX] at hmain hDint
  rw [← hY, ← hq] at hDint
  have hid := integral_integral_mul_mul_eq_sub (ν := volume) (a := h)
    (K := fun z w ↦ ‖corr u z w‖ ^ (2 * n))
    (fun z w ↦ by simp only [norm_corr_comm u z w]) hGi hDi
  rw [hid]
  have hq' : 2 * q ^ (n - 1) * C₁ ≤ C' * q ^ n := by
    have e : q ^ n = q ^ (n - 1) * q := by rw [← pow_succ]; congr 1; omega
    have h1 : 2 * C₁ ≤ C' * q := (div_le_iff₀ hq0).1 (le_max_left _ _)
    rw [e]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0.le (n - 1))).trans
      (le_of_eq ?_)) <;> ring
  have hC'2 : Real.pi * C₀ ^ 2 / n ^ 2 * Y ≤ C' / n ^ 2 * Y := by
    have : Real.pi * C₀ ^ 2 ≤ C' := le_max_right _ _
    gcongr
  have h7 := mul_le_mul_of_nonneg_right hq' hX0
  have h8 : 0 ≤ C' / n ^ 2 * Y := mul_nonneg (div_nonneg hC'0.le (sq_nonneg _)) hY0
  rw [sub_mul]
  linarith

end RandomZeros
