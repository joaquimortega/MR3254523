/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.VarianceLower.Radius
public import RandomZeros.VarianceLower.Taylor
public import RandomZeros.VarianceLower.Term
import RandomZeros.VarianceLower.Gradient
public import RandomZeros.VarianceLower.Positivity

/-!
# Lower bound for the variance of the smooth linear statistics

The lower bound of Theorem 1.3.  The proof in the paper has a gap, because the radii `ρ_L` at
different points of the support are not comparable uniformly in `L`; the argument here is different
(see `NOTEBOOK.md`).

With `a = Δψ`, the variance is a multiple of `∬ a a Li₂(|θ|²)`, a series of nonnegative terms.  It
is bounded from below by one term `∬ a a |θ|^{2n}` with `n` large and fixed.  The parts of the proof
are in the folder `RandomZeros/VarianceLower`:

* `Positivity`: every term of the series is nonnegative;
* `Correlation`: facts on `|θ|` and the splitting of a quadratic form;
* `Term`: the estimate of one term, given a bound `A` for the gradient of `a`;
* `Taylor`: the gradient of a smooth function at the scale of a disc;
* `Gradient`: the construction of `A` and the bound for `∫ A² ρ⁴`;
* `Radius`: the radii of `L μ` on a bounded set lie between two negative powers of `L`.

## Implementation notes

* NOTEBOOK (p. 756): the error term of the paper is `∫ |Δψ| o(ρ_L²)`, not `o(∫ (Δψ)² ρ_L²)`; the
  proof here uses one large term of the series of the dilogarithm instead.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

/-- The Laplacian of a smooth function is smooth. -/
theorem contDiff_laplacian {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (Δ ψ) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  have h : ContDiff ℝ (⊤ : ℕ∞) (iteratedFDeriv ℝ 2 ψ) :=
    hψ.iteratedFDeriv_right (by exact_mod_cast le_rfl)
  exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ ![1, 1]).contDiff.comp h).add
    ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ℂ) ℝ ![I, I]).contDiff.comp h)

/-- The series of the variance is at least any of its terms. -/
private theorem integral_mul_corr_pow_le_dilog {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) {a : ℂ → ℝ} (ha : Continuous a)
    (hac : HasCompactSupport a) (n : ℕ) (hn : 1 ≤ n) :
    (∫ z, ∫ w, a z * a w * ‖corr u z w‖ ^ (2 * n)) / n ^ 2 ≤
      ∫ z, ∫ w, a z * a w * dilog (‖corr u z w‖ ^ 2) := by
  have hcorr := continuous_norm_corr hu hK
  have h1θ (z w : ℂ) : ‖corr u z w‖ ≤ 1 := norm_corr_le_one hu.summable z w
  set F : ℕ → ℂ × ℂ → ℝ := fun m p ↦
    a p.1 * a p.2 * ‖corr u p.1 p.2‖ ^ (2 * (m + 1)) / ((m : ℝ) + 1) ^ 2 with hF
  have hai := ha.integrable_of_hasCompactSupport (μ := volume) hac
  have haa : Integrable (fun p : ℂ × ℂ ↦ |a p.1| * |a p.2|) (volume.prod volume) :=
    hai.abs.mul_prod hai.abs
  have hbound (m : ℕ) (p : ℂ × ℂ) : ‖F m p‖ ≤ |a p.1| * |a p.2| * (1 / ((m : ℝ) + 1) ^ 2) := by
    simp only [hF, norm_div, norm_mul, norm_pow, Real.norm_eq_abs]
    rw [mul_one_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1), abs_norm]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) (h1θ _ _))) (by positivity)
  have hFc (m : ℕ) : Continuous (F m) :=
    (((ha.comp continuous_fst).mul (ha.comp continuous_snd)).mul (hcorr.pow _)).div_const _
  have hFi (m : ℕ) : Integrable (F m) (volume.prod volume) :=
    (haa.mul_const _).mono' (hFc m).aestronglyMeasurable (.of_forall (hbound m))
  have hsq : Summable fun m : ℕ ↦ 1 / ((m : ℝ) + 1) ^ 2 := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using h
  have hsum : Summable fun m ↦ ∫ p, ‖F m p‖ ∂volume.prod volume := by
    refine Summable.of_nonneg_of_le (fun m ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hsq.mul_left (∫ p : ℂ × ℂ, |a p.1| * |a p.2| ∂volume.prod volume))
    rw [← integral_mul_const]
    exact integral_mono (hFi m).norm (haa.mul_const _) (hbound m)
  have hsumF (p : ℂ × ℂ) : ∑' m, F m p = a p.1 * a p.2 * dilog (‖corr u p.1 p.2‖ ^ 2) := by
    rw [dilog, ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    simp only [hF]
    rw [← pow_mul, mul_div_assoc]
  have hdi : Integrable (fun p : ℂ × ℂ ↦ a p.1 * a p.2 * dilog (‖corr u p.1 p.2‖ ^ 2))
      (volume.prod volume) := by
    have hm : Measurable fun p ↦ ∑' m, F m p :=
      measurable_of_tendsto_metrizable (f := fun N p ↦ ∑ m ∈ Finset.range N, F m p)
        (fun N ↦ Finset.measurable_sum _ fun m _ ↦ (hFc m).measurable)
        (tendsto_pi_nhds.2 fun p ↦
          (Summable.of_norm_bounded (hsq.mul_left _) fun m ↦ hbound m p).hasSum.tendsto_sum_nat)
    rw [funext hsumF] at hm
    refine (haa.mul_const 2).mono' hm.aestronglyMeasurable (.of_forall fun p ↦ ?_)
    have h0 := norm_nonneg (corr u p.1 p.2)
    have h2 : ‖corr u p.1 p.2‖ ^ 2 ≤ 1 := pow_le_one₀ h0 (h1θ _ _)
    obtain ⟨hd1, hd2⟩ := dilog_bounds (sq_nonneg _) h2
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_of_nonneg ((sq_nonneg _).trans hd1)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hterm (m : ℕ) : (∫ p, F m p ∂volume.prod volume) =
      (∫ z, ∫ w, a z * a w * ‖corr u z w‖ ^ (2 * (m + 1))) / ((m : ℝ) + 1) ^ 2 := by
    have hi : Integrable (fun p : ℂ × ℂ ↦ a p.1 * a p.2 * ‖corr u p.1 p.2‖ ^ (2 * (m + 1)))
        (volume.prod volume) := by
      refine haa.mono' (((ha.comp continuous_fst).mul (ha.comp continuous_snd)).mul
        (hcorr.pow _)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
      rw [norm_mul, norm_mul, norm_pow, norm_norm, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) (h1θ _ _))
    simp only [hF]
    rw [integral_div, integral_prod _ hi]
  have hnn (m : ℕ) : 0 ≤ ∫ p, F m p ∂volume.prod volume := by
    rw [hterm]
    exact div_nonneg (integral_mul_corr_pow_nonneg hu ha hac _) (sq_nonneg _)
  have htot := hasSum_integral_of_summable_integral_norm hFi hsum
  rw [funext hsumF, integral_prod _ hdi] at htot
  have h := le_hasSum htot (n - 1) fun m _ ↦ hnn m
  rw [hterm, Nat.sub_add_cancel hn] at h
  have e : ((n - 1 : ℕ) : ℝ) + 1 = n := by
    rw [Nat.cast_sub hn]; simp
  rwa [e] at h

/-- For large `n` the term `c₁ / n` dominates `C₁ qⁿ + D / n²`. -/
private theorem exists_term_index {c₁ q D : ℝ} (C₁ : ℝ) (hc₁ : 0 < c₁) (hq0 : 0 ≤ q)
    (hq1 : q < 1) : ∃ n : ℕ, 1 ≤ n ∧ c₁ / (2 * n) ≤ c₁ / n - C₁ * q ^ n - D / n ^ 2 := by
  have h1 : Tendsto (fun n : ℕ ↦ C₁ * ((n : ℝ) * q ^ n) + D * (n : ℝ)⁻¹)
      atTop (𝓝 (C₁ * 0 + D * 0)) :=
    ((tendsto_self_mul_const_pow_of_lt_one hq0 hq1).const_mul _).add
      (tendsto_inv_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, mul_zero, add_zero] at h1
  obtain ⟨n, h2, h3⟩ := ((h1.eventually_le_const (half_pos hc₁)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨n, h3, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h3
  have h4 := div_le_div_of_nonneg_right h2 hn0.le
  have e : (C₁ * ((n : ℝ) * q ^ n) + D * (n : ℝ)⁻¹) / n =
      C₁ * q ^ n + D / n ^ 2 := by
    field_simp
  have e2 : c₁ / (2 * n) = c₁ / n - c₁ / 2 / n := by
    field_simp
    ring
  rw [e] at h4
  linarith

/-- The conditions on the intensity. -/
private theorem exists_intensity {γ γ' K₁ K₂ : ℝ} {m : ℝ} (Cμ : ℝ) (hγ : 0 < γ)
    (hm : 2 * γ' < γ * m) (hK₂0 : 0 < K₂) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ (∀ L, L₀ ≤ L → Cμ * L ^ (-γ) ≤ 1) ∧
      ∀ L, L₀ ≤ L → K₁ * L ^ (-(γ * m)) ≤ K₂ * L ^ (-(2 * γ')) := by
  have h1 : Tendsto (fun L : ℝ ↦ Cμ * L ^ (-γ)) atTop (𝓝 (Cμ * 0)) :=
    (tendsto_rpow_neg_atTop hγ).const_mul _
  have h2 : Tendsto (fun L : ℝ ↦ K₁ * L ^ (-(γ * m - 2 * γ'))) atTop (𝓝 (K₁ * 0)) :=
    (tendsto_rpow_neg_atTop (sub_pos.2 hm)).const_mul _
  rw [mul_zero] at h1 h2
  obtain ⟨L₀, h⟩ := eventually_atTop.1 (((h1.eventually_le_const one_pos).and
    (h2.eventually_le_const hK₂0)).and (eventually_ge_atTop 1))
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL ↦ (h L ((le_max_left _ _).trans hL)).1.1,
    fun L hL ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le ((le_max_right _ _).trans hL)
  have h3 := (h L ((le_max_left _ _).trans hL)).1.2
  have e : L ^ (-(γ * m)) =
      L ^ (-(γ * m - 2 * γ')) * L ^ (-(2 * γ')) := by
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  rw [e, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hL0.le _)

/-- If `ρ` lies between `Cμ⁻¹ L^{-γ'}` and `Cμ L^{-γ}` on the disc containing the support of `a`,
then for `L` large the error `Ck M² ∫ ρ^{2k+2}` is at most `∫ a² ρ²`. -/
private theorem mul_setIntegral_pow_le {ρ a : ℂ → ℝ} {R₀ Ck M Cμ L γ γ' : ℝ} {k : ℕ}
    (hρc : Continuous ρ) (hρ0 : ∀ z, 0 < ρ z) (ha2i : Integrable fun z ↦ a z ^ 2)
    (haρ : Integrable fun z ↦ a z ^ 2 * ρ z ^ 2) (haR : ∀ z, R₀ < ‖z‖ → a z = 0)
    (hCk : 0 < Ck) (hCμ : 0 < Cμ) (hL0 : 0 < L)
    (hρB : ∀ z ∈ closedBall (0 : ℂ) (R₀ + 1),
      Cμ⁻¹ * L ^ (-γ') ≤ ρ z ∧ ρ z ≤ Cμ * L ^ (-γ))
    (hL : Ck * M ^ 2 * Cμ ^ (2 * k + 2) * volume.real (closedBall (0 : ℂ) (R₀ + 1)) *
        L ^ (-(γ * (2 * k + 2))) ≤ (Cμ⁻¹) ^ 2 * (∫ z, a z ^ 2) * L ^ (-(2 * γ'))) :
    Ck * M ^ 2 * (∫ z in closedBall (0 : ℂ) (R₀ + 1), ρ z ^ (2 * k + 2)) ≤
      ∫ z, a z ^ 2 * ρ z ^ 2 := by
  set B : Set ℂ := closedBall 0 (R₀ + 1) with hB
  have hBfin : volume B ≠ ∞ := measure_closedBall_lt_top.ne
  have hPi : IntegrableOn (fun z ↦ ρ z ^ (2 * k + 2)) B :=
    (hρc.pow _).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have h1 : ∫ z in B, ρ z ^ (2 * k + 2) ≤ ∫ _ in B, (Cμ * L ^ (-γ)) ^ (2 * k + 2) :=
    setIntegral_mono_on hPi (integrableOn_const hBfin) measurableSet_closedBall
      fun z hz ↦ pow_le_pow_left₀ (hρ0 z).le (hρB z hz).2 _
  rw [setIntegral_const, smul_eq_mul] at h1
  have h2 : Ck * M ^ 2 * ∫ z in B, ρ z ^ (2 * k + 2) ≤
      Ck * M ^ 2 * Cμ ^ (2 * k + 2) * volume.real B * L ^ (-(γ * (2 * k + 2))) := by
    refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg hCk.le (sq_nonneg _))).trans_eq ?_
    have e : (L ^ (-γ)) ^ (2 * k + 2) = L ^ (-(γ * (2 * k + 2))) := by
      rw [← Real.rpow_natCast (L ^ (-γ)), ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    rw [mul_pow, e]
    ring
  have h3 : (Cμ⁻¹) ^ 2 * (∫ z, a z ^ 2) * L ^ (-(2 * γ')) ≤ ∫ z, a z ^ 2 * ρ z ^ 2 := by
    have e : (L ^ (-γ')) ^ 2 = L ^ (-(2 * γ')) := by
      rw [← Real.rpow_natCast (L ^ (-γ')), ← Real.rpow_mul hL0.le]
      congr 1
      push_cast
      ring
    have e2 : (Cμ⁻¹) ^ 2 * (∫ z, a z ^ 2) * L ^ (-(2 * γ')) =
        ∫ z, a z ^ 2 * (Cμ⁻¹ * L ^ (-γ')) ^ 2 := by
      rw [integral_mul_const, mul_pow, e]
      ring
    rw [e2]
    refine integral_mono (ha2i.mul_const _) haρ fun z ↦ ?_
    by_cases hz : a z = 0
    · simp [hz]
    have hzR : ‖z‖ ≤ R₀ := not_lt.1 fun h' ↦ hz (haR _ h')
    have hzB : z ∈ B := by
      rw [hB, mem_closedBall_zero_iff]; linarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (mul_nonneg (inv_nonneg.2 hCμ.le) (Real.rpow_nonneg hL0.le _)) (hρB z hzB).1 2)
      (sq_nonneg _)
  exact h2.trans (hL.trans h3)

/-- Theorem 1.3, lower bound. -/
theorem le_variance_integral_zeroMeasure (Cd : ℝ≥0) (C c ε : ℝ) : ∃ c' : ℝ, 0 < c' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ u : ℕ → ℂ → ℂ,
      HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
      c' * ∫ z, Δ ψ z ^ 2 * massRadius (scaled L μ) z ^ 2 ≤
        ∫ z, ∫ w, Δ ψ z * Δ ψ w * dilog (‖corr u z w‖ ^ 2) := by
  obtain ⟨γ, γ', hγ, hγ', hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨c₁, C₁, q, hc₁, hC₁, hq0, hq1, Hterm⟩ := le_integral_mul_corr_pow Cd C c ε
  obtain ⟨k, hk⟩ := exists_nat_gt (γ' / γ + 1)
  have hk1 : 1 ≤ k := by
    have : (0 : ℝ) ≤ γ' / γ := by positivity
    exact_mod_cast le_of_lt (lt_of_le_of_lt (le_add_of_nonneg_left this) hk)
  have hkγ : 2 * γ' < γ * (2 * k + 2) := by
    have h1 : γ' < γ * k := by
      have := (div_lt_iff₀ hγ).1 (lt_of_le_of_lt (le_add_of_nonneg_right zero_le_one) hk)
      linarith
    nlinarith
  obtain ⟨Ck, hCk, Htay⟩ := abs_sub_sq_le_of_taylor k hk1
  obtain ⟨n, hn1, hn⟩ := exists_term_index (D := C₁ * (Real.pi * Ck + 1)) C₁ hc₁ hq0.le hq1
  refine ⟨c₁ / (2 * n) / n ^ 2, by positivity, fun φ μ hφ hμ ψ hψ hψc ↦ ?_⟩
  have hD := hφ.isDoublingMeasure hμ
  set a : ℂ → ℝ := Δ ψ
  have hasm : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_laplacian hψ
  have hac : Continuous a := hasm.continuous
  have hacs : HasCompactSupport a := hψc.laplacian
  by_cases ha0 : a = 0
  · refine ⟨1, one_pos, fun L _ u _ ↦ ?_⟩
    simp [ha0]
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 ha0
  have ha2i : Integrable fun z ↦ a z ^ 2 :=
    (hac.pow 2).integrable_of_hasCompactSupport (by rw [sq]; exact hacs.mul_right)
  have ha2 : 0 < ∫ z, a z ^ 2 :=
    (hac.pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (by rw [sq]; exact hacs.mul_right) (fun _ ↦ sq_nonneg _) (pow_ne_zero 2 hz₀)
  obtain ⟨R₀, hR₀⟩ := hacs.isBounded.subset_closedBall (0 : ℂ)
  have haR (z : ℂ) (hz : R₀ < ‖z‖) : a z = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ by
      have := hR₀ h
      rw [mem_closedBall_zero_iff] at this
      linarith
  obtain ⟨M, hM⟩ : ∃ M, ∀ z, ‖iteratedFDeriv ℝ k a z‖ ≤ M :=
    (hasm.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top)).bounded_above_of_compact_support
      (hacs.iteratedFDeriv k)
  set B : Set ℂ := closedBall 0 (R₀ + 1)
  obtain ⟨Cμ, hCμ, Hμ⟩ := hrad μ hD (R₀ + 1)
  -- the conditions on `L`
  set K₁ : ℝ := Ck * M ^ 2 * Cμ ^ (2 * k + 2) * volume.real B
  set K₂ : ℝ := (Cμ⁻¹) ^ 2 * ∫ z, a z ^ 2
  have hK₂0 : 0 < K₂ := mul_pos (pow_pos (inv_pos.2 hCμ) 2) ha2
  obtain ⟨L₀, hL₀1, hL₀a, hL₀b⟩ := exists_intensity (K₁ := K₁) Cμ hγ hkγ hK₂0
  refine ⟨L₀, one_pos.trans_le hL₀1, fun L hL u hu ↦ ?_⟩
  have hL1 : 1 ≤ L := hL₀1.trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hφL := hφ.scaled hL0
  have hμL := hμ.scaled L
  have hDL := hφL.isDoublingMeasure hμL
  set ρ : ℂ → ℝ := massRadius (scaled L μ)
  have hρ0 (z : ℂ) : 0 < ρ z := hDL.massRadius_pos z
  have hρc : Continuous ρ := continuous_massRadius _
  have hρB (z : ℂ) (hz : z ∈ B) : Cμ⁻¹ * L ^ (-γ') ≤ ρ z ∧ ρ z ≤ Cμ * L ^ (-γ) := Hμ L hL1 z hz
  have hρ1 (z : ℂ) (hz : z ∈ B) : ρ z ≤ 1 := (hρB z hz).2.trans (hL₀a L hL)
  have hg := hu.isGAFSystem hφL
  have hCpos : 0 < C := one_pos.trans_le hu.one_le
  have hKpos (z : ℂ) : 0 < (covKernel u z z).re :=
    (mul_pos (inv_pos.2 hCpos) (Real.exp_pos _)).trans_le (hu.le_diag z)
  -- the bound for the gradient
  have haρ : Integrable fun z ↦ a z ^ 2 * ρ z ^ 2 :=
    ((hac.pow 2).mul (hρc.pow 2)).integrable_of_hasCompactSupport
      (by rw [sq a]; exact hacs.mul_right.mul_right)
  obtain ⟨A, hAm, hA0, hlip, hAi, hAint⟩ := exists_gradient_bound (scaled L μ) hρc hρ0 hac ha2i
    haρ haR hρ1 hCk fun z w r hr hzw ↦ Htay a hasm M hM z w r hr hzw
  set X := ∫ z, a z ^ 2 * ρ z ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun z ↦ by positivity
  have hPint : Ck * M ^ 2 * ∫ z in B, ρ z ^ (2 * k + 2) ≤ X :=
    mul_setIntegral_pow_le hρc hρ0 ha2i haρ haR hCk hCμ hL0 hρB (hL₀b L hL)
  have hY : ∫ z, A z ^ 2 * ρ z ^ 4 ≤ (Real.pi * Ck + 1) * X :=
    hAint.trans ((add_le_add le_rfl hPint).trans_eq (by ring))
  -- the term `n` of the series
  have hterm : c₁ / (2 * n) * X ≤ ∫ z, ∫ w, a z * a w * ‖corr u z w‖ ^ (2 * n) := by
    refine le_trans ?_ (Hterm _ _ hφL hμL u hu n hn1 a A hac hacs hAm hA0 hlip hAi)
    have h1 : C₁ / n ^ 2 * (∫ z, A z ^ 2 * ρ z ^ 4) ≤
        C₁ * (Real.pi * Ck + 1) / n ^ 2 * X := by
      refine (mul_le_mul_of_nonneg_left hY (div_nonneg hC₁.le (sq_nonneg _))).trans_eq ?_
      ring
    have h2 := mul_le_mul_of_nonneg_right hn hX0
    rw [sub_mul] at h2
    change c₁ / (2 * n) * X ≤ (c₁ / n - C₁ * q ^ n) * X - C₁ / n ^ 2 * ∫ z, A z ^ 2 * ρ z ^ 4
    linarith
  have hser := integral_mul_corr_pow_le_dilog hg hKpos hac hacs n hn1
  calc c₁ / (2 * n) / n ^ 2 * X = c₁ / (2 * n) * X / n ^ 2 := by ring
    _ ≤ (∫ z, ∫ w, a z * a w * ‖corr u z w‖ ^ (2 * n)) / n ^ 2 := by gcongr
    _ ≤ _ := hser

end RandomZeros
