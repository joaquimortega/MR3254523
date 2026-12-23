/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.PowerWeights.Norms
public import RandomZeros.Kernel.Basic

/-!
# Orthonormal bases of monomials for the weights `|z|^α / 2`

Appendix A of the paper: the normalised monomials `(L^{1/α} z)ⁿ / cₙ` form an orthonormal basis of
`F²_{Lφ}`, `φ = |z|^α / 2`, with `cₙ` independent of `L`.

## Implementation notes

SIMPLIFICATION: orthonormality and completeness are proved for `L = 1` and transported by the
dilation `z ↦ L^{1/α} z`, which preserves measure from `σ_L` to `σ`. Orthogonality is the invariance
of `σ` and `φ` under rotations. Completeness compares the Taylor series of `f ∈ F²` with `⟨f, zᵐ⟩`
on larger and larger discs.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock
open scoped ENNReal NNReal ComplexConjugate

public section

namespace RandomZeros

variable {α : ℝ} {μ : Measure ℂ}

/-- Orthogonality of the monomials on a set invariant under rotations. -/
theorem setIntegral_monomial_eq_zero (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {S : Set ℂ} (hS : MeasurableSet S)
    (hrot : ∀ u z : ℂ, ‖u‖ = 1 → (u * z ∈ S ↔ z ∈ S)) {m n : ℕ} (hmn : m ≠ n) :
    ∫ z in S, z ^ m * conj (z ^ n) * (Real.exp (-‖z‖ ^ α) : ℂ) ∂sigmaMeasure μ = 0 := by
  set F : ℂ → ℂ := fun z ↦ z ^ m * conj (z ^ n) * (Real.exp (-‖z‖ ^ α) : ℂ) with hF
  set k : ℝ := (m : ℝ) - n with hk
  have : k ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hmn)
  set u : ℂ := Complex.exp ((Real.pi / k : ℝ) * Complex.I) with hu
  have hu1 : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hum : u ^ m * conj (u ^ n) = -1 := by
    rw [map_pow, hu, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add,
      ← Complex.exp_pi_mul_I]
    congr 1
    have : ((m : ℂ) - n) ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hmn)
    rw [hk]
    push_cast
    field_simp
    ring
  have hFu : ∀ z, S.indicator F (u * z) = -S.indicator F z := by
    intro z
    by_cases h : z ∈ S
    · rw [indicator_of_mem h, indicator_of_mem ((hrot u z hu1).2 h)]
      simp only [hF, mul_pow, map_mul, norm_mul, hu1, one_mul]
      linear_combination (z ^ m * conj (z ^ n) * (Real.exp (-‖z‖ ^ α) : ℂ)) * hum
    · rw [indicator_of_notMem h, indicator_of_notMem (mt (hrot u z hu1).1 h), neg_zero]
  have h := integral_comp_dilation hα hφ one_pos (c := u) (by rw [hu1, Real.one_rpow])
    (S.indicator F)
  simp_rw [hFu, scaled_one] at h
  rw [integral_neg, integral_indicator hS] at h
  linear_combination -(1 / 2 : ℂ) * h

/-- On a disc centred at the origin, the integral of `f \bar z^m e^{-|z|^α}` sees only the Taylor
coefficient of degree `m` of the entire function `f`. -/
private theorem setIntegral_ball_mul_conj_pow (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    (hvint : Integrable (fun z : ℂ ↦ Real.exp (-‖z‖ ^ α)) (sigmaMeasure μ))
    {f : ℂ → ℂ} {a : ℕ → ℂ} (htay : ∀ z, HasSum (fun n ↦ a n * z ^ n) (f z)) (m R : ℕ) :
    ∫ z in ball (0 : ℂ) R, f z * conj (z ^ m) * (Real.exp (-‖z‖ ^ α) : ℂ) ∂sigmaMeasure μ =
      a m * ((∫ z in ball (0 : ℂ) R, ‖z‖ ^ (2 * m) * Real.exp (-‖z‖ ^ α) ∂sigmaMeasure μ : ℝ)
        : ℂ) := by
  set v : ℂ → ℝ := fun z ↦ Real.exp (-‖z‖ ^ α) with hv
  have hv0 : ∀ z, 0 ≤ v z := fun z ↦ (Real.exp_pos _).le
  have hvc : Continuous v := Real.continuous_exp.comp
    (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le).neg
  set F : ℕ → ℂ → ℂ := fun n z ↦ a n * (z ^ n * conj (z ^ m) * (v z : ℂ)) with hF
  have hbound : ∀ n, ∀ z ∈ ball (0 : ℂ) R,
      ‖F n z‖ ≤ ‖a n * (R : ℂ) ^ n‖ * (R : ℝ) ^ m * v z := by
    intro n z hz
    have hz' : ‖z‖ ≤ R := (mem_ball_zero_iff.1 hz).le
    simp only [hF, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (hv0 z), Complex.norm_natCast]
    rw [← mul_assoc, ← mul_assoc]
    gcongr
  have hFint : ∀ n, IntegrableOn (F n) (ball 0 R) (sigmaMeasure μ) := by
    intro n
    refine (hvint.const_mul (‖a n * (R : ℂ) ^ n‖ * (R : ℝ) ^ m)).integrableOn.mono'
      ?_ ?_
    · have : Continuous (F n) := by
        have := hvc
        fun_prop
      exact this.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using hbound n z hz
  have hsum : Summable fun n ↦ ∫ z in ball (0 : ℂ) R, ‖F n z‖ ∂sigmaMeasure μ := by
    have h1 : Summable fun n ↦ ‖a n * (R : ℂ) ^ n‖ := (htay R).summable.norm
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (h1.mul_right ((R : ℝ) ^ m * ∫ z, v z ∂sigmaMeasure μ))
    calc ∫ z in ball (0 : ℂ) R, ‖F n z‖ ∂sigmaMeasure μ
        ≤ ∫ z in ball (0 : ℂ) R, ‖a n * (R : ℂ) ^ n‖ * (R : ℝ) ^ m * v z ∂sigmaMeasure μ :=
          setIntegral_mono_on (hFint n).norm (hvint.const_mul _).integrableOn
            measurableSet_ball (hbound n)
      _ ≤ ‖a n * (R : ℂ) ^ n‖ * (R : ℝ) ^ m * ∫ z, v z ∂sigmaMeasure μ := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hvint (Eventually.of_forall hv0)) (by positivity)
      _ = _ := mul_assoc _ _ _
  have h := hasSum_integral_of_summable_integral_norm hFint hsum
  have e : ∀ z, ∑' n, F n z = f z * conj (z ^ m) * (v z : ℂ) := by
    intro z
    rw [← (((htay z).mul_right (conj (z ^ m))).mul_right (v z : ℂ)).tsum_eq]
    exact tsum_congr fun n ↦ by simp only [hF]; ring
  simp_rw [e] at h
  rw [← h.tsum_eq, tsum_eq_single m]
  · simp only [hF]
    rw [integral_const_mul, ← integral_complex_ofReal]
    congr 2
    funext z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm m 2]
    simp only [hv]
    push_cast
    ring
  · intro n hn
    simp only [hF]
    rw [integral_const_mul, setIntegral_monomial_eq_zero hα hφ measurableSet_ball
      (fun u z hu ↦ by simp only [mem_ball_zero_iff, norm_mul, hu, one_mul]) hn, mul_zero]

/-- Completeness of the monomials in `F²`. -/
private theorem eq_zero_of_fockInner_monomial (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    (hmon : ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n))
    (hpos : ∀ n : ℕ, 0 < fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n))
    {f : ℂ → ℂ} (hf : MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ f)
    (h0 : ∀ n : ℕ, fockInner (fun z ↦ ‖z‖ ^ α / 2) μ f (fun z ↦ z ^ n) = 0) : f = 0 := by
  set a : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 with ha
  have htay : ∀ z, HasSum (fun n ↦ a n * z ^ n) (f z) := by
    intro z
    have h := Complex.hasSum_taylorSeries_of_entire hf.1 0 z
    simpa only [sub_zero, smul_eq_mul, ha, mul_assoc, mul_comm (z ^ _)] using h
  suffices ∀ m, a m = 0 by
    funext z
    have h := htay z
    simp only [this, zero_mul] at h
    exact h.unique hasSum_zero
  intro m
  set v : ℂ → ℝ := fun z ↦ Real.exp (-‖z‖ ^ α) with hv
  have hvint : Integrable v (sigmaMeasure μ) := by
    have h := (integrable_fockInner (hmon 0) (hmon 0)).norm
    refine h.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [pow_zero, map_one, one_mul, ofReal_exp_rpow_weight, Complex.norm_real, hv,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hint1 : Integrable (fun z ↦ f z * conj (z ^ m) * (v z : ℂ)) (sigmaMeasure μ) := by
    simpa only [ofReal_exp_rpow_weight, hv] using integrable_fockInner hf (hmon m)
  have hint2 : Integrable (fun z ↦ ‖z‖ ^ (2 * m) * v z) (sigmaMeasure μ) := by
    refine (integrable_fockInner (hmon m) (hmon m)).norm.congr (Eventually.of_forall fun z ↦ ?_)
    simp only [ofReal_exp_rpow_weight, hv, norm_mul, norm_pow, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    ring
  have hN : ∫ z, ‖z‖ ^ (2 * m) * v z ∂sigmaMeasure μ =
      fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ m) := by
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [hv, norm_pow]
    ring_nf
  have hcov : AECover (sigmaMeasure μ) atTop fun R : ℕ ↦ ball (0 : ℂ) R :=
    aecover_ball tendsto_natCast_atTop_atTop
  have h1 := hcov.integral_tendsto_of_countably_generated hint1
  have h2 := ((Complex.continuous_ofReal.tendsto _).comp
    (hcov.integral_tendsto_of_countably_generated hint2)).const_mul (a m)
  have h3 : ∫ z, f z * conj (z ^ m) * (v z : ℂ) ∂sigmaMeasure μ = 0 := by
    have := h0 m
    simpa only [fockInner, ofReal_exp_rpow_weight, hv] using this
  rw [h3] at h1
  simp_rw [hv, setIntegral_ball_mul_conj_pow hα hφ hvint htay m] at h1
  have h4 := tendsto_nhds_unique h2 h1
  rw [hN] at h4
  exact (mul_eq_zero.1 h4).resolve_right (Complex.ofReal_ne_zero.2 (hpos m).ne')

/-- The monomials `(L^{1/α} z)ⁿ / ‖zⁿ‖`, with the norm of `zⁿ` taken for `L = 1`, form an
orthonormal basis of `F²_{Lφ}`. -/
theorem isFockBasis_rpow_sqrt_fockNormSq (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) :
    IsFockBasis (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ)
      fun n z ↦ (((L ^ α⁻¹ : ℝ) : ℂ) * z) ^ n /
        ((√(fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)) : ℝ) : ℂ) := by
  obtain ⟨C, hC1, hC⟩ := fockNormSq_pow_bounds hα hφ
  have hC0 : 0 < C := one_pos.trans_le hC1
  set N : ℕ → ℝ := fun n ↦ fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)
  have hmon : ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) := fun n ↦ (hC n).1
  have hN : ∀ n, 0 < N n := fun n ↦
    lt_of_lt_of_le (mul_pos (inv_pos.2 hC0) (Real.Gamma_pos_of_pos (by positivity))) (hC n).2.1
  set l : ℝ := L ^ α⁻¹
  have hl0 : 0 < l := Real.rpow_pos_of_pos hL _
  have hlc : ‖(l : ℂ)‖ = L ^ α⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hl0.le]
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
  have hwt := mul_rpow_weight_eq hα hL hlc
  have hmp := measurePreserving_mul hα hφ hL hlc
  have hemb : MeasurableEmbedding fun z : ℂ ↦ (l : ℂ) * z :=
    (Homeomorph.mulLeft₀ (l : ℂ) hlC).measurableEmbedding
  have hmem : ∀ g : ℂ → ℂ, Differentiable ℂ g →
      (MemFockSpace (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ) (fun z ↦ g ((l : ℂ) * z)) ↔
        MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ g) := by
    intro g hg
    have h := hemb.memLp_map_measure_iff (p := 2) (μ := sigmaMeasure (scaled L μ))
      (g := fun z ↦ g z * (Real.exp (-(‖z‖ ^ α / 2)) : ℂ))
    rw [hmp.map_eq] at h
    simp only [MemFockSpace, hwt]
    exact ⟨fun hh ↦ ⟨hg, h.2 hh.2⟩,
      fun hh ↦ ⟨hg.comp (differentiable_id.const_mul _), h.1 hh.2⟩⟩
  have hinner : ∀ f g : ℂ → ℂ, fockInner (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ)
      (fun z ↦ f ((l : ℂ) * z)) (fun z ↦ g ((l : ℂ) * z)) =
      fockInner (fun z ↦ ‖z‖ ^ α / 2) μ f g := by
    intro f g
    simp only [fockInner, hwt]
    exact integral_comp_dilation hα hφ hL hlc
      (fun z ↦ f z * conj (g z) * (Real.exp (-2 * (‖z‖ ^ α / 2)) : ℂ))
  have hdiv : ∀ (f g : ℂ → ℂ) (a b : ℝ), fockInner (fun z ↦ ‖z‖ ^ α / 2) μ
      (fun z ↦ f z / (a : ℂ)) (fun z ↦ g z / (b : ℂ)) =
      ((a : ℂ) * b)⁻¹ * fockInner (fun z ↦ ‖z‖ ^ α / 2) μ f g := by
    intro f g a b
    rw [fockInner, fockInner, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    simp only [map_div₀, Complex.conj_ofReal, mul_inv]
    ring
  have hd : ∀ n : ℕ, Differentiable ℂ fun z : ℂ ↦ z ^ n / (√(N n) : ℂ) := fun n ↦
    (differentiable_pow n).div_const _
  refine ⟨fun n ↦ (hmem _ (hd n)).2 ?_, fun m n ↦ ?_, fun F hF h0 ↦ ?_⟩
  · have := (hmon n).const_mul (√(N n) : ℂ)⁻¹
    simpa only [div_eq_inv_mul] using this
  · rw [hinner (fun z ↦ z ^ m / (√(N m) : ℂ)) (fun z ↦ z ^ n / (√(N n) : ℂ)), hdiv]
    split_ifs with h
    · subst h
      rw [fockInner_self, ← Complex.ofReal_mul, Real.mul_self_sqrt (hN m).le,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hN m).ne')]
    · have := setIntegral_monomial_eq_zero hα hφ MeasurableSet.univ (fun _ _ _ ↦ Iff.rfl) h
      rw [setIntegral_univ] at this
      simp only [fockInner, ofReal_exp_rpow_weight]
      rw [this, mul_zero]
  · set f : ℂ → ℂ := fun z ↦ F ((l : ℂ)⁻¹ * z) with hf
    have hFf : F = fun z ↦ f ((l : ℂ) * z) := by
      funext z
      rw [hf]
      simp only [inv_mul_cancel_left₀ hlC]
    have hfd : Differentiable ℂ f := hF.1.comp (differentiable_id.const_mul _)
    have hfm : MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ f := (hmem f hfd).1 (hFf ▸ hF)
    have hf0 : f = 0 := by
      refine eq_zero_of_fockInner_monomial hα hφ hmon hN hfm fun n ↦ ?_
      have h1 := h0 n
      rw [hFf, hinner f (fun z ↦ z ^ n / (√(N n) : ℂ))] at h1
      have h2 := hdiv f (fun z ↦ z ^ n) 1 (√(N n))
      simp only [Complex.ofReal_one, div_one, one_mul] at h2
      rw [h2] at h1
      exact (mul_eq_zero.1 h1).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (hN n)).ne'))
    rw [hFf, hf0]
    rfl

/-- The monomials `(L^{1/α} z)ⁿ / cₙ` form an orthonormal basis of `F²_{Lφ}`. -/
theorem isFockBasis_rpow' (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ (c : ℕ → ℝ) (C : ℝ), 0 < C ∧
      (∀ n : ℕ, C⁻¹ * √(Real.Gamma (2 * n / α + 1)) ≤ c n ∧
        c n ≤ C * √(Real.Gamma (2 * n / α + 1))) ∧
      ∀ L : ℝ, 0 < L → IsFockBasis (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ)
        fun n z ↦ (((L ^ α⁻¹ : ℝ) : ℂ) * z) ^ n / (c n : ℂ) := by
  obtain ⟨C, hC1, hC⟩ := fockNormSq_pow_bounds hα hφ
  have hC0 : 0 < C := one_pos.trans_le hC1
  refine ⟨fun n ↦ √(fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)), √C,
    Real.sqrt_pos.2 hC0, fun n ↦ ⟨?_, ?_⟩, fun L hL ↦ isFockBasis_rpow_sqrt_fockNormSq hα hφ hL⟩
  · rw [← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 hC0.le)]
    exact Real.sqrt_le_sqrt (hC n).2.1
  · rw [← Real.sqrt_mul hC0.le]
    exact Real.sqrt_le_sqrt (hC n).2.2.1

end RandomZeros
