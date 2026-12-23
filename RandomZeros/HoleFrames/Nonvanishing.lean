/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames
public import RandomZeros.VarianceLower

/-!
# Hole probability: a function without zeros

Lemma 7.1 of the paper.  The function is a power of a normalized reproducing kernel of the weight
`δ φ`, with `δ` small and `N = L / δ` an integer.  The factor `B ^ (2 N)` in its norm, which the
paper omits, is absorbed by the constant `C₀`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- A disc of mass less than `1` has radius at most `ρ`. -/
private theorem le_massRadius_of {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) {x : ℂ}
    {s : ℝ} (hs : μ (ball x s) < 1) : s ≤ massRadius μ x :=
  le_of_not_gt fun hlt ↦ (one_le_measure_ball_of_massRadius_lt
    ⟨_, (h.measure_ball_massRadius x).ge⟩ hlt).not_gt hs

/-- `ρ_{N δ μ} ≥ (N A + 1)^{-1/γ} ρ_{δ μ}` everywhere, as a bound for the measures `σ`. -/
private theorem sigmaMeasure_scaled_le (Cd : ℝ≥0) : ∃ A : ℝ, 0 < A ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (δ : ℝ) (N : ℕ), 0 < δ → 0 < N →
      sigmaMeasure (scaled (N * δ) μ) ≤
        ENNReal.ofReal (Real.exp (N * A)) • sigmaMeasure (scaled δ μ) := by
  obtain ⟨γ, A, hγ, hγ1, hA, hbd⟩ := measure_rhoBall_bounds Cd
  refine ⟨2 * A / γ, by positivity, fun φ μ hφ hd δ N hδ hN ↦ ?_⟩
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hμδ := (hφ.scaled hδ).isDoublingMeasure (hd.scaled δ)
  have hμL := (hφ.scaled (mul_pos hNR hδ)).isDoublingMeasure (hd.scaled (N * δ))
  set t : ℝ := (N * A + 1) ^ (-(1 / γ)) with ht
  have hNA : (1 : ℝ) ≤ N * A + 1 := by
    have : (0 : ℝ) ≤ N * A := by positivity
    linarith
  have ht0 : 0 < t := Real.rpow_pos_of_pos (by linarith) _
  have ht1 : t ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNA (by
    have := (one_div_pos.2 hγ).le
    linarith)
  have htγ : t ^ γ = (N * A + 1)⁻¹ := by
    rw [ht, ← Real.rpow_mul (by linarith),
      show -(1 / γ) * γ = -1 by field_simp, Real.rpow_neg_one]
  have hrad : ∀ z, t * massRadius (scaled δ μ) z ≤ massRadius (scaled (N * δ) μ) z := by
    intro z
    refine le_massRadius_of hμL ?_
    have h1 : scaled (N * δ) μ (ball z (t * massRadius (scaled δ μ) z)) =
        ENNReal.ofReal N * scaled δ μ (rhoBall (scaled δ μ) z t) := by
      simp only [scaled, smul_apply, smul_eq_mul, rhoBall]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    have hγγ : γ ≤ 1 / γ := by rw [le_div_iff₀ hγ]; nlinarith
    have h2 := (hbd _ hμδ z t ht0).2
    rw [max_eq_left (Real.rpow_le_rpow_of_exponent_ge ht0 ht1 hγγ), htγ] at h2
    rw [h1]
    refine (mul_le_mul_right h2 _).trans_lt ?_
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_lt_one, ← mul_assoc,
      ← div_eq_mul_inv, div_lt_one (by linarith)]
    linarith
  have e2 : (t ^ 2)⁻¹ ≤ Real.exp (N * (2 * A / γ)) := by
    have h3 : (t ^ 2)⁻¹ = Real.exp (Real.log (N * A + 1) * (2 / γ)) := by
      rw [← Real.rpow_def_of_pos (by linarith), ht, ← Real.rpow_natCast,
        ← Real.rpow_mul (by linarith), ← Real.rpow_neg (by linarith)]
      congr 1
      push_cast
      ring
    rw [h3, Real.exp_le_exp]
    have h4 : Real.log (N * A + 1) ≤ N * A :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq (by ring)
  rw [sigmaMeasure, sigmaMeasure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_mono (ae_of_all _ fun z ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ((?_ : _ ≤ (t ^ 2)⁻¹ * _).trans
    (mul_le_mul_of_nonneg_right e2 (by positivity)))
  rw [← mul_inv, ← mul_pow]
  have := hμδ.massRadius_pos z
  gcongr
  exact hrad z

/-- For `δ` small the disc `closedBall 0 R` is contained in `D^{r₀}(0)` for the measure `δ μ`. -/
private theorem closedBall_subset_rhoBall {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {δ r₀ : ℝ} (hμδ : IsDoublingMeasure (scaled δ μ) Cd) (R : ℝ) (hr₀ : 0 < r₀) (hδ : 0 < δ)
    (hδle : δ ≤ (2 * (μ.real (ball 0 (|R| / r₀ + 1)) + 1))⁻¹) :
    ∀ z ∈ closedBall (0 : ℂ) R, z ∈ rhoBall (scaled δ μ) 0 r₀ := by
  intro z hz
  set s : ℝ := |R| / r₀ + 1 with hs
  have hm0 : 0 ≤ μ.real (ball 0 s) := measureReal_nonneg
  have hρs : s ≤ massRadius (scaled δ μ) 0 := by
    refine le_massRadius_of hμδ ?_
    rw [scaled, smul_apply, smul_eq_mul,
      ← ofReal_measureReal (hμ.measure_ball_lt_top 0 s).ne,
      ← ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_lt_one]
    have : (2 * (μ.real (ball 0 s) + 1))⁻¹ * (2 * (μ.real (ball 0 s) + 1)) = 1 :=
      inv_mul_cancel₀ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hδle hm0]
  rw [rhoBall, mem_ball, dist_zero_right]
  have h1 : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 hz).trans (le_abs_self R)
  have h2 : r₀ * s = |R| + r₀ := by rw [hs]; field_simp
  have h3 := mul_le_mul_of_nonneg_left hρs hr₀.le
  linarith

/-- On the disc `D^{r₀}(x)` where the kernel `K(x, ·)` of an orthonormal expansion is bounded
below, the normalized kernel at `x` is at least a constant times `e^{φ}`. -/
private theorem le_norm_normalizedKernel_of_le {φ : ℂ → ℝ} {μ : Measure ℂ} {K : ℂ → ℂ → ℂ}
    {e : ℕ → ℂ → ℂ} (hK : IsFockKernel φ μ K) (hcov : covKernel e = K) {C₄ C₅ : ℝ}
    (hC₄ : 0 < C₄) (hC₅ : 0 < C₅) {x z : ℂ}
    (h1 : C₄⁻¹ * Real.exp (φ x + φ z) ≤ ‖covKernel e x z‖)
    (h2 : C₅⁻¹ * Real.exp (2 * φ x) ≤ (covKernel e x x).re)
    (h3 : (covKernel e x x).re ≤ C₅ * Real.exp (2 * φ x)) :
    (C₄ * √C₅)⁻¹ * Real.exp (φ z) ≤ ‖normalizedKernel K x z‖ := by
  rw [hcov] at h1 h2 h3
  rw [← hK.conj_symm z x, RCLike.norm_conj] at h1
  have h00 : ‖K x x‖ = (K x x).re := by
    rw [hK.self_eq x, ofReal_re, Complex.norm_real, Real.norm_of_nonneg (fockNormSq_nonneg ..)]
  have h4 : 0 < (K x x).re := lt_of_lt_of_le (by positivity) h2
  have h5 : √‖K x x‖ ≤ √C₅ * Real.exp (φ x) := by
    rw [h00, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hC₅.le,
      ← Real.exp_natCast_mul]
    exact_mod_cast h3
  have h6 : 0 < √‖K x x‖ := Real.sqrt_pos.2 (h00 ▸ h4)
  rw [normalizedKernel, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), le_div_iff₀ h6]
  refine le_trans ?_ h1
  calc (C₄ * √C₅)⁻¹ * Real.exp (φ z) * √‖K x x‖
      ≤ (C₄ * √C₅)⁻¹ * Real.exp (φ z) * (√C₅ * Real.exp (φ x)) := by gcongr
    _ = C₄⁻¹ * Real.exp (φ x + φ z) := by
        rw [Real.exp_add]
        have : √C₅ ≠ 0 := by positivity
        field_simp

/-- The `N`-th power of a function bounded by `B e^{ψ} e^{-d^ε}`, with `d` the distance from the
origin for `ν`, has a square integral for `σ` with weight `e^{-2Nψ}` bounded by `B^{2N} c C`, if
`σ` is at most `c` times the measure of `ν`. -/
private theorem lintegral_norm_pow_le {ψ Φ : ℂ → ℝ} {ν σ : Measure ℂ} {k : ℂ → ℂ} {B ε C : ℝ}
    (N : ℕ) (hN : 0 < N) (hB : 0 ≤ B) (hΦ : ∀ z, Φ z = N * ψ z) {c : ℝ≥0∞}
    (hσ : σ ≤ c • sigmaMeasure ν)
    (hk : ∀ z, ‖k z‖ ≤ B * Real.exp (ψ z) * Real.exp (-phiDist ν z 0 ^ ε))
    (hint : ∫⁻ z, ENNReal.ofReal (dist z 0 ^ (0 : ℝ) * Real.exp (-(1 * phiDist ν z 0 ^ ε)))
      ∂sigmaMeasure ν ≤ ENNReal.ofReal C) :
    ∫⁻ z, ENNReal.ofReal (‖k z ^ N‖ ^ 2 * Real.exp (-2 * Φ z)) ∂σ ≤
      ENNReal.ofReal (B ^ (2 * N)) * (c * ENNReal.ofReal C) := by
  have hpt : ∀ z, ‖k z ^ N‖ ^ 2 * Real.exp (-2 * Φ z) ≤
      B ^ (2 * N) * (dist z 0 ^ (0 : ℝ) * Real.exp (-(1 * phiDist ν z 0 ^ ε))) := by
    intro z
    have h1 := hk z
    have hd0 : 0 ≤ phiDist ν z 0 ^ ε := Real.rpow_nonneg (phiDist_nonneg ..) _
    set d := phiDist ν z 0 ^ ε
    rw [norm_pow, ← pow_mul, mul_comm N, Real.rpow_zero, one_mul, one_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 (2 * N))
      (Real.exp_nonneg _)).trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_assoc, mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    gcongr
    have h2 : ((2 * N : ℕ) : ℝ) * ψ z = 2 * Φ z := by
      rw [hΦ]; push_cast; ring
    have h3 : d ≤ ((2 * N : ℕ) : ℝ) * d := by
      refine le_mul_of_one_le_left hd0 ?_
      exact_mod_cast (by omega : 1 ≤ 2 * N)
    rw [h2]
    linarith
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (B ^ (2 * N)) * ENNReal.ofReal (dist z 0 ^ (0 : ℝ) *
          Real.exp (-(1 * phiDist ν z 0 ^ ε))) ∂σ := by
        refine lintegral_mono fun z ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (B ^ (2 * N)) * ∫⁻ z, ENNReal.ofReal (dist z 0 ^ (0 : ℝ) *
          Real.exp (-(1 * phiDist ν z 0 ^ ε))) ∂σ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by
        refine mul_le_mul_right ((lintegral_mono' hσ le_rfl).trans ?_) _
        rw [lintegral_smul_measure, smul_eq_mul]
        exact mul_le_mul_right hint _

/-- An entire function whose squared norm, as a lower integral, is at most `1` belongs to the Fock
space and has norm at most `1`. -/
private theorem memFockSpace_of_lintegral_le_one {φ : ℂ → ℝ} {μ : Measure ℂ} {h : ℂ → ℂ}
    (hφ : Continuous φ) (hh : Differentiable ℂ h)
    (hint : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-2 * φ z)) ∂sigmaMeasure μ ≤ 1) :
    MemFockSpace φ μ h ∧ fockNormSq φ μ h ≤ 1 := by
  have hc := hh.continuous
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-2 * φ z))
      (sigmaMeasure μ) := Continuous.aestronglyMeasurable (by fun_prop)
  have hnn : 0 ≤ᵐ[sigmaMeasure μ] fun z ↦ ‖h z‖ ^ 2 * Real.exp (-2 * φ z) :=
    ae_of_all _ fun z ↦ by positivity
  refine ⟨⟨hh, ?_⟩, ?_⟩
  · have hm : AEStronglyMeasurable (fun z ↦ h z * (Real.exp (-φ z) : ℂ)) (sigmaMeasure μ) :=
      Continuous.aestronglyMeasurable (by fun_prop)
    rw [memLp_two_iff_integrable_sq_norm hm]
    have heq : (fun z ↦ ‖h z * (Real.exp (-φ z) : ℂ)‖ ^ 2) =
        fun z ↦ ‖h z‖ ^ 2 * Real.exp (-2 * φ z) := by
      funext z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
        ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [heq]
    exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (hint.trans_lt ENNReal.one_lt_top)⟩
  · rw [fockNormSq, integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hint).trans_eq ENNReal.toReal_one

/-- For `L ≥ δ₀` there is an integer `N`, at most `2 L / δ₀`, with `L / N ≤ δ₀`. -/
private theorem exists_nat_div_le {δ₀ L : ℝ} (hδ₀ : 0 < δ₀) (hL : δ₀ ≤ L) :
    ∃ N : ℕ, 0 < N ∧ (N : ℝ) ≤ L * (2 / δ₀) ∧ L / N ≤ δ₀ := by
  have hL0 : 0 < L := hδ₀.trans_le hL
  have hN0 : 0 < ⌈L / δ₀⌉₊ := Nat.ceil_pos.2 (div_pos hL0 hδ₀)
  refine ⟨_, hN0, ?_, ?_⟩
  · have h1 : (⌈L / δ₀⌉₊ : ℝ) < L / δ₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ L / δ₀ := (one_le_div hδ₀).2 hL
    calc (⌈L / δ₀⌉₊ : ℝ) ≤ 2 * (L / δ₀) := by linarith
      _ = L * (2 / δ₀) := by ring
  · have h1 : L / δ₀ ≤ ⌈L / δ₀⌉₊ := Nat.le_ceil _
    rw [div_le_iff₀ hδ₀] at h1
    rw [div_le_iff₀ (Nat.cast_pos.2 hN0), mul_comm]
    exact h1

/-- The numerical estimate for the norm of the `N`-th power of the normalized kernel. -/
private theorem pow_mul_exp_mul_le {B A C L N d : ℝ} {M : ℕ} (hB : 1 ≤ B) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hMN : (M : ℝ) = N) (hN : N ≤ L * d) :
    B ^ (2 * M) * (Real.exp (N * A) * C) ≤ Real.exp (((2 * Real.log B + A) * d + C) * L) := by
  have hlog : 0 ≤ Real.log B := Real.log_nonneg hB
  have e1 : B ^ (2 * M) = Real.exp (((2 * M : ℕ) : ℝ) * Real.log B) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
  have e3 : C ≤ Real.exp (C * L) :=
    (le_mul_of_one_le_right hC hL).trans (by linarith [Real.add_one_le_exp (C * L)])
  rw [e1]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (Real.exp_nonneg _))
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h5 := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ 2 * Real.log B + A by positivity)
  push_cast
  rw [hMN]
  linear_combination h5

/-- **Lemma 7.1.**  There are functions of norm at most `1` in the Fock space of `L φ` that are
larger than `e^{Lφ - C₀ L}` on a given disc. -/
theorem exists_nonvanishing {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (R : ℝ) :
    ∃ C₀ L₀ : ℝ, 0 < C₀ ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∃ h : ℂ → ℂ,
      MemFockSpace (fun z ↦ L * φ z) (scaled L μ) h ∧
      fockNormSq (fun z ↦ L * φ z) (scaled L μ) h ≤ 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) R, Real.exp (L * φ z - C₀ * L) ≤ ‖h z‖ := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C₄, r₀, hC₄, hr₀, hlow⟩ := le_norm_covKernel Cd 1
  obtain ⟨C₅, hC₅, hdiag⟩ := covKernel_self_bounds Cd 1
  obtain ⟨C₂, ε, hC₂, hε0, -, hup⟩ := norm_normalizedKernel_le Cd
  obtain ⟨A, hA, hσ₀⟩ := sigmaMeasure_scaled_le Cd
  obtain ⟨C₇, hC₇, h27⟩ := lemma2_7 Cd (ε := ε) (c := 1) (k := 0) hε0 one_pos le_rfl
  have hμ := hφ.isDoublingMeasure hd
  set δ₀ : ℝ := (2 * (μ.real (ball 0 (|R| / r₀ + 1)) + 1))⁻¹
  have hδ₀ : 0 < δ₀ := by positivity
  set B₂ := max C₂ 1
  have hB₂1 : 1 ≤ B₂ := le_max_right _ _
  set c₁ := (C₄ * √C₅)⁻¹ with hc₁
  have hD1 : 1 ≤ C₄ * √C₅ := one_le_mul_of_one_le_of_one_le hC₄ (Real.one_le_sqrt.2 hC₅)
  have hlogB := Real.log_nonneg hB₂1
  have hlogD := Real.log_nonneg hD1
  set C₃ : ℝ := (2 * Real.log B₂ + A) * (2 / δ₀) + C₇
  have : 0 ≤ C₃ := by positivity
  refine ⟨C₃ / 2 + Real.log (C₄ * √C₅) * (2 / δ₀) + 1, max 1 δ₀, by positivity, le_max_left _ _,
    fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLδ : δ₀ ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  obtain ⟨N, hN0, hNle, hδle⟩ := exists_nat_div_le hδ₀ hLδ
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  set δ : ℝ := L / N with hδdef
  have hδ : 0 < δ := div_pos hL0 hNR
  have hNδ : (N : ℝ) * δ = L := by rw [hδdef]; field_simp
  have hφδ := hφ.scaled hδ
  have hdδ := hd.scaled δ
  have hμδ := hφδ.isDoublingMeasure hdδ
  obtain ⟨K, hK, -⟩ := existsUnique_isFockKernel' hφδ
  obtain ⟨e, he⟩ := exists_isFockBasis' hφδ
  have hexp := he.isFockExpansion hφδ
  have hcov := he.covKernel_eq hφδ hK
  have hsub : ∀ z ∈ closedBall (0 : ℂ) R, z ∈ rhoBall (scaled δ μ) 0 r₀ :=
    closedBall_subset_rhoBall hμ hμδ R hr₀ hδ hδle
  set k : ℂ → ℂ := normalizedKernel K 0
  have hkd : Differentiable ℂ k := (hK.memFockSpace 0).1.div_const _
  have hklow : ∀ z ∈ closedBall (0 : ℂ) R, c₁ * Real.exp (δ * φ z) ≤ ‖k z‖ := by
    intro z hz
    obtain ⟨-, h2, h3⟩ := hdiag _ _ hφδ hdδ e hexp 0
    exact le_norm_normalizedKernel_of_le hK hcov (by linarith) (by linarith)
      (hlow _ _ hφδ hdδ e hexp 0 z (hsub z hz)) h2 h3
  -- the radii of `L μ` are not much smaller than those of `δ μ`
  have hσ := hσ₀ φ μ hφ hd δ N hδ hN0
  rw [hNδ] at hσ
  set c := ENNReal.ofReal (Real.exp (N * A))
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hint : ∫⁻ z, ENNReal.ofReal (‖k z ^ N‖ ^ 2 * Real.exp (-2 * (L * φ z)))
      ∂sigmaMeasure (scaled L μ) ≤ ENNReal.ofReal (Real.exp (C₃ * L)) := by
    have h1 := (h27 _ hμδ 0).2
    rw [Real.rpow_zero, mul_one] at h1
    have hk' : ∀ z, ‖k z‖ ≤
        B₂ * Real.exp (δ * φ z) * Real.exp (-phiDist (scaled δ μ) z 0 ^ ε) := fun z ↦ by
      refine (hup _ _ hφδ hdδ K hK 0 z).trans ?_
      gcongr
      exact le_max_left _ _
    refine (lintegral_norm_pow_le (ψ := fun z ↦ δ * φ z) (Φ := fun z ↦ L * φ z) N hN0
      (by positivity) (fun z ↦ by rw [← mul_assoc, hNδ]) hσ hk' h1).trans ?_
    rw [show c = ENNReal.ofReal (Real.exp (N * A)) from rfl,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact pow_mul_exp_mul_le hB₂1 hA.le hC₇.le hL1 rfl hNle
  set a : ℝ := Real.exp (-(C₃ * L / 2)) with ha
  have ha0 : 0 < a := Real.exp_pos _
  set h : ℂ → ℂ := fun z ↦ (a : ℂ) * k z ^ N with hh
  have hhd : Differentiable ℂ h := (hkd.pow N).const_mul _
  have hnorm : ∀ z, ‖h z‖ = a * ‖k z ^ N‖ := fun z ↦ by
    rw [hh, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
  have hint' : ∫⁻ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-2 * (L * φ z)))
      ∂sigmaMeasure (scaled L μ) ≤ 1 := by
    have h1 : ∀ z, ENNReal.ofReal (‖h z‖ ^ 2 * Real.exp (-2 * (L * φ z))) =
        ENNReal.ofReal (a ^ 2) *
          ENNReal.ofReal (‖k z ^ N‖ ^ 2 * Real.exp (-2 * (L * φ z))) := by
      intro z
      rw [← ENNReal.ofReal_mul (by positivity), hnorm, mul_pow, mul_assoc]
    simp_rw [h1]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hint _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ha, ← Real.exp_natCast_mul, ← Real.exp_add,
      show ((2 : ℕ) : ℝ) * -(C₃ * L / 2) + C₃ * L = 0 by push_cast; ring, Real.exp_zero,
      ENNReal.ofReal_one]
  obtain ⟨hmem, hle⟩ := memFockSpace_of_lintegral_le_one (hφc.const_mul L) hhd hint'
  refine ⟨h, hmem, hle, fun z hz ↦ ?_⟩
  have h1 := pow_le_pow_left₀ (by positivity) (hklow z hz) N
  rw [mul_pow, ← norm_pow, ← Real.exp_natCast_mul] at h1
  rw [hnorm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 ha0.le)
  have e1 : Real.exp (-(Real.log (C₄ * √C₅) * (N : ℝ))) = c₁ ^ N := by
    rw [mul_comm, ← mul_neg, Real.exp_natCast_mul, Real.exp_neg,
      Real.exp_log (by positivity), hc₁]
  have e2 : (N : ℝ) * (δ * φ z) = L * φ z := by rw [← mul_assoc, hNδ]
  rw [← e1, e2, ha, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h2 := mul_le_mul_of_nonneg_left hNle hlogD
  linear_combination h2 + hL0.le

end RandomZeros
