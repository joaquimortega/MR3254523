/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Zeros
public import RandomZeros.Frames
public import RandomZeros.VarianceLower

/-!
# Lower bounds for the hole probability

Section 7 of the paper: Lemma 7.1 and the lower bounds of Theorem 1.9.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-! ### Auxiliary facts on doubling measures -/

private theorem scaled_apply (L : ℝ) (μ : Measure ℂ) (s : Set ℂ) :
    scaled L μ s = ENNReal.ofReal L * μ s := by
  simp [scaled]

private theorem scaled_real {L : ℝ} (hL : 0 ≤ L) (μ : Measure ℂ) (s : Set ℂ) :
    (scaled L μ).real s = L * μ.real s := by
  rw [measureReal_def, measureReal_def, scaled_apply, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hL]

/-- A disc of mass less than `1` has radius at most `ρ`. -/
private theorem le_massRadius_of {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingMeasure μ Cd) {x : ℂ}
    {s : ℝ} (hs : μ (ball x s) < 1) : s ≤ massRadius μ x := by
  have hne : {r : ℝ | 0 < r ∧ 1 ≤ μ (ball x r)}.Nonempty := by
    by_contra h0
    have h1 : massRadius μ x = 0 := by
      rw [massRadius, not_nonempty_iff_eq_empty.1 h0, Real.sInf_empty]
    exact (h.massRadius_pos x).ne' h1
  refine le_csInf hne fun r hr ↦ le_of_not_gt fun hrs ↦ ?_
  exact absurd (hr.2.trans (measure_mono (ball_subset_ball hrs.le))) (not_le.2 hs)

private theorem measure_ball_two_pow_le {μ : Measure ℂ} {Cd : ℝ≥0} (h : IsDoublingWith μ Cd)
    (z : ℂ) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    μ (ball z (2 ^ k * r)) ≤ (Cd : ℝ≥0∞) ^ k * μ (ball z r) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact (h z _ (by positivity)).trans (by gcongr)

/-- The mass of the disc of radius `D L ^ β` grows at most like a power of `L`. -/
private theorem measure_ball_rpow_le (Cd : ℝ≥0) : ∃ q : ℝ, 0 < q ∧ ∀ μ : Measure ℂ,
    IsDoublingMeasure μ Cd → ∀ β : ℝ, 0 ≤ β → ∀ D : ℝ, ∃ A : ℝ, 0 < A ∧ ∀ L : ℝ, 1 ≤ L →
      μ.real (ball 0 (D * L ^ β)) ≤ A * L ^ (q * β) := by
  obtain ⟨γ, A, hγ, hγ1, hA, hbd⟩ := measure_rhoBall_bounds Cd
  refine ⟨1 / γ, by positivity, fun μ hμ β hβ D ↦ ?_⟩
  have hρ := hμ.massRadius_pos 0
  set E := max 1 (D / massRadius μ 0)
  have hE1 : 1 ≤ E := le_max_left _ _
  refine ⟨A * E ^ (1 / γ), by positivity, fun L hL ↦ ?_⟩
  have hLβ : 1 ≤ L ^ β := Real.one_le_rpow hL hβ
  have hr1 : 1 ≤ E * L ^ β := one_le_mul_of_one_le_of_one_le hE1 hLβ
  have hsub : ball (0 : ℂ) (D * L ^ β) ⊆ rhoBall μ 0 (E * L ^ β) := by
    refine ball_subset_ball ?_
    have : D ≤ E * massRadius μ 0 := (div_le_iff₀ hρ).1 (le_max_right _ _)
    calc D * L ^ β ≤ E * massRadius μ 0 * L ^ β := by gcongr
      _ = _ := by ring
  have hγγ : γ ≤ 1 / γ := by rw [le_div_iff₀ hγ]; nlinarith
  have h2 := (measure_mono hsub).trans (hbd μ hμ 0 _ (by linarith)).2
  rw [max_eq_right (Real.rpow_le_rpow_of_exponent_le hr1 hγγ)] at h2
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    mul_comm β, mul_assoc]

/-! ### The function without zeros -/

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
      rw [scaled_apply, scaled_apply, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        rhoBall]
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
    rw [scaled_apply, ← ofReal_measureReal (hμ.measure_ball_lt_top 0 s).ne,
      ← ENNReal.ofReal_mul hδ.le, ENNReal.ofReal_lt_one]
    have : (2 * (μ.real (ball 0 s) + 1))⁻¹ * (2 * (μ.real (ball 0 s) + 1)) = 1 :=
      inv_mul_cancel₀ (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right hδle hm0]
  rw [rhoBall, mem_ball, dist_zero_right]
  have h1 : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 hz).trans (le_abs_self R)
  have h2 : r₀ * s = |R| + r₀ := by rw [hs]; field_simp
  have h3 := mul_le_mul_of_nonneg_left hρs hr₀.le
  linarith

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
  have hsC₅ : 1 ≤ √C₅ := Real.one_le_sqrt.2 hC₅
  have hD1 : 1 ≤ C₄ * √C₅ := one_le_mul_of_one_le_of_one_le hC₄ hsC₅
  have hlogB : 0 ≤ Real.log B₂ := Real.log_nonneg hB₂1
  have hlogD : 0 ≤ Real.log (C₄ * √C₅) := Real.log_nonneg hD1
  set C₃ : ℝ := (2 * Real.log B₂ + A) * (2 / δ₀) + C₇ with hC₃
  have : 0 ≤ C₃ := by positivity
  refine ⟨C₃ / 2 + Real.log (C₄ * √C₅) * (2 / δ₀) + 1, max 1 δ₀, by positivity, le_max_left _ _,
    fun L hL ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLδ : δ₀ ≤ L := (le_max_right _ _).trans hL
  have hL0 : 0 < L := by linarith
  set N : ℕ := ⌈L / δ₀⌉₊
  have hN0 : 0 < N := Nat.ceil_pos.2 (div_pos hL0 hδ₀)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have hNle : (N : ℝ) ≤ L * (2 / δ₀) := by
    have h1 : (N : ℝ) < L / δ₀ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ L / δ₀ := (one_le_div hδ₀).2 hLδ
    calc (N : ℝ) ≤ 2 * (L / δ₀) := by linarith
      _ = L * (2 / δ₀) := by ring
  set δ : ℝ := L / N with hδdef
  have hδ : 0 < δ := div_pos hL0 hNR
  have hNδ : (N : ℝ) * δ = L := by rw [hδdef]; field_simp
  have hδle : δ ≤ δ₀ := by
    have h1 : L / δ₀ ≤ N := Nat.le_ceil _
    rw [div_le_iff₀ hδ₀] at h1
    rw [hδdef, div_le_iff₀ hNR, mul_comm]
    exact h1
  have hφδ := hφ.scaled hδ
  have hdδ := hd.scaled δ
  have hμδ := hφδ.isDoublingMeasure hdδ
  obtain ⟨K, hK, -⟩ := existsUnique_isFockKernel' hφδ
  obtain ⟨e, he⟩ := exists_isFockBasis' hφδ
  have hexp := he.isFockExpansion hφδ
  have hcov := he.covKernel_eq hφδ hK
  have hsub : ∀ z ∈ closedBall (0 : ℂ) R, z ∈ rhoBall (scaled δ μ) 0 r₀ :=
    closedBall_subset_rhoBall hμ hμδ R hr₀ hδ hδle
  set k : ℂ → ℂ := normalizedKernel K 0 with hk
  have hkd : Differentiable ℂ k := by
    have := (hK.memFockSpace 0).1
    exact this.div_const _
  have hklow : ∀ z ∈ closedBall (0 : ℂ) R, c₁ * Real.exp (δ * φ z) ≤ ‖k z‖ := by
    intro z hz
    have h1 := hlow _ _ hφδ hdδ e hexp 0 z (hsub z hz)
    rw [hcov, ← hK.conj_symm z 0, RCLike.norm_conj] at h1
    obtain ⟨-, h2, h3⟩ := hdiag _ _ hφδ hdδ e hexp 0
    rw [hcov] at h2 h3
    have h00 : ‖K 0 0‖ = (K 0 0).re := by
      rw [hK.self_eq 0, ofReal_re, Complex.norm_real, Real.norm_of_nonneg (fockNormSq_nonneg ..)]
    have h4 : 0 < (K 0 0).re := lt_of_lt_of_le (by positivity) h2
    have h5 : √‖K 0 0‖ ≤ √C₅ * Real.exp (δ * φ 0) := by
      rw [h00, Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by linarith),
        ← Real.exp_natCast_mul]
      exact_mod_cast h3
    have h6 : 0 < √‖K 0 0‖ := Real.sqrt_pos.2 (h00 ▸ h4)
    rw [hk, normalizedKernel, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), le_div_iff₀ h6]
    refine le_trans ?_ h1
    calc c₁ * Real.exp (δ * φ z) * √‖K 0 0‖
        ≤ c₁ * Real.exp (δ * φ z) * (√C₅ * Real.exp (δ * φ 0)) := by gcongr
      _ = C₄⁻¹ * Real.exp (δ * φ 0 + δ * φ z) := by
          rw [hc₁, Real.exp_add]
          have : √C₅ ≠ 0 := by positivity
          field_simp
  -- the radii of `L μ` are not much smaller than those of `δ μ`
  have hσ := hσ₀ φ μ hφ hd δ N hδ hN0
  rw [hNδ] at hσ
  set c := ENNReal.ofReal (Real.exp (N * A))
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hpt : ∀ z, ‖k z ^ N‖ ^ 2 * Real.exp (-2 * (L * φ z)) ≤
      B₂ ^ (2 * N) * (dist z 0 ^ (0 : ℝ) * Real.exp (-(1 * phiDist (scaled δ μ) z 0 ^ ε))) := by
    intro z
    have h1 : ‖k z‖ ≤ B₂ * Real.exp (δ * φ z) * Real.exp (-phiDist (scaled δ μ) z 0 ^ ε) := by
      refine (hup _ _ hφδ hdδ K hK 0 z).trans ?_
      gcongr
      exact le_max_left _ _
    have hd0 : 0 ≤ phiDist (scaled δ μ) z 0 ^ ε := Real.rpow_nonneg (phiDist_nonneg ..) _
    set d := phiDist (scaled δ μ) z 0 ^ ε
    rw [norm_pow, ← pow_mul, mul_comm N, Real.rpow_zero, one_mul, one_mul]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h1 (2 * N))
      (Real.exp_nonneg _)).trans ?_
    rw [mul_pow, mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, mul_assoc, mul_assoc,
      ← Real.exp_add, ← Real.exp_add]
    gcongr
    have h2 : ((2 * N : ℕ) : ℝ) * (δ * φ z) = 2 * (L * φ z) := by
      rw [← hNδ]; push_cast; ring
    have h3 : d ≤ ((2 * N : ℕ) : ℝ) * d := by
      refine le_mul_of_one_le_left hd0 ?_
      exact_mod_cast (by omega : 1 ≤ 2 * N)
    rw [h2]
    linarith
  have hint : ∫⁻ z, ENNReal.ofReal (‖k z ^ N‖ ^ 2 * Real.exp (-2 * (L * φ z)))
      ∂sigmaMeasure (scaled L μ) ≤ ENNReal.ofReal (Real.exp (C₃ * L)) := by
    have h1 := (h27 _ hμδ 0).2
    rw [Real.rpow_zero, mul_one] at h1
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (B₂ ^ (2 * N)) * ENNReal.ofReal (dist z 0 ^ (0 : ℝ) *
            Real.exp (-(1 * phiDist (scaled δ μ) z 0 ^ ε))) ∂sigmaMeasure (scaled L μ) := by
          refine lintegral_mono fun z ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt z)
      _ = ENNReal.ofReal (B₂ ^ (2 * N)) * ∫⁻ z, ENNReal.ofReal (dist z 0 ^ (0 : ℝ) *
            Real.exp (-(1 * phiDist (scaled δ μ) z 0 ^ ε))) ∂sigmaMeasure (scaled L μ) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (B₂ ^ (2 * N)) * (c * ENNReal.ofReal C₇) := by
          refine mul_le_mul_right ((lintegral_mono' hσ le_rfl).trans ?_) _
          rw [lintegral_smul_measure, smul_eq_mul]
          exact mul_le_mul_right h1 _
      _ ≤ _ := by
          rw [show c = ENNReal.ofReal (Real.exp (N * A)) from rfl,
            ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : B₂ ^ (2 * N) = Real.exp (((2 * N : ℕ) : ℝ) * Real.log B₂) := by
            rw [Real.exp_natCast_mul, Real.exp_log (by linarith)]
          have e3 : C₇ ≤ Real.exp (C₇ * L) :=
            (le_mul_of_one_le_right hC₇.le hL1).trans (by
              linarith [Real.add_one_le_exp (C₇ * L)])
          rw [e1]
          refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (Real.exp_nonneg _))
            (Real.exp_nonneg _)).trans ?_
          rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
          have h5 := mul_le_mul_of_nonneg_right hNle
            (show (0 : ℝ) ≤ 2 * Real.log B₂ + A by positivity)
          rw [hC₃]
          push_cast
          linear_combination h5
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
  have hmeas : AEStronglyMeasurable (fun z ↦ ‖h z‖ ^ 2 * Real.exp (-2 * (L * φ z)))
      (sigmaMeasure (scaled L μ)) := by
    have := hhd.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  have hnn : 0 ≤ᵐ[sigmaMeasure (scaled L μ)] fun z ↦ ‖h z‖ ^ 2 * Real.exp (-2 * (L * φ z)) :=
    ae_of_all _ fun z ↦ by positivity
  refine ⟨h, ⟨hhd, ?_⟩, ?_, fun z hz ↦ ?_⟩
  · have hm : AEStronglyMeasurable (fun z ↦ h z * (Real.exp (-(L * φ z)) : ℂ))
        (sigmaMeasure (scaled L μ)) := by
      have := hhd.continuous
      exact Continuous.aestronglyMeasurable (by fun_prop)
    rw [memLp_two_iff_integrable_sq_norm hm]
    have heq : (fun z ↦ ‖h z * (Real.exp (-(L * φ z)) : ℂ)‖ ^ 2) =
        fun z ↦ ‖h z‖ ^ 2 * Real.exp (-2 * (L * φ z)) := by
      funext z
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), mul_pow,
        ← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [heq]
    exact ⟨hmeas, (hasFiniteIntegral_iff_ofReal hnn).2 (hint'.trans_lt ENNReal.one_lt_top)⟩
  · rw [fockNormSq, integral_eq_lintegral_of_nonneg_ae hnn hmeas]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hint').trans_eq ENNReal.toReal_one
  · have h1 := pow_le_pow_left₀ (by positivity) (hklow z hz) N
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

/-- The probability that a standard Gaussian variable is close to a given bounded number. -/
theorem le_stdComplexGaussian_closedBall (B : ℝ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ b : ℂ, ‖b‖ ≤ B → ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ENNReal.ofReal (c * t ^ 2) ≤ stdComplexGaussian (closedBall b t) := by
  refine ⟨Real.exp (-(|B| + 1) ^ 2), Real.exp_pos _,
    Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg _)), fun b hb t ht ht1 ↦ ?_⟩
  rw [stdComplexGaussian, withDensity_apply _ measurableSet_closedBall]
  have h : ∀ z ∈ closedBall b t,
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-(|B| + 1) ^ 2)) ≤
        ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2)) := by
    intro z hz
    have h1 : ‖z‖ ≤ |B| + 1 := by
      rw [mem_closedBall, dist_eq_norm] at hz
      linarith [norm_le_norm_add_norm_sub' z b, le_abs_self B]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact Real.exp_le_exp.2 (neg_le_neg (pow_le_pow_left₀ (norm_nonneg _) h1 2))
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_closedBall h)
  rw [setLIntegral_const, Complex.volume_closedBall, ← ENNReal.ofReal_pow ht,
    ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

/-- The event of the proof of Theorem 1.9: the coefficients are close to those of a function
`h = ∑ bₙ uₙ` with `|h| ≥ η / w` on `U`, within `t n` for `n ∉ S` and very close for `n ∈ S`.  Then
`∑ aₙ uₙ` has no zeros in `U`. -/
theorem le_measure_forall_ne_zero (B : ℝ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    ∀ u : ℕ → ℂ → ℂ, IsGAFSystem u →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ (U : Set ℂ) (w : ℂ → ℝ) (b : ℕ → ℂ) (t : ℕ → ℝ) (S : Finset ℕ) (η M : ℝ),
      0 < η → η ≤ 1 → 1 ≤ M → (∀ z ∈ U, 0 < w z) → (∀ n, ‖b n‖ ≤ B) → (∀ n, 0 ≤ t n) →
      (∀ z ∈ U, (Summable fun n ↦ ‖u n z‖ ^ 2) ∧ (∑' n, ‖u n z‖ ^ 2) * w z ^ 2 ≤ M ^ 2) →
      (∀ z ∈ U, (Summable fun n ↦ b n * u n z) ∧ η ≤ ‖∑' n, b n * u n z‖ * w z) →
      (∀ z ∈ U, ∑' n, (if n ∈ S then 0 else ENNReal.ofReal (t n * ‖u n z‖ * w z)) ≤
        ENNReal.ofReal (η / 2)) →
      ∑' n, (if n ∈ S then 0 else P {ω | t n < ‖a n ω - b n‖}) ≤ 1 / 2 →
      ENNReal.ofReal (1 / 2 * (c * (η / (4 * M)) ^ 2 / (S.card + 1)) ^ S.card) ≤
        P {ω | ∀ z ∈ U, gaf u a ω z ≠ 0} := by
  obtain ⟨c, hc, hc1, hsmall⟩ := le_stdComplexGaussian_closedBall B
  refine ⟨c, hc, hc1, fun u hu Ω _ P a ha U w b t S η M hη hη1 hM hw hb ht hK hh htail hprob ↦ ?_⟩
  have := ha.isProbabilityMeasure
  obtain ⟨a', ha'm, ha', hae⟩ := ha.exists_measurable
  set s : ℝ := η / (4 * M * √(S.card + 1)) with hs
  have hsq : 1 ≤ √((S.card : ℝ) + 1) := Real.one_le_sqrt.2 (le_add_of_nonneg_left (by positivity))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by
    rw [hs, div_le_one (by positivity)]
    have : 1 ≤ M * √((S.card : ℝ) + 1) := one_le_mul_of_one_le_of_one_le hM hsq
    linarith
  set E₁ : Set Ω := {ω | ∀ n ∉ S, ‖a' n ω - b n‖ ≤ t n} with hE₁
  set E₂ : Set Ω := ⋂ n ∈ S, a' n ⁻¹' closedBall (b n) s with hE₂
  -- the coefficients far from `S`
  have h1 : 1 / 2 ≤ P E₁ := by
    have hm : MeasurableSet E₁ := by
      have : E₁ = ⋂ n, ⋂ (_ : n ∉ S), {ω | ‖a' n ω - b n‖ ≤ t n} := by
        ext; simp [hE₁]
      rw [this]
      exact MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_le ((ha'm n).sub_const _).norm measurable_const
    have hc : P E₁ᶜ ≤ 1 / 2 := by
      have hsub : E₁ᶜ ⊆ ⋃ n, {ω | n ∉ S ∧ t n < ‖a' n ω - b n‖} := by
        intro ω hω
        simp only [hE₁, mem_compl_iff, mem_ofPred_eq, not_forall, not_le] at hω
        obtain ⟨n, hn, h⟩ := hω
        exact mem_iUnion.2 ⟨n, hn, h⟩
      refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
      refine le_trans (tsum_le_tsum fun n ↦ ?_) hprob
      split_ifs with hn
      · simp [hn]
      · refine (measure_mono_ae ?_)
        filter_upwards [hae] with ω h1 (h2 : n ∉ S ∧ t n < ‖a' n ω - b n‖)
        rw [h1 n]
        exact h2.2
    have := prob_add_prob_compl (μ := P) hm
    by_contra h
    refine absurd this (ne_of_lt ?_)
    calc P E₁ + P E₁ᶜ < 1 / 2 + 1 / 2 :=
          ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) hc) (not_le.1 h) hc
      _ = 1 := ENNReal.add_halves 1
  -- the coefficients in `S`
  have h2 : ENNReal.ofReal ((c * s ^ 2) ^ S.card) ≤ P E₂ := by
    rw [hE₂, ha'.iIndepFun.measure_inter_preimage_eq_mul S (fun _ _ ↦ measurableSet_closedBall),
      ENNReal.ofReal_pow (by positivity), ← Finset.prod_const]
    refine Finset.prod_le_prod fun n _ ↦ ?_
    rw [← Measure.map_apply (ha'm n) measurableSet_closedBall, (ha'.hasLaw n).map_eq]
    exact hsmall _ (hb n) _ hs0.le hs1
  -- independence
  have hind : P (E₁ ∩ E₂) = P E₁ * P E₂ := by
    set m : ℕ → MeasurableSpace Ω := fun n ↦ MeasurableSpace.comap (a' n) inferInstance
    have hle : ∀ n, m n ≤ ‹MeasurableSpace Ω› := fun n ↦ (ha'm n).comap_le
    have hi : iIndep m P := (iIndepFun_iff_iIndep _ _ _).1 ha'.iIndepFun
    have h12 := indep_iSup_of_disjoint (S := (↑S : Set ℕ)ᶜ) (T := ↑S) hle hi
      disjoint_compl_left
    refine (Indep_iff _ _ _).1 h12 E₁ E₂ ?_ ?_
    · have : E₁ = ⋂ n, ⋂ (_ : n ∉ S), a' n ⁻¹' closedBall (b n) (t n) := by
        ext; simp [hE₁, dist_eq_norm]
      rw [this]
      refine MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun hn ↦ ?_
      have hn' : n ∈ (↑S : Set ℕ)ᶜ := hn
      exact le_biSup m hn' _ ⟨_, measurableSet_closedBall, rfl⟩
    · rw [hE₂]
      refine S.measurableSet_biInter fun n hn ↦ ?_
      have hn' : n ∈ (↑S : Set ℕ) := hn
      exact le_biSup m hn' _ ⟨_, measurableSet_closedBall, rfl⟩
  have hfin : ENNReal.ofReal (1 / 2 * (c * (η / (4 * M)) ^ 2 / (S.card + 1)) ^ S.card) ≤
      P (E₁ ∩ E₂) := by
    have e : c * (η / (4 * M)) ^ 2 / (S.card + 1) = c * s ^ 2 := by
      rw [hs, div_pow, div_pow, mul_pow (4 * M), Real.sq_sqrt (by positivity), ← div_div,
        mul_div_assoc]
    rw [hind, e, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    exact mul_le_mul' h1 h2
  refine hfin.trans (measure_mono_ae ?_)
  filter_upwards [hae, ae_tendstoLocallyUniformly_gaf hu ha] with ω hω hlim hE z hz
  obtain ⟨hE1, hE2⟩ := (hE : ω ∈ E₁ ∩ E₂)
  obtain ⟨hKs, hKM⟩ := hK z hz
  obtain ⟨hhs, hhη⟩ := hh z hz
  have hwz := hw z hz
  have hclose : ∀ n ∈ S, ‖a n ω - b n‖ ≤ s := by
    intro n hn
    have := mem_iInter₂.1 hE2 n hn
    rwa [mem_preimage, mem_closedBall, dist_eq_norm, ← hω n] at this
  have hfar : ∀ n ∉ S, ‖a n ω - b n‖ ≤ t n := fun n hn ↦ hω n ▸ hE1 n hn
  -- the part of the sum in `S`
  have hsum1 : (∑ n ∈ S, ‖u n z‖) * w z ≤ √S.card * M := by
    have h3 : (∑ n ∈ S, ‖u n z‖) ^ 2 ≤ S.card * ∑' n, ‖u n z‖ ^ 2 :=
      sq_sum_le_card_mul_sum_sq.trans (mul_le_mul_of_nonneg_left
        (hKs.sum_le_tsum S fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _))
    refine (sq_le_sq₀ (by positivity) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc _ ≤ S.card * (∑' n, ‖u n z‖ ^ 2) * w z ^ 2 := by gcongr
      _ ≤ _ := by rw [mul_assoc]; gcongr
  have hsum1' : s * (√S.card * M) ≤ η / 4 := by
    have h3 : √(S.card : ℝ) ≤ √((S.card : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have h4 : s * (√((S.card : ℝ) + 1) * M) = η / 4 := by
      rw [hs]
      have : √((S.card : ℝ) + 1) ≠ 0 := by positivity
      have : M ≠ 0 := by positivity
      field_simp
    rw [← h4]
    gcongr
  have hbound : ∀ N : ℕ, ‖∑ n ∈ Finset.range N, a n ω * u n z -
      ∑ n ∈ Finset.range N, b n * u n z‖ * w z ≤ 3 / 4 * η := by
    intro N
    have h3 : ‖∑ n ∈ Finset.range N, a n ω * u n z - ∑ n ∈ Finset.range N, b n * u n z‖ * w z ≤
        ∑ n ∈ Finset.range N, ((if n ∈ S then s * (‖u n z‖ * w z) else 0) +
          (if n ∈ S then 0 else t n * ‖u n z‖ * w z)) := by
      rw [← Finset.sum_sub_distrib]
      refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) hwz.le).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun n _ ↦ ?_
      rw [← sub_mul, norm_mul]
      split_ifs with hn
      · rw [add_zero, ← mul_assoc]
        gcongr
        exact hclose n hn
      · rw [zero_add]
        gcongr
        exact hfar n hn
    have h4 : ∑ n ∈ Finset.range N, (if n ∈ S then s * (‖u n z‖ * w z) else 0) ≤ η / 4 := by
      rw [Finset.sum_ite_mem]
      refine (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ by positivity).trans ?_
      rw [← Finset.mul_sum, ← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_left hsum1 hs0.le).trans hsum1'
    have h5 : ∑ n ∈ Finset.range N, (if n ∈ S then 0 else t n * ‖u n z‖ * w z) ≤ η / 2 := by
      have hnn : ∀ n, 0 ≤ (if n ∈ S then 0 else t n * ‖u n z‖ * w z) := fun n ↦ by
        have := ht n
        split_ifs <;> positivity
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hnn n]
      refine le_trans ?_ (htail z hz)
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ ↦ ?_)) (sum_le_tsum _)
      split_ifs <;> simp
    rw [Finset.sum_add_distrib] at h3
    linarith
  have hdiff : ‖gaf u a ω z - ∑' n, b n * u n z‖ * w z ≤ 3 / 4 * η :=
    le_of_tendsto' ((((tendstoLocallyUniformlyOn_univ.2 hlim).tendsto_at (mem_univ z)).sub
      hhs.hasSum.tendsto_sum_nat).norm.mul_const (w z)) hbound
  intro h0
  rw [h0, zero_sub, norm_neg] at hdiff
  linarith

/-- The coefficients far from the disc satisfy the first event with probability at least `1/2`. -/
theorem tsum_measure_far_le {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ) (N : ℕ)
    (B : ℝ) {r : ℝ} (hr : 0 < r) : ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ p : ℕ → ℂ,
      HasBoundedCount (scaled L μ) p N →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ B) →
      ∑' n, (if ‖p n‖ < r then 0 else
        P {ω | L * ‖p n‖ / massRadius (scaled L μ) 0 < ‖a n ω - b n‖}) ≤ 1 / 2 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨C₃, hC₃, hrad⟩ := hrad μ hμ 0
  obtain ⟨Cc, hCc, hcount⟩ := encard_mem_ball_le Cd N
  set aa : ℝ := r ^ 2 / (4 * C₃ ^ 2) with haa
  have haa0 : 0 < aa := by positivity
  set m : ℝ := μ.real (ball 0 r) with hm
  -- the thresholds
  have hT : ∀ᶠ L : ℝ in atTop, 1 ≤ L ∧ C₃ * L ^ (-γ) ≤ r ∧ 2 * |B| * C₃ ≤ L * r ∧
      (Cd : ℝ) * Real.exp (-(aa * L)) ≤ 1 / 2 ∧
      2 * (Cc * m * Cd) * (L * Real.exp (-(aa * L))) ≤ 1 / 2 := by
    refine (eventually_ge_atTop 1).and (.and ?_ (.and ?_ (.and ?_ ?_)))
    · have h := (tendsto_rpow_neg_atTop hγ).const_mul C₃
      rw [mul_zero] at h
      exact (h.eventually_lt_const hr).mono fun _ h ↦ h.le
    · exact (tendsto_id.atTop_mul_const hr).eventually_ge_atTop _
    · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 aa haa0).const_mul (Cd : ℝ)
      simp only [Real.rpow_zero, one_mul, mul_zero, neg_mul] at h
      exact (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h ↦ h.le
    · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 aa haa0).const_mul
        (2 * (Cc * m * Cd))
      simp only [Real.rpow_one, mul_zero, neg_mul] at h
      exact (h.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ h ↦ h.le
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hT
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL p hp Ω _ P a ha b hb ↦ ?_⟩
  obtain ⟨hL1, hLr, hLB, hLx, hLf⟩ := hL₀ L ((le_max_left _ _).trans hL)
  have := ha.isProbabilityMeasure
  have hL0 : 0 < L := by linarith
  have hμL : IsDoublingMeasure (scaled L μ) Cd :=
    (hφ.scaled hL0).isDoublingMeasure (hμ.doublingWith.scaled L)
  set ρ := massRadius (scaled L μ) 0
  have hρ : 0 < ρ := hμL.massRadius_pos 0
  have hρle : ρ ≤ C₃ * L ^ (-γ) := (hrad L hL1 0 (by simp)).2
  have hρC : ρ ≤ C₃ := hρle.trans (mul_le_of_le_one_right hC₃.le
    (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)))
  set x : ℝ := Real.exp (-(aa * L ^ 2)) with hx
  have hxL : x ≤ Real.exp (-(aa * L)) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ haa0.le))
    nlinarith
  -- one term
  set e : ℕ → ℝ≥0∞ := fun j ↦ ENNReal.ofReal (x ^ (j + 1)) with he
  have hterm : ∀ n, r ≤ ‖p n‖ → ∀ j : ℕ, 2 ^ j * r ≤ ‖p n‖ →
      P {ω | L * ‖p n‖ / ρ < ‖a n ω - b n‖} ≤ e j := by
    intro n _ j hj
    set T := L * ‖p n‖ / ρ with hTdef
    have hT1 : L * (2 ^ j * r) / C₃ ≤ T := by
      rw [hTdef]
      gcongr
    have hTB : 2 * |B| ≤ T := by
      refine le_trans ?_ hT1
      rw [le_div_iff₀ hC₃]
      refine hLB.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hr.le ?_) hL0.le)
      exact one_le_pow₀ one_le_two
    have h1 : P {ω | T < ‖a n ω - b n‖} ≤ P (a n ⁻¹' {w | (T / 2) ^ 2 < ‖w‖ ^ 2}) := by
      refine measure_mono fun ω (hω : T < ‖a n ω - b n‖) ↦ ?_
      have h2 : ‖a n ω - b n‖ ≤ ‖a n ω‖ + ‖b n‖ := norm_sub_le _ _
      have h3 := (hb n).trans (le_abs_self B)
      exact pow_lt_pow_left₀ (by linarith : T / 2 < ‖a n ω‖) (by positivity) two_ne_zero
    have h4 : P (a n ⁻¹' {w | (T / 2) ^ 2 < ‖w‖ ^ 2}) =
        ENNReal.ofReal (Real.exp (-(T / 2) ^ 2)) := by
      have hlaw := ha.hasLaw n
      have hms : MeasurableSet {w : ℂ | (T / 2) ^ 2 < ‖w‖ ^ 2} :=
        measurableSet_lt measurable_const (by fun_prop)
      rw [← Measure.map_apply_of_aemeasurable hlaw.aemeasurable hms, hlaw.map_eq,
        stdComplexGaussian_eq]
      have h5 : {w : ℂ | (T / 2) ^ 2 < ‖w‖ ^ 2} = (fun w : ℂ ↦ ‖w‖ ^ 2) ⁻¹' Ioi ((T / 2) ^ 2) :=
        rfl
      rw [h5, ← Measure.map_apply (by fun_prop) measurableSet_Ioi,
        map_norm_sq_properComplexGaussianScalar]
      have := isProbabilityMeasure_expMeasure one_pos
      rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← ofReal_cdf,
        cdf_expMeasure_eq one_pos, ite_eq_left (sq_nonneg _), one_mul, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (sub_nonneg.2 (Real.exp_le_one_iff.2
          (neg_nonpos.2 (sq_nonneg _))))]
      rw [sub_sub_cancel]
    refine h1.trans (h4.trans_le (ENNReal.ofReal_le_ofReal ?_))
    rw [hx, ← Real.exp_natCast_mul, Real.exp_le_exp]
    have h6 : L * (2 ^ j * r) / C₃ / 2 ≤ T / 2 := by gcongr
    have h7 := pow_le_pow_left₀ (by positivity) h6 2
    have h8 : ((j : ℝ) + 1) ≤ (2 ^ j) ^ 2 := by
      have : j + 1 ≤ (2 ^ j) ^ 2 :=
        (Nat.lt_two_pow_self (n := j)).trans_le (Nat.le_self_pow two_ne_zero _)
      exact_mod_cast this
    have h9 : (L * (2 ^ j * r) / C₃ / 2) ^ 2 = aa * L ^ 2 * (2 ^ j) ^ 2 := by
      rw [haa]; field_simp; ring
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ aa * L ^ 2 by positivity)
    push_cast
    linear_combination h7 + h10 + h9.le
  -- the dyadic decomposition
  have hdy : ∀ n, (if ‖p n‖ < r then 0 else P {ω | L * ‖p n‖ / ρ < ‖a n ω - b n‖}) ≤
      ∑' j : ℕ, {n | p n ∈ ball 0 (2 ^ (j + 1) * r)}.indicator (fun _ ↦ e j) n := by
    intro n
    split_ifs with hn
    · simp
    push Not at hn
    obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near ((one_le_div hr).2 hn) one_lt_two
    rw [le_div_iff₀ hr] at hj1
    rw [div_lt_iff₀ hr] at hj2
    refine (hterm n hn j hj1).trans
      (le_trans ?_ (CompleteLattice.summable.le_tsum j fun _ _ ↦ zero_le))
    rw [indicator_of_mem]
    exact mem_ball_zero_iff.2 hj2
  have hcard : ∀ j : ℕ, ∑' n, {n | p n ∈ ball 0 (2 ^ (j + 1) * r)}.indicator (fun _ ↦ e j) n ≤
      ENNReal.ofReal (Cc * L * m * Cd ^ (j + 1) * x ^ (j + 1)) := by
    intro j
    have hR : ρ ≤ 2 ^ (j + 1) * r := (hρle.trans hLr).trans
      (le_mul_of_one_le_left hr.le (one_le_pow₀ one_le_two))
    obtain ⟨hfin, hcard⟩ := hcount _ hμL ℕ p hp 0 _ hR
    rw [tsum_eq_sum (s := hfin.toFinset) fun n hn ↦ indicator_of_notMem (by simpa using hn) _,
      Finset.sum_congr rfl fun n hn ↦ indicator_of_mem (hfin.mem_toFinset.1 hn) _,
      Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card _ hfin, he,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    refine hcard.trans ?_
    have h1 : μ.real (ball 0 (2 ^ (j + 1) * r)) ≤ Cd ^ (j + 1) * m := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      refine (measure_ball_two_pow_le hμ.doublingWith 0 hr (j + 1)).trans_eq ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (NNReal.coe_nonneg _),
        ENNReal.ofReal_coe_nnreal, hm, ofReal_measureReal (hμ.measure_ball_lt_top 0 r).ne]
    rw [scaled_real hL0.le]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hL0.le) hCc.le).trans_eq
      (by ring)
  set q : ℝ := Cd * x with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hxL (NNReal.coe_nonneg _)).trans hLx
  have hgeo : HasSum (fun j : ℕ ↦ Cc * L * m * q * q ^ j) (Cc * L * m * q * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 (by linarith)).mul_left _
  calc _ ≤ ∑' n, ∑' j : ℕ, {n | p n ∈ ball 0 (2 ^ (j + 1) * r)}.indicator (fun _ ↦ e j) n :=
        tsum_le_tsum hdy
    _ = ∑' j : ℕ, ∑' n, {n | p n ∈ ball 0 (2 ^ (j + 1) * r)}.indicator (fun _ ↦ e j) n :=
        tsum_comm
    _ ≤ ∑' j : ℕ, ENNReal.ofReal (Cc * L * m * q * q ^ j) := by
        refine tsum_le_tsum fun j ↦ (hcard j).trans_eq ?_
        rw [hq]; ring_nf
    _ = ENNReal.ofReal (Cc * L * m * q * (1 - q)⁻¹) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hgeo.summable, hgeo.tsum_eq]
    _ ≤ ENNReal.ofReal (1 / 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (1 - q)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) two_pos]; linarith
        refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_trans ?_ hLf)
        have h2 : Cc * L * m * q ≤ Cc * L * m * (Cd * Real.exp (-(aa * L))) := by
          rw [hq]; gcongr
        linear_combination 2 * h2
    _ = 1 / 2 := by
        rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- The sum of the elements of the frame far from the disc is very small. -/
theorem tsum_far_le (Cd : ℝ≥0) : ∃ β : ℝ, 0 ≤ β ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (N : ℕ) (R C₀ : ℝ), ∃ C₁ L₀ : ℝ, 0 < C₁ ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ (p : ℕ → ℂ) (K : ℂ → ℂ → ℂ), HasBoundedCount (scaled L μ) p N →
      IsFockKernel (fun z ↦ L * φ z) (scaled L μ) K → ∀ z ∈ closedBall (0 : ℂ) R,
      ∑' n, (if ‖p n‖ < C₁ * L ^ β then 0 else
        ENNReal.ofReal (L * ‖p n‖ / massRadius (scaled L μ) 0 * ‖normalizedKernel K (p n) z‖ *
          Real.exp (-(L * φ z)))) ≤ ENNReal.ofReal (Real.exp (-(C₀ * L))) := by
  obtain ⟨C₂, ε, hC₂, hε, -, hup⟩ := norm_normalizedKernel_le Cd
  obtain ⟨δ, hδ, -, hfar⟩ := lemma2_6_far Cd
  obtain ⟨C₆, hC₆, hfar⟩ := hfar 1 one_pos
  obtain ⟨γ, γ', hγ, hγ', hrad⟩ := massRadius_scaled_bounds Cd
  have hδε : 0 < δ * ε := mul_pos hδ hε
  refine ⟨max 0 (1 / (δ * ε) - γ), le_max_left _ _, fun φ μ hφ hd N R C₀ ↦ ?_⟩
  set β : ℝ := max 0 (1 / (δ * ε) - γ)
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨C₃, hC₃, hrad⟩ := hrad μ hμ |R|
  obtain ⟨C₇, hC₇, hsum⟩ := tsum_exp_phiDist_le Cd (ε := ε) (c := 1 / 2) (k := 1) hε
    (by norm_num) zero_le_one N
  set cc : ℝ := (C₆⁻¹ * ((2 * C₃)⁻¹) ^ δ) ^ ε with hcc
  have hcc0 : 0 < cc := by positivity
  set KK : ℝ := 2 * C₂ * C₇ * C₃ ^ 2 with hKK
  have hKK0 : 0 < KK := by positivity
  set MM : ℝ := 2 * (KK + 1 + γ' + |C₀|) with hMM
  have : 0 < MM := by positivity
  set C₁ : ℝ := max (max 1 (2 * |R|)) (max (2 * C₃ + 1) ((MM / cc) ^ (1 / (δ * ε))))
  have : 1 ≤ C₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁R : 2 * |R| ≤ C₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hC₁C : 2 * C₃ + 1 ≤ C₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hC₁M : MM ≤ cc * C₁ ^ (δ * ε) := by
    have h1 : (MM / cc) ^ (1 / (δ * ε)) ≤ C₁ := (le_max_right _ _).trans (le_max_right _ _)
    have h2 := Real.rpow_le_rpow (by positivity) h1 hδε.le
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδε.ne', Real.rpow_one,
      div_le_iff₀' hcc0] at h2
    exact h2
  refine ⟨C₁, 1, by linarith, le_rfl, fun L hL p K hp hK z hz ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hφL := hφ.scaled hL0
  have hdL := hd.scaled L
  have hμL := hφL.isDoublingMeasure hdL
  have hzR : ‖z‖ ≤ |R| := (mem_closedBall_zero_iff.1 hz).trans (le_abs_self R)
  set ρ₀ := massRadius (scaled L μ) 0
  set ρz := massRadius (scaled L μ) z
  have hρ₀ : 0 < ρ₀ := hμL.massRadius_pos 0
  have hρz : 0 < ρz := hμL.massRadius_pos z
  have hz' := hrad L hL z (mem_closedBall_zero_iff.2 hzR)
  have h0' := hrad L hL 0 (by simp)
  have hρzle : ρz ≤ C₃ * L ^ (-γ) := hz'.2
  have hρzC : ρz ≤ C₃ := hρzle.trans (mul_le_of_le_one_right hC₃.le
    (Real.rpow_le_one_of_one_le_of_nonpos hL (by linarith)))
  have hratio : ρz / ρ₀ ≤ C₃ ^ 2 * L ^ γ' := by
    have h1 : C₃⁻¹ * L ^ (-γ') ≤ ρ₀ := h0'.1
    have h2 : ρz ≤ C₃ := hρzC
    rw [div_le_iff₀ hρ₀]
    have h3 : 1 ≤ C₃ * L ^ γ' * ρ₀ := by
      have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ C₃ * L ^ γ' by positivity)
      rw [Real.rpow_neg hL0.le] at h4
      have h5 : C₃ * L ^ γ' * (C₃⁻¹ * (L ^ γ')⁻¹) = 1 := by
        have : L ^ γ' ≠ 0 := (Real.rpow_pos_of_pos hL0 _).ne'
        field_simp
      rwa [h5] at h4
    calc ρz ≤ C₃ * 1 := by rwa [mul_one]
      _ ≤ C₃ * (C₃ * L ^ γ' * ρ₀) := by gcongr
      _ = _ := by ring
  -- one term
  set E : ℝ := C₂ * L / ρ₀ * Real.exp (-(MM * L / 2)) * 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have hterm : ∀ n, C₁ * L ^ β ≤ ‖p n‖ →
      L * ‖p n‖ / ρ₀ * ‖normalizedKernel K (p n) z‖ * Real.exp (-(L * φ z)) ≤
        E * (dist (p n) z ^ (1 : ℝ) *
          Real.exp (-(1 / 2 * phiDist (scaled L μ) (p n) z ^ ε))) := by
    intro n hn
    have hLβ : 1 ≤ L ^ β := Real.one_le_rpow hL (le_max_left _ _)
    have hpC : C₁ ≤ ‖p n‖ := (le_mul_of_one_le_right (by linarith) hLβ).trans hn
    have hdist : ‖p n‖ / 2 ≤ dist z (p n) := by
      rw [dist_comm, dist_eq_norm]
      linarith [norm_sub_norm_le (p n) z]
    have hd1 : 1 * ρz < dist z (p n) := by linarith
    have h1 := (hfar _ hμL z (p n) hd1).1
    set D := phiDist (scaled L μ) z (p n) with hD
    have : 0 ≤ D := phiDist_nonneg ..
    have hbase : (2 * C₃)⁻¹ * (‖p n‖ * L ^ γ) ≤ dist z (p n) / ρz := by
      rw [le_div_iff₀ hρz]
      refine le_trans ?_ hdist
      have h2 : L ^ γ * ρz ≤ C₃ := by
        have h3 := mul_le_mul_of_nonneg_left hρzle (Real.rpow_nonneg hL0.le γ)
        rw [mul_left_comm, ← Real.rpow_add hL0, add_neg_cancel, Real.rpow_zero,
          mul_one] at h3
        exact h3
      calc (2 * C₃)⁻¹ * (‖p n‖ * L ^ γ) * ρz = (2 * C₃)⁻¹ * ‖p n‖ * (L ^ γ * ρz) := by ring
        _ ≤ (2 * C₃)⁻¹ * ‖p n‖ * C₃ := by gcongr
        _ = _ := by field_simp
    have hbig : C₁ ^ (δ * ε) * L ≤ (‖p n‖ * L ^ γ) ^ (δ * ε) := by
      have h2 : C₁ * L ^ (β + γ) ≤ ‖p n‖ * L ^ γ := by
        rw [Real.rpow_add hL0, ← mul_assoc]
        gcongr
      refine le_trans ?_ (Real.rpow_le_rpow (by positivity) h2 hδε.le)
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hL0.le]
      gcongr
      refine (Real.rpow_one L).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hL ?_)
      have h3 : 1 / (δ * ε) ≤ β + γ := by
        have := le_max_right 0 (1 / (δ * ε) - γ)
        linarith
      rwa [div_le_iff₀ hδε] at h3
    have hDM : MM * L ≤ D ^ ε := by
      have h2 : C₆⁻¹ * ((2 * C₃)⁻¹ * (‖p n‖ * L ^ γ)) ^ δ ≤ D := by
        refine le_trans ?_ h1
        gcongr
      have h3 := Real.rpow_le_rpow (by positivity) h2 hε.le
      have e : C₆⁻¹ * ((2 * C₃)⁻¹ * (‖p n‖ * L ^ γ)) ^ δ =
          C₆⁻¹ * ((2 * C₃)⁻¹) ^ δ * (‖p n‖ * L ^ γ) ^ δ := by
        rw [Real.mul_rpow (by positivity) (by positivity), mul_assoc]
      rw [e, Real.mul_rpow (by positivity) (by positivity), ← hcc,
        ← Real.rpow_mul (by positivity)] at h3
      refine le_trans ?_ h3
      calc MM * L ≤ cc * C₁ ^ (δ * ε) * L := by gcongr
        _ = cc * (C₁ ^ (δ * ε) * L) := by ring
        _ ≤ _ := by gcongr
    have hk : ‖normalizedKernel K (p n) z‖ * Real.exp (-(L * φ z)) ≤ C₂ * Real.exp (-D ^ ε) := by
      have h2 := hup _ _ hφL hdL K hK (p n) z
      refine (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)).trans_eq ?_
      rw [← hD, Real.exp_neg (L * φ z)]
      field_simp
    have hexp : Real.exp (-D ^ ε) ≤ Real.exp (-(MM * L / 2)) * Real.exp (-(1 / 2 * D ^ ε)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith
    have hpd : ‖p n‖ ≤ 2 * dist (p n) z := by rw [dist_comm]; linarith
    rw [Real.rpow_one, phiDist_comm, ← hD]
    calc L * ‖p n‖ / ρ₀ * ‖normalizedKernel K (p n) z‖ * Real.exp (-(L * φ z))
        = L / ρ₀ * ‖p n‖ * (‖normalizedKernel K (p n) z‖ * Real.exp (-(L * φ z))) := by ring
      _ ≤ L / ρ₀ * (2 * dist (p n) z) *
            (C₂ * (Real.exp (-(MM * L / 2)) * Real.exp (-(1 / 2 * D ^ ε)))) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpd (by positivity))
            (hk.trans (mul_le_mul_of_nonneg_left hexp hC₂.le)) (by positivity) (by positivity)
      _ = _ := by rw [hE]; ring
  have hsum' := hsum _ hμL ℕ p hp z
  rw [Real.rpow_one] at hsum'
  refine (tsum_le_tsum (g := fun n ↦ ENNReal.ofReal E *
    ENNReal.ofReal (dist (p n) z ^ (1 : ℝ) *
      Real.exp (-(1 / 2 * phiDist (scaled L μ) (p n) z ^ ε)))) fun n ↦ ?_).trans ?_
  · split_ifs with h
    · exact zero_le
    · dsimp only
      rw [← ENNReal.ofReal_mul hE0]
      exact ENNReal.ofReal_le_ofReal (hterm n (not_lt.1 h))
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul_right hsum' _).trans ?_
  rw [← ENNReal.ofReal_mul hE0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : E * (C₇ * ρz) ≤ KK * (L * L ^ γ') * Real.exp (-(MM * L / 2)) := by
    have h2 : E * (C₇ * ρz) = 2 * C₂ * C₇ * L * (ρz / ρ₀) * Real.exp (-(MM * L / 2)) := by
      rw [hE]; ring
    rw [h2, hKK]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    exact (mul_le_mul_of_nonneg_left hratio (by positivity)).trans_eq (by ring)
  refine h1.trans ?_
  have h3 : KK ≤ Real.exp (KK * L) :=
    (le_mul_of_one_le_right hKK0.le hL).trans (by linarith [Real.add_one_le_exp (KK * L)])
  have h4 : L * L ^ γ' ≤ Real.exp ((1 + γ') * L) := by
    have h5 : L * L ^ γ' = L ^ (1 + γ') := by rw [Real.rpow_add hL0, Real.rpow_one]
    rw [h5, Real.rpow_def_of_pos hL0, Real.exp_le_exp, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) (by positivity)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul h3 h4 (by positivity) (Real.exp_nonneg _))
    (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, hMM]
  have h6 := mul_le_mul_of_nonneg_right (le_abs_self C₀) hL0.le
  linear_combination h6

/-- If the kernel of `F²_φ` is small outside `D^{R'}(0)` (for the measure `ν`), then the normalized
kernels at the points far from the origin are small at `z`. -/
private theorem norm_normalizedKernel_le_of_tail {φ : ℂ → ℝ} {μ ν : Measure ℂ} {C₄ C₅ D₀ L R' : ℝ}
    {K : ℂ → ℂ → ℂ} {z w : ℂ} (hC₄ : 1 ≤ C₄) (hC₅ : 0 < C₅)
    (hdiag : ∀ u : ℕ → ℂ → ℂ, IsFockExpansion (fun z ↦ L * φ z) μ u 1 → ∀ x,
      (Summable fun n ↦ ‖u n x‖ ^ 2) ∧
        C₄⁻¹ * Real.exp (2 * (L * φ x)) ≤ (covKernel u x x).re ∧
          (covKernel u x x).re ≤ C₄ * Real.exp (2 * (L * φ x)))
    (hsub : ∀ (f : ℂ → ℂ) (x : ℂ), DifferentiableOn ℂ f (rhoBall μ x (1 / 4)) →
      ENNReal.ofReal (‖f x‖ * Real.exp (-(L * φ x))) ^ (2 : ℝ) ≤
        ENNReal.ofReal C₅ * ∫⁻ ζ in rhoBall μ x (1 / 4),
          ENNReal.ofReal (‖f ζ‖ * Real.exp (-(L * φ ζ))) ^ (2 : ℝ) ∂sigmaMeasure μ)
    (hφL : IsDoublingWeight (fun z ↦ L * φ z) μ) (hKL : IsFockKernel (fun z ↦ L * φ z) μ K)
    (hρL1 : massRadius μ 0 ≤ 1) (hw1 : 1 ≤ ‖w‖) (hwR : 2 * (R' * massRadius ν 0) ≤ ‖w‖)
    (htail : ENNReal.ofReal (Real.exp (-2 * (L * φ z))) *
      ∫⁻ ζ in (rhoBall ν 0 R')ᶜ, ENNReal.ofReal (‖K z ζ‖ ^ 2 * Real.exp (-2 * (L * φ ζ)))
        ∂sigmaMeasure μ ≤ ENNReal.ofReal (Real.exp (-((2 * D₀ + 4) * L)))) :
    ‖normalizedKernel K w z‖ * Real.exp (-(L * φ z)) ≤
      √(C₄ * C₅) * Real.exp (-((D₀ + 2) * L)) := by
  obtain ⟨e, he⟩ := exists_isFockBasis' hφL
  have hcov := he.covKernel_eq hφL hKL
  obtain ⟨-, hlow, -⟩ := hdiag e (he.isFockExpansion hφL) w
  rw [hcov] at hlow
  have h00 : ‖K w w‖ = (K w w).re := by
    rw [hKL.self_eq w, ofReal_re, Complex.norm_real, Real.norm_of_nonneg (fockNormSq_nonneg ..)]
  have hdisc : rhoBall μ w (1 / 4) ⊆ (rhoBall ν 0 R')ᶜ := by
    intro ζ hζ hζ'
    rw [rhoBall, mem_ball] at hζ
    rw [rhoBall, mem_ball, dist_zero_right] at hζ'
    have h6 : massRadius μ w ≤ massRadius μ 0 + dist w 0 :=
      massRadius_le_add_dist _ _ _
    rw [dist_zero_right] at h6
    have h7 := norm_sub_norm_le w ζ
    rw [← dist_eq_norm, dist_comm] at h7
    linarith
  have hmv := hsub (fun ζ ↦ K ζ z) w
    (hKL.memFockSpace z).1.differentiableOn
  have hsym : ∀ x y, ‖K x y‖ = ‖K y x‖ := fun x y ↦ by
    rw [← hKL.conj_symm x y, RCLike.norm_conj]
  have hsq : ∀ x y : ℝ, 0 ≤ x →
      ENNReal.ofReal (x * Real.exp y) ^ (2 : ℝ) =
        ENNReal.ofReal (x ^ 2 * Real.exp (2 * y)) := by
    intro x y hx
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, Real.rpow_two, mul_pow,
      ← Real.exp_natCast_mul, Nat.cast_ofNat]
  have hint : ∫⁻ ζ in rhoBall μ w (1 / 4),
      ENNReal.ofReal (‖K ζ z‖ * Real.exp (-(L * φ ζ))) ^ (2 : ℝ) ∂sigmaMeasure μ ≤
      ∫⁻ ζ in (rhoBall ν 0 R')ᶜ, ENNReal.ofReal (‖K z ζ‖ ^ 2 * Real.exp (-2 * (L * φ ζ)))
        ∂sigmaMeasure μ := by
    refine (lintegral_mono_set hdisc).trans (lintegral_mono fun ζ ↦ ?_)
    rw [hsq _ _ (norm_nonneg _), hsym, mul_neg, neg_mul]
  have htot : ENNReal.ofReal ((‖K w z‖ * Real.exp (-(L * φ w))) ^ 2 *
      Real.exp (-2 * (L * φ z))) ≤
      ENNReal.ofReal (C₅ * Real.exp (-((2 * D₀ + 4) * L))) := by
    have h6 := htail
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity),
      ← ENNReal.rpow_two, ENNReal.ofReal_mul (hC₅.le), mul_comm]
    refine (mul_le_mul_right (hmv.trans (mul_le_mul_right hint _)) _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_right h6 _
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity), hsym] at htot
  have h8 : 0 < (K w w).re := lt_of_lt_of_le (mul_pos (inv_pos.2 (by linarith))
    (Real.exp_pos _)) hlow
  have hinv : (K w w).re⁻¹ ≤ C₄ * Real.exp (-(2 * (L * φ w))) := by
    have := inv_anti₀ (mul_pos (inv_pos.2 (by linarith)) (Real.exp_pos _)) hlow
    rwa [mul_inv, inv_inv, ← Real.exp_neg] at this
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have hlhs : (‖normalizedKernel K w z‖ * Real.exp (-(L * φ z))) ^ 2 =
      ‖K z w‖ ^ 2 * (K w w).re⁻¹ * Real.exp (-2 * (L * φ z)) := by
    rw [normalizedKernel, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), h00, mul_pow, div_pow, Real.sq_sqrt h8.le,
      ← Real.exp_natCast_mul, div_eq_mul_inv, Nat.cast_ofNat, mul_neg, neg_mul]
  rw [hlhs, mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv (sq_nonneg _))
    (Real.exp_nonneg _)).trans ?_
  have h9 : Real.exp (-(2 * (L * φ w))) = Real.exp (-(L * φ w)) ^ 2 := by
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat, mul_neg]
  have h10 : ((2 : ℕ) : ℝ) * -((D₀ + 2) * L) = -((2 * D₀ + 4) * L) := by push_cast; ring
  rw [h9, h10]
  calc ‖K z w‖ ^ 2 * (C₄ * Real.exp (-(L * φ w)) ^ 2) * Real.exp (-2 * (L * φ z))
      = C₄ * ((‖K z w‖ * Real.exp (-(L * φ w))) ^ 2 * Real.exp (-2 * (L * φ z))) := by ring
    _ ≤ C₄ * (C₅ * Real.exp (-((2 * D₀ + 4) * L))) := by
        exact mul_le_mul_of_nonneg_left htot (by linarith)
    _ = _ := by ring

/-- The same with fast decay: a disc of fixed radius is enough. -/
theorem tsum_far_le_of_hasFastDecay {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℝ → ℂ → ℂ → ℂ} (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * φ z) (scaled L μ) (K L))
    (hfast : HasFastDecay φ μ K) (N : ℕ) (R C₀ : ℝ) : ∃ C₁ L₀ : ℝ, 0 < C₁ ∧ 1 ≤ L₀ ∧
    ∀ L : ℝ, L₀ ≤ L → ∀ p : ℕ → ℂ, HasBoundedCount (scaled L μ) p N →
      ∀ z ∈ closedBall (0 : ℂ) R,
      ∑' n, (if ‖p n‖ < C₁ then 0 else
        ENNReal.ofReal (L * ‖p n‖ / massRadius (scaled L μ) 0 *
          ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z)))) ≤
        ENNReal.ofReal (Real.exp (-(C₀ * L))) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨β, hβ, hfar⟩ := tsum_far_le Cd
  obtain ⟨C₄, hC₄, hdiag⟩ := covKernel_self_bounds Cd 1
  obtain ⟨C₅, hC₅, hsub⟩ := lemma19a_pow Cd (1 / 4) (by norm_num) 2 one_le_two
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨Cc, hCc, hcount⟩ := encard_mem_ball_le Cd N
  obtain ⟨q, -, hball⟩ := measure_ball_rpow_le Cd
  have hμ := hφ.isDoublingMeasure hd
  set D₀ : ℝ := max C₀ 0
  have hD₀0 : 0 ≤ D₀ := le_max_right _ _
  obtain ⟨C₁', L₁, hC₁', hL₁, hbig⟩ := hfar φ μ hφ hd N R (D₀ + 1)
  obtain ⟨C₃, hC₃, hrad⟩ := hrad μ hμ 0
  have hρ := hμ.massRadius_pos 0
  set r : ℝ := |R| / massRadius μ 0 + 1 with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨R', L₂, -, -, hfast'⟩ := hfast (2 * D₀ + 4) r (by linarith) hr0 0
  set C₁ : ℝ := max 1 (2 * (R' * massRadius μ 0))
  obtain ⟨A, hA, hmass⟩ := hball μ hμ β hβ C₁'
  set W : ℝ := Cc * A * C₁' * C₃ * √(C₄ * C₅) with hW
  have : 0 ≤ W := by positivity
  set ex : ℝ := 2 + q * β + β + γ' with hex
  -- the thresholds
  have hT : ∀ᶠ L : ℝ in atTop, L₁ ≤ L ∧ L₂ ≤ L ∧ C₃ * L ^ (-γ) ≤ min 1 C₁' ∧
      W * (L ^ ex * Real.exp (-(1 * L))) ≤ 1 ∧ 1 ≤ L := by
    refine (eventually_ge_atTop _).and (.and (eventually_ge_atTop _) (.and ?_
      (.and ?_ (eventually_ge_atTop _))))
    · have h := (tendsto_rpow_neg_atTop hγ).const_mul C₃
      rw [mul_zero] at h
      exact (h.eventually_lt_const (lt_min one_pos hC₁')).mono fun _ h ↦ h.le
    · have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ex 1 one_pos).const_mul W
      simp only [neg_mul, mul_zero] at h
      exact (h.eventually_lt_const one_pos).mono fun _ h ↦ h.le
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hT
  refine ⟨C₁, max L₀ 1, lt_of_lt_of_le one_pos (le_max_left _ _), le_max_right _ _,
    fun L hL p hp z hz ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hL₀ L ((le_max_left _ _).trans hL)
  have hL0 : 0 < L := by linarith
  have hφL := hφ.scaled hL0
  have hdL := hd.scaled L
  have hμL := hφL.isDoublingMeasure hdL
  have hKL := hK L hL0
  set ρL := massRadius (scaled L μ) 0
  have hρL : 0 < ρL := hμL.massRadius_pos 0
  have h0' := hrad L h5 0 (by simp)
  have hρLle : ρL ≤ min 1 C₁' := h0'.2.trans h3
  have hρL1 : ρL ≤ 1 := hρLle.trans (min_le_left _ _)
  have hLβ : 1 ≤ L ^ β := Real.one_le_rpow h5 hβ
  have hzr : z ∈ rhoBall μ 0 r := by
    rw [rhoBall, mem_ball]
    have h6 : r * massRadius μ 0 = |R| + massRadius μ 0 := by rw [hr]; field_simp
    have h7 := (mem_closedBall.1 hz).trans (le_abs_self R)
    linarith
  -- the terms at moderate distance
  set τ : ℝ := √(C₄ * C₅) * Real.exp (-((D₀ + 2) * L)) with hτ
  have hmid : ∀ n, C₁ ≤ ‖p n‖ →
      ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z)) ≤ τ := fun n hn ↦
    norm_normalizedKernel_le_of_tail hC₄ hC₅ (hdiag _ _ hφL hdL) (hsub _ _ hφL hdL) hφL hKL
      hρL1 ((le_max_left _ _).trans hn) ((le_max_right _ _).trans hn) (hfast' L h2 z hzr)
  -- the sum over them
  have hR₁ : ρL ≤ C₁' * L ^ β :=
    (hρLle.trans (min_le_right _ _)).trans (le_mul_of_one_le_right hC₁'.le hLβ)
  obtain ⟨hfin, hcard⟩ := hcount _ hμL ℕ p hp 0 _ hR₁
  set V : ℝ := L * (C₁' * L ^ β) * (C₃ * L ^ γ') * τ with hV
  have hV0 : 0 ≤ V := by positivity
  set F := hfin.toFinset with hF
  have hFcard : (F.card : ℝ) ≤ Cc * (L * (A * L ^ (q * β))) := by
    rw [hF, ← ncard_eq_toFinset_card _ hfin]
    refine hcard.trans (mul_le_mul_of_nonneg_left ?_ hCc.le)
    rw [scaled_real hL0.le]
    exact mul_le_mul_of_nonneg_left (hmass L h5) hL0.le
  have hterm : ∀ n, C₁ ≤ ‖p n‖ → ‖p n‖ < C₁' * L ^ β →
      L * ‖p n‖ / ρL * ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z)) ≤ V := by
    intro n hn hn'
    have h6 : ρL⁻¹ ≤ C₃ * L ^ γ' := by
      have h7 : C₃⁻¹ * L ^ (-γ') ≤ ρL := h0'.1
      have h8 := inv_anti₀ (mul_pos (inv_pos.2 hC₃) (Real.rpow_pos_of_pos hL0 _)) h7
      rwa [mul_inv, inv_inv, Real.rpow_neg hL0.le, inv_inv] at h8
    calc L * ‖p n‖ / ρL * ‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z))
        = L * ‖p n‖ * ρL⁻¹ *
            (‖normalizedKernel (K L) (p n) z‖ * Real.exp (-(L * φ z))) := by ring
      _ ≤ L * (C₁' * L ^ β) * (C₃ * L ^ γ') * τ := by
          gcongr
          exact hmid n hn
  have hsplit : ∀ n, (if ‖p n‖ < C₁ then 0 else
        ENNReal.ofReal (L * ‖p n‖ / ρL * ‖normalizedKernel (K L) (p n) z‖ *
          Real.exp (-(L * φ z)))) ≤
      (if ‖p n‖ < C₁' * L ^ β then 0 else
        ENNReal.ofReal (L * ‖p n‖ / ρL * ‖normalizedKernel (K L) (p n) z‖ *
          Real.exp (-(L * φ z)))) +
      {n | p n ∈ ball 0 (C₁' * L ^ β)}.indicator (fun _ ↦ ENNReal.ofReal V) n := by
    intro n
    split_ifs with g1 g2 g2
    · exact zero_le
    · exact zero_le
    · rw [zero_add, indicator_of_mem (show n ∈ {n | p n ∈ ball 0 (C₁' * L ^ β)} from
        mem_ball_zero_iff.2 g2)]
      exact ENNReal.ofReal_le_ofReal (hterm n (not_lt.1 g1) g2)
    · exact le_self_add
  refine (tsum_le_tsum hsplit).trans ?_
  rw [tsum_add, tsum_eq_sum (s := F)
      (f := {n | p n ∈ ball 0 (C₁' * L ^ β)}.indicator fun _ ↦ ENNReal.ofReal V)
      fun n hn ↦ indicator_of_notMem (by simpa [hF] using hn) _,
    Finset.sum_congr rfl fun n hn ↦ indicator_of_mem (hfin.mem_toFinset.1 hn) _,
    Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine (add_le_add_left (hbig L h1 p (K L) hp hKL z hz) _).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hmidsum : (F.card : ℝ) * V ≤ Real.exp (-((D₀ + 1) * L)) := by
    have h6 : (F.card : ℝ) * V ≤ Cc * (L * (A * L ^ (q * β))) * V :=
      mul_le_mul_of_nonneg_right hFcard hV0
    have h7 : L ^ ex = L * L * L ^ (q * β) * L ^ β * L ^ γ' := by
      rw [hex, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_two, sq]
    have h8 : Cc * (L * (A * L ^ (q * β))) * V =
        W * (L ^ ex * Real.exp (-(1 * L))) * Real.exp (-((D₀ + 1) * L)) := by
      have h9 : Real.exp (-((D₀ + 2) * L)) =
          Real.exp (-(1 * L)) * Real.exp (-((D₀ + 1) * L)) := by
        rw [← Real.exp_add]; ring_nf
      rw [hV, hτ, hW, h7, h9]
      ring
    exact h6.trans (h8.trans_le (mul_le_of_le_one_left (Real.exp_nonneg _) h4))
  have h10 : Real.exp (-L) ≤ 1 / 2 := by
    have := Real.exp_one_gt_d9
    have h11 : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.2 h5
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have h12 : Real.exp (-((D₀ + 1) * L)) = Real.exp (-(D₀ * L)) * Real.exp (-L) := by
    rw [← Real.exp_add]; ring_nf
  have h13 : Real.exp (-(D₀ * L)) ≤ Real.exp (-(C₀ * L)) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_left _ _) hL0.le))
  refine le_trans ?_ h13
  have h14 := mul_le_mul_of_nonneg_left h10 (Real.exp_nonneg (-(D₀ * L)))
  linarith

/-! ### The lower bounds of Theorem 1.9 -/

/-- The assembly of the proof of Theorem 1.9: a threshold `T` for the points of the frame beyond
which the two estimates hold gives a lower bound for the hole probability, with exponent the number
`n` of points within distance `T` of the origin. -/
private theorem exists_le_measure_hole (Cd : ℝ≥0) (Cs : ℝ) : ∃ N : ℕ, ∃ B : ℝ,
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (R : ℝ) (U : Set ℂ), U ⊆ closedBall 0 R →
    ∃ c C₀ C₂ M L₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < C₂ ∧ 1 ≤ M ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∃ (K : ℂ → ℂ → ℂ) (p : ℕ → ℂ), IsFockKernel (fun z ↦ L * φ z) (scaled L μ) K ∧
      HasBoundedCount (scaled L μ) p N ∧
      ∀ T : ℝ, massRadius (scaled L μ) 0 ≤ T →
      (∀ z ∈ closedBall (0 : ℂ) R, ∑' n, (if ‖p n‖ < T then 0 else
        ENNReal.ofReal (L * ‖p n‖ / massRadius (scaled L μ) 0 * ‖normalizedKernel K (p n) z‖ *
          Real.exp (-(L * φ z)))) ≤ ENNReal.ofReal (Real.exp (-((C₀ + 1) * L)))) →
      (∀ b : ℕ → ℂ, (∀ n, ‖b n‖ ≤ B) → ∑' n, (if ‖p n‖ < T then 0 else
        P {ω | L * ‖p n‖ / massRadius (scaled L μ) 0 < ‖a n ω - b n‖}) ≤ 1 / 2) →
      ∃ n : ℕ, (n : ℝ) ≤ C₂ * (scaled L μ).real (ball 0 T) ∧
        ENNReal.ofReal (1 / 2 * (c * (Real.exp (-(C₀ * L)) / (4 * M)) ^ 2 / (n + 1)) ^ n) ≤
          P {ω | zeroMeasure (gaf u a ω) U = 0} := by
  obtain ⟨B, hB, hexp⟩ := IsFockFrame.isFockExpansion Cd Cs
  obtain ⟨C, c, ε, hest⟩ := IsFockSystem.hasKernelEstimates Cd Cs
  obtain ⟨N, hN⟩ := IsSamplingWith.hasBoundedCount Cd Cs
  refine ⟨N, √B, fun φ μ hφ hd R U hR ↦ ?_⟩
  obtain ⟨C₀, La, hC₀, hLa, hh⟩ := exists_nonvanishing hφ R
  obtain ⟨c₀, hc₀, -, hmain⟩ := le_measure_forall_ne_zero.{v} (√B)
  obtain ⟨C₂, hC₂, hcount⟩ := encard_mem_ball_le Cd N
  refine ⟨c₀, C₀, C₂, max 1 (√C), La, hc₀, hC₀, hC₂, le_max_left _ _, hLa,
    fun L hL u hu Ω _ P a ha ↦ ?_⟩
  have h5 : 1 ≤ L := hLa.trans hL
  have hL0 : 0 < L := by linarith
  have hφL := hφ.scaled hL0
  have hdL := hd.scaled L
  have hK := hest _ _ hφL hdL u (Or.inr hu)
  obtain ⟨h, hh1, hh2, hh3⟩ := hh L hL
  obtain ⟨b, hb1, hb2, hb3⟩ := (hexp _ _ hφL hdL u hu).exists_expansion h hh1
  obtain ⟨K, p, hKer, hp, hup⟩ := hu
  have hbc := hN _ _ hφL hdL p hp
  refine ⟨K, p, hKer, hbc, fun T hT hf hprob ↦ ?_⟩
  obtain ⟨hfin, hcard⟩ := hcount _ (hφL.isDoublingMeasure hdL) ℕ p hbc 0 T hT
  have hS : ∀ n, n ∈ hfin.toFinset ↔ ‖p n‖ < T := by
    intro n; simp
  refine ⟨hfin.toFinset.card, by rwa [← ncard_eq_toFinset_card _ hfin], ?_⟩
  have hB' : ∀ n, ‖b n‖ ≤ √B := fun n ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    refine (hb1.le_tsum n fun _ _ ↦ by positivity).trans (hb2.trans ?_)
    exact mul_le_of_le_one_right (by linarith) hh2
  have hsys := hK.isGAFSystem hφL
  refine (hmain u hsys Ω P a ha U (fun z ↦ Real.exp (-(L * φ z))) b
    (fun n ↦ L * ‖p n‖ / massRadius (scaled L μ) 0) hfin.toFinset (Real.exp (-(C₀ * L)))
    (max 1 (√C)) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by nlinarith)) (le_max_left _ _)
    (fun _ _ ↦ Real.exp_pos _) hB' (fun n ↦ ?_) (fun z _ ↦ ⟨hK.summable z, ?_⟩)
    (fun z hz ↦ ⟨(hb3 z).summable, ?_⟩) (fun z hz ↦ ?_) ?_).trans ?_
  · have := (hφL.isDoublingMeasure hdL).massRadius_pos 0
    positivity
  · have e1 := hK.diag_le z
    rw [covKernel_self, ofReal_re] at e1
    have hC0 : (0 : ℝ) ≤ C := by linarith [hK.one_le]
    calc _ ≤ C * Real.exp (2 * (L * φ z)) * Real.exp (-(L * φ z)) ^ 2 := by gcongr
      _ = C := by
        rw [← Real.exp_natCast_mul, mul_assoc, ← Real.exp_add]
        rw [show 2 * (L * φ z) + ((2 : ℕ) : ℝ) * -(L * φ z) = 0 by push_cast; ring,
          Real.exp_zero, mul_one]
      _ = √C ^ 2 := (Real.sq_sqrt hC0).symm
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · rw [(hb3 z).tsum_eq]
    calc Real.exp (-(C₀ * L)) = Real.exp (L * φ z - C₀ * L) * Real.exp (-(L * φ z)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr; exact hh3 z (hR hz)
  · simp only [hS, hup]
    refine (hf z (hR hz)).trans (ENNReal.ofReal_le_ofReal ?_)
    have e2 : Real.exp (-L) ≤ 1 / 2 := by
      have := Real.exp_one_gt_d9
      have h6 : Real.exp 1 ≤ Real.exp L := Real.exp_le_exp.2 h5
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    rw [show -((C₀ + 1) * L) = -(C₀ * L) + -L by ring, Real.exp_add]
    exact (mul_le_mul_of_nonneg_left e2 (Real.exp_nonneg _)).trans_eq (by ring)
  · simp only [hS]
    exact hprob b hB'
  · refine measure_mono_ae ?_
    have hpos : 0 < (covKernel u 0 0).re :=
      lt_of_lt_of_le (mul_pos (inv_pos.2 (by linarith [hK.one_le])) (Real.exp_pos _))
        (hK.le_diag 0)
    filter_upwards [ae_differentiable_gaf hsys ha, ae_gaf_ne_zero hsys ha hpos] with ω o1 o2 o3
    have hne : gaf u a ω ≠ 0 := fun h0 ↦ o2 (by simp [h0])
    have h0 : zeroMeasure (gaf u a ω) (toMeasurable volume U ∩ closedBall 0 R ∩
        {z | gaf u a ω z ≠ 0}) = 0 :=
      (zeroMeasure_eq_zero_iff o1 hne (((measurableSet_toMeasurable _ _).inter
        measurableSet_closedBall).inter
        (o1.continuous.measurable (measurableSet_singleton 0).compl))).2 fun z hz ↦ hz.2
    refine measure_mono_null (fun z hz ↦ ?_) h0
    exact ⟨⟨subset_toMeasurable _ _ hz, hR hz⟩, o3 z hz⟩

/-- The final numerical estimate of the proof of Theorem 1.9. -/
private theorem exists_exp_le_half_mul_pow {c C₀ M K e : ℝ} (hc : 0 < c) (hC₀ : 0 ≤ C₀)
    (hM : 1 ≤ M) (hK : 0 ≤ K) (he : 0 ≤ e) : ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ n : ℕ,
      (n : ℝ) ≤ K * L ^ e →
        Real.exp (-(C * L ^ (e + 1))) ≤
          1 / 2 * (c * (Real.exp (-(C₀ * L)) / (4 * M)) ^ 2 / (n + 1)) ^ n := by
  have h4M : 0 ≤ Real.log (4 * M) := Real.log_nonneg (by linarith)
  have hK1 : 0 ≤ Real.log (K + 1) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  set E : ℝ := |Real.log c| + 2 * C₀ + 2 * Real.log (4 * M) + Real.log (K + 1) + e with hE
  have : 0 ≤ E := by positivity
  refine ⟨Real.log 2 + K * E + 1, by positivity, fun L hL n hn ↦ ?_⟩
  have hL0 : 0 < L := by linarith
  have hLe : 1 ≤ L ^ e := Real.one_le_rpow hL he
  have hn1 : (0 : ℝ) < n + 1 := by positivity
  set X : ℝ := Real.log c - 2 * (C₀ * L) - 2 * Real.log (4 * M) - Real.log (n + 1) with hX
  have hbase : c * (Real.exp (-(C₀ * L)) / (4 * M)) ^ 2 / (n + 1) = Real.exp X := by
    have h4 : (0 : ℝ) < 4 * M := by linarith
    rw [hX, Real.exp_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hc, Real.exp_log hn1,
      show 2 * Real.log (4 * M) = ((2 : ℕ) : ℝ) * Real.log (4 * M) by norm_num,
      Real.exp_natCast_mul, Real.exp_log h4,
      show 2 * (C₀ * L) = ((2 : ℕ) : ℝ) * (C₀ * L) by norm_num, Real.exp_natCast_mul,
      Real.exp_neg, div_pow, inv_pow]
    have : Real.exp (C₀ * L) ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have hhalf : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
    rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [hbase, hhalf, ← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
  have hlog : Real.log (n + 1) ≤ Real.log (K + 1) + e * L := by
    have h3 : (n : ℝ) + 1 ≤ (K + 1) * L ^ e := by linarith
    refine (Real.log_le_log hn1 h3).trans ?_
    rw [Real.log_mul (by linarith) (by positivity), Real.log_rpow hL0]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) he)
  have hXle : -(E * L) ≤ X := by
    have h3 := mul_le_mul_of_nonneg_left hL
      (show 0 ≤ |Real.log c| + 2 * Real.log (4 * M) + Real.log (K + 1) by positivity)
    have h6 := neg_abs_le (Real.log c)
    rw [hX, hE]
    linear_combination h3 + h6 + hlog
  have hnX : -(K * E * L ^ (e + 1)) ≤ n * X := by
    have h3 : (n : ℝ) * (E * L) ≤ K * L ^ e * (E * L) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    have h6 := mul_le_mul_of_nonneg_left hXle (Nat.cast_nonneg (α := ℝ) n)
    rw [Real.rpow_add hL0, Real.rpow_one]
    linear_combination h3 + h6
  have h1 : 1 ≤ L ^ (e + 1) := Real.one_le_rpow hL (by linarith)
  have h7 := mul_le_mul_of_nonneg_left h1 h2
  linear_combination h7 + hnX + h1

/-- **Theorem 1.9 (a)**, lower bound: the exponent `τ` depends only on the doubling constant. -/
theorem exists_exp_neg_rpow_le_measure_hole (Cd : ℝ≥0) : ∃ τ : ℝ, 2 ≤ τ ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (Cs : ℝ) (U : Set ℂ), Bornology.IsBounded U →
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      ENNReal.ofReal (Real.exp (-(C * L ^ τ))) ≤ P {ω | zeroMeasure (gaf u a ω) U = 0} := by
  obtain ⟨β, hβ, hfar⟩ := tsum_far_le Cd
  obtain ⟨q, hq, hball⟩ := measure_ball_rpow_le Cd
  have hqβ : 0 ≤ q * β := by positivity
  refine ⟨1 + q * β + 1, by linarith, fun φ μ hφ hd Cs U hU ↦ ?_⟩
  obtain ⟨R, hR⟩ := hU.subset_closedBall 0
  obtain ⟨N, B, hasm⟩ := exists_le_measure_hole.{v} Cd Cs
  obtain ⟨c, C₀, C₂, M, La, hc, hC₀, hC₂, hM, hLa, hasm⟩ := hasm φ μ hφ hd R U hR
  obtain ⟨C₁, Lb, hC₁, -, hf⟩ := hfar φ μ hφ hd N R (C₀ + 1)
  obtain ⟨Lc, -, hm⟩ := tsum_measure_far_le.{v} hφ N B hC₁
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨C₃, -, hrad⟩ := hrad μ hμ 0
  -- a threshold after which `ρ_L(0) ≤ C₁`
  obtain ⟨Ld, hLd⟩ : ∃ Ld : ℝ, ∀ L ≥ Ld, C₃ * L ^ (-γ) ≤ C₁ := by
    have h := (tendsto_rpow_neg_atTop hγ).const_mul C₃
    rw [mul_zero] at h
    exact eventually_atTop.1 ((h.eventually_lt_const hC₁).mono fun _ h ↦ h.le)
  obtain ⟨A, hA, hmass⟩ := hball μ hμ β hβ C₁
  obtain ⟨C, hC, hnum⟩ := exists_exp_le_half_mul_pow (K := C₂ * A) (e := 1 + q * β) hc hC₀.le hM
    (by positivity) (by positivity)
  refine ⟨C, max (max La Lb) (max Lc (max Ld 1)), hC,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))), fun L hL u hu Ω _ P a ha ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hL
  have hL0 : 0 < L := by linarith
  obtain ⟨K, p, hK, hp, hfin⟩ := hasm L h1 u hu Ω P a ha
  have hLβ : 1 ≤ L ^ β := Real.one_le_rpow h5 hβ
  have hC₁L : C₁ ≤ C₁ * L ^ β := le_mul_of_one_le_right hC₁.le hLβ
  have hr : massRadius (scaled L μ) 0 ≤ C₁ * L ^ β :=
    ((hrad L h5 0 (by simp)).2.trans (hLd L h4)).trans hC₁L
  obtain ⟨n, hn, hP⟩ := hfin (C₁ * L ^ β) hr (hf L h2 p K hp hK) fun b hb ↦ by
    refine (tsum_le_tsum fun n ↦ ?_).trans (hm L h3 p hp Ω P a ha b hb)
    split_ifs with g1 g2 g2
    · exact le_rfl
    · exact zero_le
    · exact absurd (g2.trans_le hC₁L) g1
    · exact le_rfl
  refine le_trans (ENNReal.ofReal_le_ofReal (hnum L h5 n ?_)) hP
  refine hn.trans ?_
  rw [scaled_real hL0.le, Real.rpow_add hL0, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmass L h5) hL0.le) hC₂.le).trans_eq
    (by ring)

/-- **Theorem 1.9 (b)**, lower bound: if the reproducing kernels have fast `L²` off-diagonal decay,
then the exponent is `2`. -/
theorem exists_exp_neg_sq_le_measure_hole {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℝ → ℂ → ℂ → ℂ} (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * φ z) (scaled L μ) (K L))
    (hfast : HasFastDecay φ μ K) (Cs : ℝ) {U : Set ℂ} (hUb : Bornology.IsBounded U) :
    ∃ C L₀ : ℝ, 0 < C ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame (fun z ↦ L * φ z) (scaled L μ) u Cs →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
      ENNReal.ofReal (Real.exp (-(C * L ^ 2))) ≤ P {ω | zeroMeasure (gaf u a ω) U = 0} := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨R, hR⟩ := hUb.subset_closedBall 0
  obtain ⟨N, B, hasm⟩ := exists_le_measure_hole.{v} Cd Cs
  obtain ⟨c, C₀, C₂, M, La, hc, hC₀, hC₂, hM, hLa, hasm⟩ := hasm φ μ hφ hd R U hR
  obtain ⟨C₁, Lb, hC₁, -, hf⟩ := tsum_far_le_of_hasFastDecay hφ hK hfast N R (C₀ + 1)
  obtain ⟨Lc, -, hm⟩ := tsum_measure_far_le.{v} hφ N B hC₁
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨C₃, -, hrad⟩ := hrad μ hμ 0
  obtain ⟨Ld, hLd⟩ : ∃ Ld : ℝ, ∀ L ≥ Ld, C₃ * L ^ (-γ) ≤ C₁ := by
    have h := (tendsto_rpow_neg_atTop hγ).const_mul C₃
    rw [mul_zero] at h
    exact eventually_atTop.1 ((h.eventually_lt_const hC₁).mono fun _ h ↦ h.le)
  obtain ⟨C, hC, hnum⟩ := exists_exp_le_half_mul_pow (K := C₂ * μ.real (ball 0 C₁)) (e := 1) hc
    hC₀.le hM (mul_nonneg hC₂.le measureReal_nonneg) zero_le_one
  refine ⟨C, max (max La Lb) (max Lc (max Ld 1)), hC,
    lt_of_lt_of_le one_pos ((le_max_right _ _).trans ((le_max_right _ _).trans
      (le_max_right _ _))), fun L hL u hu Ω _ P a ha ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨h1, h2⟩, h3, h4, h5⟩ := hL
  have hL0 : 0 < L := by linarith
  obtain ⟨K', p, hK', hp, hfin⟩ := hasm L h1 u hu Ω P a ha
  have hKK : K' = K L :=
    (existsUnique_isFockKernel' (hφ.scaled hL0)).unique hK' (hK L hL0)
  have hr : massRadius (scaled L μ) 0 ≤ C₁ := (hrad L h5 0 (by simp)).2.trans (hLd L h4)
  obtain ⟨n, hn, hP⟩ := hfin C₁ hr (hKK ▸ hf L h2 p hp) (hm L h3 p hp Ω P a ha)
  have h6 : L ^ 2 = L ^ ((1 : ℝ) + 1) := by rw [one_add_one_eq_two, Real.rpow_two]
  rw [h6]
  refine le_trans (ENNReal.ofReal_le_ofReal (hnum L h5 n ?_)) hP
  refine hn.trans_eq ?_
  rw [scaled_real hL0.le, Real.rpow_one]
  ring

end RandomZeros
