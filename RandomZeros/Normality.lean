/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT
public import RandomZeros.VarianceLower

/-!
# Asymptotic normality for locally flat measures

Theorem 1.7 of the paper, for any system with `HasKernelEstimates`.

The condition (4.1) is obtained by splitting the quadratic form of `|θ|²` into a diagonal term,
of size `1/L`, and a difference term, of size `1/L²`.  The central limit theorem for the integrals
of `log |f̂|` (`RandomZeros/CLT.lean`) is then applied, and the linear statistics of the zeros
differ from these integrals by constants.

## Implementation notes

The proofs follow the written ones.  In the application of the central limit theorem `T = ℂ` and
`ν` is the Lebesgue measure on the support of `Δψ`; the bound `∫ |θ(t, s)| dν(s) ≤ B / L` holds for
every `t`, and for `L < 1` it follows from `|θ| ≤ 1`.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- **Estimate (2.8).**  If `μ` is locally flat, then `ρ_L ≃ L^{-1/2} ρ` for `L ≥ 1`. -/
theorem massRadius_scaled_of_isLocallyFlat {μ : Measure ℂ} {Cd : ℝ≥0}
    (hμ : IsDoublingMeasure μ Cd) (hf : IsLocallyFlat μ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ L : ℝ, 1 ≤ L → ∀ z : ℂ, C⁻¹ * massRadius μ z / √L ≤ massRadius (scaled L μ) z ∧
      massRadius (scaled L μ) z ≤ C * massRadius μ z / √L := by
  obtain ⟨A, hA, H⟩ := hf
  set K := max (√A) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := one_pos.trans_le hK1
  have hAK : A ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg A) (le_max_left (√A) 1) 2
    rwa [Real.sq_sqrt hA.le] at this
  refine ⟨K, hK1, fun L hL z ↦ ?_⟩
  have hL0 : 0 < L := one_pos.trans_le hL
  have hD : IsDoublingMeasure (scaled L μ) Cd :=
    hμ.smul (ENNReal.ofReal_pos.2 hL0).ne' ENNReal.ofReal_ne_top
  set r := massRadius μ z
  set t := massRadius (scaled L μ) z
  have hr : 0 < r := hμ.massRadius_pos z
  have ht : 0 < t := hD.massRadius_pos z
  have htr : t ≤ r := by
    refine (hD.one_le_measure_ball_iff z).1 ?_
    rw [scaled, smul_apply, smul_eq_mul, hμ.measure_ball_massRadius z, mul_one]
    exact ENNReal.one_le_ofReal.2 hL
  have hball : μ.real (ball z t) = L⁻¹ := by
    have h1 := congrArg ENNReal.toReal (hD.measure_ball_massRadius z)
    rw [scaled, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hL0.le,
      ENNReal.toReal_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  obtain ⟨h1, h2⟩ := H z z r t ht (hμ.measure_ball_massRadius z) (ball_subset_ball htr)
  rw [hball] at h1 h2
  have hsL : 0 < √L := Real.sqrt_pos.2 hL0
  have hsL2 : √L ^ 2 = L := Real.sq_sqrt hL0.le
  have h3 : (t * √L) ^ 2 ≤ A * r ^ 2 := by
    rw [inv_mul_le_iff₀ hA, div_pow, div_le_iff₀ (pow_pos hr 2)] at h1
    rw [mul_pow, hsL2]
    have := mul_le_mul_of_nonneg_right h1 hL0.le
    refine this.trans_eq ?_
    field_simp
  have h4 : r ^ 2 ≤ A * (t * √L) ^ 2 := by
    rw [div_pow] at h2
    have := mul_le_mul_of_nonneg_right h2 (mul_nonneg hL0.le (sq_nonneg r))
    rw [mul_pow, hsL2]
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
    · field_simp
    · field_simp
  constructor
  · rw [div_le_iff₀ hsL, inv_mul_le_iff₀ hK0]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow]
    exact h4.trans (mul_le_mul_of_nonneg_right hAK (sq_nonneg _))
  · rw [le_div_iff₀ hsL]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow K]
    exact h3.trans (mul_le_mul_of_nonneg_right hAK (sq_nonneg _))

/-- A nonzero smooth function with compact support is not harmonic. -/
private theorem laplacian_ne_zero {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0) : Δ ψ ≠ 0 := by
  intro h
  have h2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have hharm : InnerProductSpace.HarmonicOnNhd ψ univ := fun z _ ↦
    ⟨h2.contDiffAt, .of_forall fun w ↦ by rw [h]⟩
  obtain ⟨F, hF, hre⟩ := hharm.exists_analyticOnNhd_univ_re_eq
  have hne : (tsupport ψ)ᶜ.Nonempty := by
    rw [nonempty_compl]
    intro h'
    have hc : IsCompact (univ : Set ℂ) := h' ▸ hψc
    exact NormedSpace.unbounded_univ ℝ ℂ hc.isBounded
  have h0 (z : ℂ) (hz : z ∈ (tsupport ψ)ᶜ) : (F z).re = 0 := by
    rw [congrFun hre z]
    exact image_eq_zero_of_notMem_tsupport hz
  rcases hF.is_constant_or_isOpen isPreconnected_univ with ⟨w, hw⟩ | hop
  · obtain ⟨z₀, hz₀⟩ := hne
    refine hψ0 (funext fun z ↦ ?_)
    rw [← congrFun hre z, hw z (mem_univ _), ← hw z₀ (mem_univ _)]
    exact h0 z₀ hz₀
  · have hopen := hop _ (subset_univ _) (isClosed_tsupport ψ).isOpen_compl
    obtain ⟨z₀, hz₀⟩ := hne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen (F z₀) (mem_image_of_mem F hz₀)
    have hmem : F z₀ + (δ / 2 : ℝ) ∈ ball (F z₀) δ := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    obtain ⟨z₁, hz₁, hz₁'⟩ := hball hmem
    have h3 := congrArg Complex.re hz₁'
    rw [h0 z₁ hz₁, Complex.add_re, h0 z₀ hz₀, Complex.ofReal_re] at h3
    linarith

/-- The second moment of `|θ(z, ·)|` is bounded by `ρ(z)⁴`. -/
private theorem lintegral_dist_sq_mul_norm_corr_le (Cd : ℝ≥0) {C c ε : ℝ} (hC : 0 < C)
    (hc : 0 < c) (hε : 0 < ε) : ∃ M : ℝ, 0 < M ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε → ∀ z,
      ∫⁻ w, ENNReal.ofReal (dist w z ^ 2 * ‖corr u z w‖) ≤
        ENNReal.ofReal (M * massRadius μ z ^ 4) := by
  obtain ⟨K, hK, Hρ⟩ := massRadius_rpow_mul_exp_le Cd hε hc 2
  obtain ⟨C₂, hC₂, H27⟩ := lemma2_7 Cd (k := 2) hε (half_pos hc) zero_le_two
  refine ⟨C * K * C₂, by positivity, fun φ μ hφ hμ u hu z ↦ ?_⟩
  have hD := hφ.isDoublingMeasure hμ
  have hρm : Measurable (massRadius μ) := (continuous_massRadius μ).measurable
  set g : ℂ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (dist w z ^ (2 : ℝ) * Real.exp (-(c / 2 * phiDist μ w z ^ ε))) with hg
  have hρz := hD.massRadius_pos z
  have hpt (w : ℂ) : ENNReal.ofReal (dist w z ^ 2 * ‖corr u z w‖) ≤
      ENNReal.ofReal (C * K * massRadius μ z ^ 2) *
        (ENNReal.ofReal ((massRadius μ w ^ 2)⁻¹) * g w) := by
    have hρw := hD.massRadius_pos w
    rw [hg, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (hu.norm_corr_le z w)
      (sq_nonneg _)).trans ?_)
    have h := Hρ μ hD z w
    rw [Real.rpow_two, Real.rpow_two] at h
    rw [Real.rpow_two, phiDist_comm μ w z]
    rw [show C * K * massRadius μ z ^ 2 * ((massRadius μ w ^ 2)⁻¹ *
        (dist w z ^ 2 * Real.exp (-(c / 2 * phiDist μ z w ^ ε)))) =
      dist w z ^ 2 * (C * (K * massRadius μ z ^ 2 * Real.exp (-(c / 2 * phiDist μ z w ^ ε)))) /
        massRadius μ w ^ 2 by ring, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq (mul_assoc _ _ _)) (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hC.le)
    ring
  have h27 := (H27 μ hD z).2
  rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable₀] at h27
  rotate_left
  · exact ((hρm.pow_const 2).inv.ennreal_ofReal).aemeasurable
  · exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right h27 _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_two]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- The difference term `∬ (a(z) - a(w))² |θ|²` for a Lipschitz function `a` with compact support,
in terms of a bound `B` for the radii on the support. -/
private theorem integral_sub_sq_mul_norm_corr_sq_le {u : ℕ → ℂ → ℂ} {a ρ : ℂ → ℝ} {A : ℝ≥0}
    {K : Set ℂ} {M B : ℝ} (hA : LipschitzWith A a) (hKc : IsCompact K) (haK : ∀ z ∉ K, a z = 0)
    (hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖) (h1θ : ∀ z w, ‖corr u z w‖ ≤ 1)
    (hsymm : ∀ z w, ‖corr u w z‖ = ‖corr u z w‖) (hM2 : 0 < M) (hρ0 : ∀ z, 0 ≤ ρ z)
    (hρK : ∀ z ∈ K, ρ z ≤ B)
    (Hmom : ∀ z, ∫⁻ w, ENNReal.ofReal (dist w z ^ 2 * ‖corr u z w‖) ≤
      ENNReal.ofReal (M * ρ z ^ 4))
    (hDi : Integrable (fun p : ℂ × ℂ ↦ (a p.1 - a p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ 2)
      (volume.prod volume)) :
    ∫ p : ℂ × ℂ, (a p.1 - a p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ 2 ∂volume.prod volume ≤
      2 * ((A : ℝ) ^ 2 * (M * B ^ 4 * volume.real K)) := by
  set D : ℂ × ℂ → ℝ := fun p ↦ (a p.1 - a p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ 2 with hDdef
  set E : ℝ := (A : ℝ) ^ 2 * (M * B ^ 4 * volume.real K) with hE
  set χ : ℂ × ℂ → ℝ := K.indicator (fun _ ↦ (1 : ℝ)) ∘ Prod.fst with hχ
  set H : ℂ × ℂ → ℝ := fun p ↦
    (A : ℝ) ^ 2 * (χ p * (dist p.2 p.1 ^ 2 * ‖corr u p.1 p.2‖)) with hH
  have hHm : AEStronglyMeasurable H (volume.prod volume) := by
    refine (Measurable.aestronglyMeasurable ?_)
    exact measurable_const.mul (((measurable_const.indicator hKc.measurableSet).comp
      measurable_fst).mul (((measurable_snd.dist measurable_fst).pow_const 2).mul
        hcorr.measurable))
  have hH0 (p : ℂ × ℂ) : 0 ≤ H p :=
    mul_nonneg (sq_nonneg _) (mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (by positivity))
  have hsec (z : ℂ) : ∫⁻ w, ENNReal.ofReal (H (z, w)) ≤
      ENNReal.ofReal (K.indicator (fun _ ↦ (A : ℝ) ^ 2 * (M * B ^ 4)) z) := by
    by_cases hz : z ∈ K
    swap
    · have e (w : ℂ) : H (z, w) = 0 := by
        simp [hH, hχ, indicator_of_notMem hz]
      simp [e]
    have e (w : ℂ) : H (z, w) = (A : ℝ) ^ 2 * (dist w z ^ 2 * ‖corr u z w‖) := by
      simp [hH, hχ, indicator_of_mem hz]
    simp only [e, ENNReal.ofReal_mul (sq_nonneg (A : ℝ))]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, indicator_of_mem hz,
      ENNReal.ofReal_mul (sq_nonneg (A : ℝ))]
    refine mul_le_mul_right ((Hmom z).trans (ENNReal.ofReal_le_ofReal ?_)) _
    have h2 := pow_le_pow_left₀ (hρ0 z) (hρK z hz) 4
    exact mul_le_mul_of_nonneg_left h2 hM2.le
  have hHl : ∫⁻ p, ENNReal.ofReal (H p) ∂volume.prod volume ≤ ENNReal.ofReal (E) := by
    rw [lintegral_prod _ hHm.aemeasurable.ennreal_ofReal]
    refine (lintegral_mono hsec).trans ?_
    have hi : Integrable (K.indicator fun _ : ℂ ↦ (A : ℝ) ^ 2 * (M * B ^ 4)) :=
      (integrable_indicator_iff hKc.measurableSet).2 (integrableOn_const hKc.measure_lt_top.ne)
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (.of_forall fun z ↦ indicator_nonneg (fun _ _ ↦ by positivity) _),
      integral_indicator hKc.measurableSet, setIntegral_const, smul_eq_mul]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp only [hE]
    ring
  have hHi : Integrable H (volume.prod volume) := by
    refine ⟨hHm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall hH0)]
    exact hHl.trans_lt ENNReal.ofReal_lt_top
  have hHint : ∫ p, H p ∂volume.prod volume ≤ E := by
    rw [← ofReal_integral_eq_lintegral_ofReal hHi (.of_forall hH0)] at hHl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hHl
  have hDH (p : ℂ × ℂ) : D p ≤ H p + H p.swap := by
    obtain ⟨z, w⟩ := p
    have h1 : (a z - a w) ^ 2 ≤ (A : ℝ) ^ 2 * dist w z ^ 2 := by
      have h2 := hA.dist_le_mul z w
      rw [Real.dist_eq, dist_comm] at h2
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h3 : ‖corr u z w‖ ^ 2 ≤ ‖corr u z w‖ :=
      pow_le_of_le_one (norm_nonneg _) (h1θ z w) two_ne_zero
    have h4 : D (z, w) ≤ (A : ℝ) ^ 2 * (dist w z ^ 2 * ‖corr u z w‖) :=
      (mul_le_mul h1 h3 (sq_nonneg _) (by positivity)).trans_eq (mul_assoc _ _ _)
    by_cases hz : z ∈ K
    · have e : H (z, w) = (A : ℝ) ^ 2 * (dist w z ^ 2 * ‖corr u z w‖) := by
        simp [hH, hχ, indicator_of_mem hz]
      rw [e]
      exact h4.trans (le_add_of_nonneg_right (hH0 _))
    by_cases hw : w ∈ K
    · have e : H (w, z) = (A : ℝ) ^ 2 * (dist w z ^ 2 * ‖corr u z w‖) := by
        simp [hH, hχ, indicator_of_mem hw, hsymm z w, dist_comm]
      change D (z, w) ≤ H (z, w) + H (w, z)
      rw [e]
      exact h4.trans (le_add_of_nonneg_left (hH0 _))
    have e : D (z, w) = 0 := by simp [hDdef, haK z hz, haK w hw]
    rw [e]
    exact add_nonneg (hH0 _) (hH0 _)
  have hHs : Integrable (fun p ↦ H p.swap) (volume.prod volume) := hHi.swap
  refine (integral_mono hDi (g := fun p ↦ H p + H p.swap) (hHi.add hHs) hDH).trans ?_
  rw [integral_add hHi hHs, integral_prod_swap H]
  exact (add_le_add hHint hHint).trans_eq (by ring)

/-- The difference term `(a(z) - a(w))² |θ|²` is integrable if the diagonal term `a(z)² |θ|²`
is. -/
private theorem integrable_sub_sq_mul_norm_corr_sq {u : ℕ → ℂ → ℂ} {a : ℂ → ℝ}
    (hac : Continuous a) (hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖)
    (hGi : Integrable (fun p : ℂ × ℂ ↦ a p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ 2) (volume.prod volume)) :
    Integrable (fun p : ℂ × ℂ ↦ (a p.1 - a p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ 2)
      (volume.prod volume) := by
  refine ((hGi.add hGi.swap).const_mul 2).mono'
    ((((hac.comp continuous_fst).sub (hac.comp continuous_snd)).pow 2).mul
      (hcorr.pow 2)).aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply, Function.comp_apply, Prod.fst_swap, Prod.snd_swap,
    norm_corr_comm u p.1 p.2]
  have h1 : (a p.1 - a p.2) ^ 2 ≤ 2 * (a p.1 ^ 2 + a p.2 ^ 2) := by
    nlinarith [sq_nonneg (a p.1 + a p.2)]
  exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (by ring)

/-- The diagonal term: if `ρ ≥ ρ₀ / (K √L)` then
`∬ a(z)² |θ(z, w)|² ≥ (π / (4 C)) K⁻² L⁻¹ ∫ a² ρ₀²`. -/
private theorem div_le_integral_sq_mul_norm_corr_sq {u : ℕ → ℂ → ℂ} {μ : Measure ℂ} {a ρ₀ : ℂ → ℝ}
    {C K L : ℝ} (hC : 0 < C) (hK : 0 < K) (hL : 0 < L) (hρ₀ : ∀ z, 0 ≤ ρ₀ z)
    (hρ0 : ∀ z, 0 < massRadius μ z) (hρ : ∀ z, K⁻¹ * ρ₀ z / √L ≤ massRadius μ z)
    (hcorr : Continuous fun p : ℂ × ℂ ↦ ‖corr u p.1 p.2‖) (h1θ : ∀ z w, ‖corr u z w‖ ≤ 1)
    (hint : ∀ z, Integrable fun w ↦ ‖corr u z w‖)
    (hsub : ∀ z w, 1 - ‖corr u z w‖ ^ 2 ≤ C * qdist μ z w ^ 2)
    (haρ₀ : Integrable fun z ↦ a z ^ 2 * ρ₀ z ^ 2)
    (haρ : Integrable fun z ↦ a z ^ 2 * massRadius μ z ^ 2)
    (hGi : Integrable (fun p : ℂ × ℂ ↦ a p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ 2) (volume.prod volume)) :
    Real.pi / (4 * C) * (K ^ 2)⁻¹ * (∫ z, a z ^ 2 * ρ₀ z ^ 2) / L ≤
      ∫ p : ℂ × ℂ, a p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ 2 ∂volume.prod volume := by
  have h1 : Real.pi / (4 * C) * (∫ z, a z ^ 2 * massRadius μ z ^ 2) ≤
      ∫ p : ℂ × ℂ, a p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ 2 ∂volume.prod volume := by
    have key := le_integral_sq_mul_norm_corr_pow (n := 1) hC le_rfl hρ0 hcorr h1θ hint hsub haρ
      (by rwa [mul_one])
    rwa [Nat.cast_one, div_one, mul_one] at key
  have h2 (z : ℂ) : (K ^ 2)⁻¹ * L⁻¹ * (a z ^ 2 * ρ₀ z ^ 2) ≤ a z ^ 2 * massRadius μ z ^ 2 := by
    have h3 := pow_le_pow_left₀ (by
      have := hρ₀ z
      positivity) (hρ z) 2
    rw [div_pow, mul_pow, inv_pow, Real.sq_sqrt hL.le] at h3
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (sq_nonneg (a z)))
    ring
  have h4 : (K ^ 2)⁻¹ * L⁻¹ * (∫ z, a z ^ 2 * ρ₀ z ^ 2) ≤
      ∫ z, a z ^ 2 * massRadius μ z ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono (haρ₀.const_mul _) haρ h2
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h4
    (div_nonneg Real.pi_pos.le (by positivity))).trans h1)
  ring

/-- Condition (4.1): `∬ |θ|² Δψ Δψ ≥ c / L`. -/
theorem le_integral_corr_sq_of_isLocallyFlat {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (hf : IsLocallyFlat μ) (C c ε : ℝ) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0) :
    ∃ c' L₀ : ℝ, 0 < c' ∧ 1 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L → ∀ u : ℕ → ℂ → ℂ,
      HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
      c' / L ≤ ∫ z, ∫ w, Δ ψ z * Δ ψ w * ‖corr u z w‖ ^ 2 := by
  by_cases hcon : 0 < ε ∧ 0 < c ∧ 1 ≤ C
  swap
  · exact ⟨1, 1, one_pos, le_rfl, fun L _ u hu ↦
      absurd ⟨hu.pos_ε, hu.pos_c, hu.one_le⟩ hcon⟩
  obtain ⟨hε, hc, hC1⟩ := hcon
  have hC : 0 < C := one_pos.trans_le hC1
  obtain ⟨Cd, hμd⟩ := hφ.doubling
  have hD := hφ.isDoublingMeasure hμd
  obtain ⟨Cf, hCf, Hflat⟩ := massRadius_scaled_of_isLocallyFlat hD hf
  have hCf0 : 0 < Cf := one_pos.trans_le hCf
  obtain ⟨M2, hM2, Hmom⟩ := lintegral_dist_sq_mul_norm_corr_le Cd hC hc hε
  set a : ℂ → ℝ := Δ ψ
  have hasm : ContDiff ℝ (⊤ : ℕ∞) a := contDiff_laplacian hψ
  have hac : Continuous a := hasm.continuous
  have hacs : HasCompactSupport a := hψc.laplacian
  have ha0 : a ≠ 0 := laplacian_ne_zero hψ hψc hψ0
  obtain ⟨z₀, hz₀⟩ := Function.ne_iff.1 ha0
  obtain ⟨A, hA⟩ := hasm.lipschitzWith_of_hasCompactSupport hacs (by simp)
  have hρc := continuous_massRadius μ
  set K : Set ℂ := tsupport a
  have hKc : IsCompact K := hacs
  have haK (z : ℂ) (hz : z ∉ K) : a z = 0 := image_eq_zero_of_notMem_tsupport hz
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hρc.continuousOn
  set X := ∫ z, a z ^ 2 * massRadius μ z ^ 2
  have haρ : Integrable fun z ↦ a z ^ 2 * massRadius μ z ^ 2 :=
    ((hac.pow 2).mul (hρc.pow 2)).integrable_of_hasCompactSupport
      (by rw [sq a]; exact hacs.mul_right.mul_right)
  have hX0 : 0 < X :=
    ((hac.pow 2).mul (hρc.pow 2)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (by rw [sq a]; exact hacs.mul_right.mul_right)
      (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_ne_zero (pow_ne_zero 2 hz₀) (pow_ne_zero 2 (hD.massRadius_pos z₀).ne'))
  set F₁ : ℝ := Real.pi / (4 * C) * (Cf ^ 2)⁻¹ * X
  have hF₁0 : 0 < F₁ :=
    mul_pos (mul_pos (div_pos Real.pi_pos (by positivity)) (inv_pos.2 (pow_pos hCf0 2))) hX0
  set E : ℝ := (A : ℝ) ^ 2 * (M2 * (Cf * M) ^ 4 * volume.real K) with hE
  refine ⟨F₁ / 2, max 1 (2 * E / F₁), half_pos hF₁0, le_max_left _ _, fun L hL u hu ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hφL := hφ.scaled hL0
  have hμL := hμd.scaled L
  set ρ : ℂ → ℝ := massRadius (scaled L μ)
  have hρ0 : ∀ z, 0 < ρ z := (hφL.isDoublingMeasure hμL).massRadius_pos
  have hρL : Continuous ρ := continuous_massRadius _
  have hg := hu.isGAFSystem hφL
  have hKpos (z : ℂ) : 0 < (covKernel u z z).re :=
    (mul_pos (inv_pos.2 hC) (Real.exp_pos _)).trans_le (hu.le_diag z)
  have hcorr := continuous_norm_corr hg hKpos
  have h1θ (z w : ℂ) : ‖corr u z w‖ ≤ 1 := norm_corr_le_one hg.summable z w
  obtain ⟨C₁, -, H1⟩ := integral_norm_corr_le Cd C c ε
  have H := H1 _ _ hφL hμL u hu
  have haρL : Integrable fun z ↦ a z ^ 2 * ρ z ^ 2 :=
    ((hac.pow 2).mul (hρL.pow 2)).integrable_of_hasCompactSupport
      (by rw [sq a]; exact hacs.mul_right.mul_right)
  set G : ℂ × ℂ → ℝ := fun p ↦ a p.1 ^ 2 * ‖corr u p.1 p.2‖ ^ 2
  set D : ℂ × ℂ → ℝ := fun p ↦ (a p.1 - a p.2) ^ 2 * ‖corr u p.1 p.2‖ ^ 2
  -- integrability
  obtain ⟨hFi, -⟩ := integrable_sq_mul_norm_corr hac hcorr haρL H
  have hGi : Integrable G (volume.prod volume) :=
    integrable_sq_mul_norm_corr_pow hac hcorr h1θ hFi two_ne_zero
  have hDi : Integrable D (volume.prod volume) :=
    integrable_sub_sq_mul_norm_corr_sq hac hcorr hGi
  -- the main term
  have hmain : F₁ / L ≤ ∫ p, G p ∂volume.prod volume :=
    div_le_integral_sq_mul_norm_corr_sq (ρ₀ := massRadius μ) hC hCf0 hL0
      (fun z ↦ (hD.massRadius_pos z).le) hρ0 (fun z ↦ (Hflat L hL1 z).1) hcorr h1θ
      (fun z ↦ (H z).1) (fun z w ↦ hu.one_sub_le z w) haρ haρL hGi
  have hD2 : ∫ p, D p ∂volume.prod volume ≤ 2 * E / L ^ 2 := by
    have hρK : ∀ z ∈ K, ρ z ≤ Cf * M / √L := fun z hz ↦ by
      refine (Hflat L hL1 z).2.trans ?_
      gcongr
      exact (Real.le_norm_self _).trans (hM z hz)
    have h := integral_sub_sq_mul_norm_corr_sq_le (u := u) (a := a) (ρ := ρ) (M := M2)
      (B := Cf * M / √L) hA hKc haK hcorr h1θ (norm_corr_comm u) hM2 (fun z ↦ (hρ0 z).le) hρK
      (Hmom _ _ hφL hμL u hu) hDi
    have e2 : √L ^ 4 = L ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hL0.le]
    refine h.trans_eq ?_
    rw [div_pow, e2, hE]
    ring
  have hid := integral_integral_mul_mul_eq_sub (ν := volume) (a := a)
    (K := fun z w ↦ ‖corr u z w‖ ^ 2) (fun z w ↦ by simp only [norm_corr_comm u z w]) hGi hDi
  have hEF : E / L ^ 2 ≤ F₁ / 2 / L := by
    have h1 : 2 * E ≤ F₁ * L := by
      have := (div_le_iff₀ hF₁0).1 ((le_max_right _ _).trans hL)
      linarith
    rw [div_le_iff₀ (pow_pos hL0 2)]
    have e : F₁ / 2 / L * L ^ 2 = F₁ * L / 2 := by field_simp
    rw [e]
    linarith
  have e1 : 2 * E / L ^ 2 = 2 * (E / L ^ 2) := by ring
  have e2 : F₁ / L = 2 * (F₁ / 2 / L) := by ring
  rw [hid]
  linarith

/-- `∫_K |θ(t, s)| dm(s) ≤ B / L` for a compact set `K` and a locally flat measure. -/
private theorem lintegral_norm_corr_compact_le {μ : Measure ℂ} {Cd : ℝ≥0}
    (hD : IsDoublingMeasure μ Cd) (hf : IsLocallyFlat μ) {C c ε : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hε : 0 < ε) {K : Set ℂ} (hKc : IsCompact K) : ∃ B : ℝ, 0 < B ∧ ∀ L : ℝ, 0 < L →
    ∀ (φ : ℂ → ℝ) (u : ℕ → ℂ → ℂ), IsDoublingWeight φ (scaled L μ) →
      HasKernelEstimates φ (scaled L μ) u C c ε → ∀ t,
      ∫⁻ s in K, ENNReal.ofReal ‖corr u t s‖ ≤ ENNReal.ofReal (B / L) := by
  obtain ⟨Cf, hCf, Hflat⟩ := massRadius_scaled_of_isLocallyFlat hD hf
  have : 0 < Cf := one_pos.trans_le hCf
  obtain ⟨C₂, hC₂, H27⟩ := lemma2_7 Cd (k := 0) hε hc le_rfl
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn (continuous_massRadius μ).continuousOn
  set M' := max M 1
  have : 0 < M' := lt_max_of_lt_right one_pos
  set B₁ := C * (Cf * M') ^ 2 * C₂ with hB₁
  have hB₁0 : 0 < B₁ := by positivity
  set V := volume.real K with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨B₁ + V + 1, by positivity, fun L hL φ u hφ hu t ↦ ?_⟩
  have hg := hu.isGAFSystem hφ
  rcases lt_or_ge L 1 with hL1 | hL1
  · have h1 : ∫⁻ s in K, ENNReal.ofReal ‖corr u t s‖ ≤ ∫⁻ _ in K, 1 :=
      lintegral_mono fun s ↦ ENNReal.ofReal_le_one.2 (norm_corr_le_one hg.summable t s)
    rw [setLIntegral_one] at h1
    refine h1.trans ?_
    rw [← ofReal_measureReal hKc.measure_lt_top.ne, ← hV]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ hL]
    have := mul_le_of_le_one_right hV0 hL1.le
    linarith
  have hDL : IsDoublingMeasure (scaled L μ) Cd :=
    hD.smul (ENNReal.ofReal_pos.2 hL).ne' ENNReal.ofReal_ne_top
  set ρ : ℂ → ℝ := massRadius (scaled L μ)
  have hρ0 (z : ℂ) : 0 < ρ z := hDL.massRadius_pos z
  have hρm : Measurable ρ := (continuous_massRadius _).measurable
  set g : ℂ → ℝ≥0∞ := fun s ↦
    ENNReal.ofReal (Real.exp (-(c * phiDist (scaled L μ) s t ^ ε))) with hg'
  have hpt : ∀ s ∈ K, ENNReal.ofReal ‖corr u t s‖ ≤
      ENNReal.ofReal (C * (Cf * M') ^ 2 / L) * (ENNReal.ofReal ((ρ s ^ 2)⁻¹) * g s) := by
    intro s hs
    have hρs := hρ0 s
    rw [hg', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hu.norm_corr_le t s).trans ?_)
    rw [phiDist_comm _ t s]
    have h1 : ρ s ≤ Cf * M' / √L := by
      refine (Hflat L hL1 s).2.trans ?_
      gcongr
      exact (Real.le_norm_self _).trans ((hM s hs).trans (le_max_left _ _))
    have h2 := pow_le_pow_left₀ hρs.le h1 2
    rw [div_pow, Real.sq_sqrt hL.le] at h2
    have h3 : 1 ≤ (Cf * M') ^ 2 / L * (ρ s ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, one_le_div (pow_pos hρs 2)]
      exact h2
    have h4 := mul_le_mul_of_nonneg_left h3
      (mul_nonneg hC.le (Real.exp_pos (-(c * phiDist (scaled L μ) s t ^ ε))).le)
    rw [mul_one] at h4
    exact h4.trans_eq (by ring)
  have h27 := (H27 _ hDL t).2
  simp only [Real.rpow_zero, one_mul, mul_one] at h27
  rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable₀] at h27
  rotate_left
  · exact ((hρm.pow_const 2).inv.ennreal_ofReal).aemeasurable
  · exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top
  refine (setLIntegral_mono' hKc.measurableSet hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans h27) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : C * (Cf * M') ^ 2 / L * C₂ = B₁ / L := by rw [hB₁]; ring
  rw [e]
  exact div_le_div_of_nonneg_right (by linarith) hL.le

/-- The quadratic form of `|θ|²` for `Θ = Δψ / (2π)` on the support `K` of `Δψ`, as an integral
over the plane. -/
private theorem integral_corr_sq_mul_restrict (u : ℕ → ℂ → ℂ) {b : ℂ → ℝ} {K : Set ℂ}
    (hbK : ∀ z ∉ K, b z = 0) :
    ∫ t, ∫ s, ‖corr u t s‖ ^ 2 * ((2 * Real.pi)⁻¹ * b t) * ((2 * Real.pi)⁻¹ * b s)
        ∂volume.restrict K ∂volume.restrict K =
      (4 * Real.pi ^ 2)⁻¹ * ∫ t, ∫ s, b t * b s * ‖corr u t s‖ ^ 2 := by
  have hset (g : ℂ → ℝ) (hg : ∀ z ∉ K, g z = 0) : ∫ z in K, g z = ∫ z, g z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hg
  have e1 (t : ℂ) :
      ∫ s in K, ‖corr u t s‖ ^ 2 * ((2 * Real.pi)⁻¹ * b t) * ((2 * Real.pi)⁻¹ * b s) =
        (4 * Real.pi ^ 2)⁻¹ * ∫ s, b t * b s * ‖corr u t s‖ ^ 2 := by
    rw [hset _ fun z hz ↦ by simp [hbK z hz], ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    ring
  simp only [e1]
  rw [hset _ fun z hz ↦ by simp [hbK z hz], integral_const_mul]

/-- The standardized linear statistic of the zeros is almost surely the standardized integral of
`log |f̂| Δψ / (2π)` over the support of `Δψ`: the two variables differ by a constant.  Here `G` is
any version of the normalized function `f̂`. -/
private theorem standardized_integral_log_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {u : ℕ → ℂ → ℂ} {a : ℕ → Ω → ℂ} {ψ : ℂ → ℝ} (hg : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) (ha : IsGaussianSeq a P)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) {G : Ω → ℂ → ℂ}
    (hG : ∀ᵐ ω ∂P, ∀ z, normGaf u a ω z = G ω z) :
    let Y : Ω → ℝ := fun ω ↦
      ∫ t in tsupport (Δ ψ), Real.log ‖G ω t‖ * ((2 * Real.pi)⁻¹ * Δ ψ t)
    let X : Ω → ℝ := fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)
    (fun ω ↦ (Y ω - ∫ ω', Y ω' ∂P) / √(variance Y P)) =ᵐ[P]
      fun ω ↦ (X ω - ∫ ω', X ω' ∂P) / √(variance X P) := by
  intro Y X
  set b : ℂ → ℝ := Δ ψ
  have hbc : Continuous b := (contDiff_laplacian hψ).continuous
  have hbcs : HasCompactSupport b := hψc.laplacian
  set k : ℝ := (4 * Real.pi)⁻¹ * ∫ z, b z * Real.log (covKernel u z z).re
  have hYZ : Y =ᵐ[P] fun ω ↦ (2 * Real.pi)⁻¹ * ∫ z, b z * Real.log ‖normGaf u a ω z‖ := by
    filter_upwards [hG] with ω hω
    change ∫ t in tsupport b, Real.log ‖G ω t‖ * ((2 * Real.pi)⁻¹ * b t) = _
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by
      simp [image_eq_zero_of_notMem_tsupport hz], ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [hω z]
    ring
  have hXY : X =ᵐ[P] fun ω ↦ Y ω + k := by
    filter_upwards [hYZ, ae_integral_zeroMeasure_gaf hg hK ha hψ hψc] with ω h1 h2
    rw [h1]
    exact h2
  have hYi : Integrable Y P := by
    have h1 := (integral_mul_log_normGaf hg hK ha hbc hbcs).1
    exact ((h1.integrable one_le_two).const_mul _).congr hYZ.symm
  have hmean : ∫ ω, X ω ∂P = (∫ ω, Y ω ∂P) + k := by
    rw [integral_congr_ae hXY, integral_add hYi (integrable_const _), integral_const]
    simp
  have hvar : variance X P = variance Y P := by
    rw [variance_congr hXY, variance_add_const hYi.aestronglyMeasurable]
  filter_upwards [hXY] with ω hω
  rw [hω, hmean, hvar]
  ring_nf

/-- **Theorem 1.7.**  Asymptotic normality of the smooth linear statistics. -/
theorem tendstoInDistribution_integral_zeroMeasure {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) (hf : IsLocallyFlat μ) {C c ε : ℝ} {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) (hψ0 : ψ ≠ 0)
    {ι : Type*} {l : Filter ι} {L : ι → ℝ} (hL : ∀ i, 0 < L i) (hLl : Tendsto L l atTop)
    {u : ι → ℕ → ℂ → ℂ}
    (hu : ∀ i, HasKernelEstimates (fun z ↦ L i * φ z) (scaled (L i) μ) (u i) C c ε)
    {Ω : ι → Type v} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {a : ∀ i, ℕ → Ω i → ℂ} (ha : ∀ i, IsGaussianSeq (a i) (P i)) :
    TendstoInDistribution
      (fun i ω ↦ ((∫ z, ψ z ∂zeroMeasure (gaf (u i) (a i) ω)) -
          ∫ ω', (∫ z, ψ z ∂zeroMeasure (gaf (u i) (a i) ω')) ∂P i) /
        √(variance (fun ω' ↦ ∫ z, ψ z ∂zeroMeasure (gaf (u i) (a i) ω')) (P i)))
      l id P (gaussianReal 0 1) := by
  by_cases hcon : 0 < ε ∧ 0 < c ∧ 1 ≤ C
  swap
  · have : IsEmpty ι := ⟨fun i ↦ hcon ⟨(hu i).pos_ε, (hu i).pos_c, (hu i).one_le⟩⟩
    refine ⟨fun i ↦ isEmptyElim i, aemeasurable_id, ?_⟩
    rw [l.filter_eq_bot_of_isEmpty]
    exact tendsto_bot
  obtain ⟨hε, hc, hC1⟩ := hcon
  have hC : 0 < C := one_pos.trans_le hC1
  obtain ⟨Cd, hμd⟩ := hφ.doubling
  have hD := hφ.isDoublingMeasure hμd
  obtain ⟨c₀, L₀, hc₀, -, Hlow⟩ := le_integral_corr_sq_of_isLocallyFlat hφ hf C c ε hψ hψc hψ0
  obtain ⟨B, hB, Hsup⟩ := lintegral_norm_corr_compact_le hD hf hC hc hε
    (K := tsupport (Δ ψ)) hψc.laplacian
  set b : ℂ → ℝ := Δ ψ
  have hbsm : ContDiff ℝ (⊤ : ℕ∞) b := contDiff_laplacian hψ
  have hbc : Continuous b := hbsm.continuous
  have hbcs : HasCompactSupport b := hψc.laplacian
  set K : Set ℂ := tsupport b
  have hKc : IsCompact K := hbcs
  have hbK (z : ℂ) (hz : z ∉ K) : b z = 0 := image_eq_zero_of_notMem_tsupport hz
  set ν : Measure ℂ := volume.restrict K
  have : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hKc.measure_lt_top.ne
  set Θ : ℂ → ℝ := fun z ↦ (2 * Real.pi)⁻¹ * b z with hΘdef
  have hΘ : Measurable Θ := (continuous_const.mul hbc).measurable
  obtain ⟨M, hM⟩ := hbc.bounded_above_of_compact_support hbcs
  have hΘM (z : ℂ) : |Θ z| ≤ (2 * Real.pi)⁻¹ * M := by
    have h0 : 0 ≤ (2 * Real.pi)⁻¹ := by positivity
    rw [hΘdef]
    simp only
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left (hM z) h0
  have hC' (i : ι) := (hu i).isGAFSystem (hφ.scaled (hL i))
  have hKpos (i : ι) (z : ℂ) : 0 < (covKernel (u i) z z).re :=
    (mul_pos (inv_pos.2 hC) (Real.exp_pos _)).trans_le ((hu i).le_diag z)
  choose F hFm hF using fun i ↦ exists_measurable_gaf (hC' i) (ha i)
  set G : ∀ i, Ω i → ℂ → ℂ := fun i ω z ↦ F i ω z / (√(covKernel (u i) z z).re : ℂ) with hGdef
  have hGm (i : ι) : Measurable (Function.uncurry (G i)) := by
    have h1 : Continuous fun z ↦ covKernel (u i) z z :=
      (hC' i).continuous_covKernel.comp (continuous_id.prodMk continuous_id)
    have hs : Measurable fun z : ℂ ↦ ((√(covKernel (u i) z z).re : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp h1).sqrt).measurable
    exact (hFm i).div (hs.comp measurable_snd)
  have hGn (i : ι) : ∀ᵐ ω ∂P i, ∀ z, normGaf (u i) (a i) ω z = G i ω z := by
    filter_upwards [hF i] with ω hω z
    simp only [hGdef, normGaf, hω]
  have hlaw (i : ι) (n : ℕ) (t : Fin n → ℂ) : HasLaw (fun ω j ↦ G i ω (t j))
      (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ corr (u i) (t j) (t k))) (P i) := by
    refine (hasLaw_normGaf (hC' i) (ha i) t).congr ?_
    filter_upwards [hGn i] with ω hω
    funext j
    exact (hω (t j)).symm
  have hLinv : Tendsto (fun i ↦ B / L i) l (𝓝 0) := hLl.const_div_atTop B
  have hsup (i : ι) (t : ℂ) :
      ∫⁻ s, ENNReal.ofReal ‖corr (u i) t s‖ ∂ν ≤ ENNReal.ofReal (B / L i) :=
    Hsup (L i) (hL i) _ (u i) (hφ.scaled (hL i)) (hu i) t
  have hlow : ∀ᶠ i in l, c₀ / (4 * Real.pi ^ 2 * B) * (B / L i) ≤
      ∫ t, ∫ s, ‖corr (u i) t s‖ ^ 2 * Θ t * Θ s ∂ν ∂ν := by
    filter_upwards [hLl.eventually_ge_atTop L₀] with i hi
    rw [integral_corr_sq_mul_restrict (u i) hbK]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (Hlow (L i) hi (u i) (hu i)) (by positivity))
    field_simp
  have hmain := tendstoInDistribution_integral_log (ν := ν) (Θ := Θ) hΘ hΘM (l := l) (P := P)
    (F := G) hGm (Ξ := fun i ↦ corr (u i)) (fun i t ↦ corr_self (hKpos i t)) hlaw
    (ε := fun i ↦ B / L i) (fun i ↦ div_pos hB (hL i)) hLinv hsup
    (c := c₀ / (4 * Real.pi ^ 2 * B)) (by
      have := Real.pi_pos
      positivity) hlow
  -- the linear statistics differ from the integrals of `log |f̂|` by constants
  have key (i : ι) := standardized_integral_log_ae_eq (hC' i) (hKpos i) (ha i) hψ hψc (hGn i)
  refine ⟨fun i ↦ (hmain.forall_aemeasurable i).congr (key i), hmain.aemeasurable_limit, ?_⟩
  refine hmain.tendsto.congr fun i ↦ ?_
  exact Subtype.ext (Measure.map_congr (key i))

end RandomZeros
