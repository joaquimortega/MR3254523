/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Zeros
public import RandomZeros.LogCovariance
public import WeightedFock.Integrability
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Mean and variance of the smooth linear statistics

Theorems 1.2 and 1.3 of the paper, for any system with `HasKernelEstimates`.

## Implementation notes

The linear statistic equals, almost surely, a multiple of `∫ Δψ log |f̂|` plus a constant, so its
mean and variance follow from Fubini's theorem and the mean and covariance of `log |f̂(z)|`.
The bound for the variance uses `Li₂(|θ|²) ≤ 2 |θ|`, the inequality
`2 |Δψ(z) Δψ(w)| ≤ Δψ(z)² + Δψ(w)²` and the integral of `|θ(z, ·)|`.

The proofs follow the written ones.  In `integral_norm_corr_le` the constant is vacuous when
`c ≤ 0` or `ε ≤ 0`, since then `HasKernelEstimates` cannot hold.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

universe v

/-- If `HasKernelEstimates` holds, then `K(z, z) > 0`. -/
private theorem re_covKernel_self_pos {φ : ℂ → ℝ} {μ : Measure ℂ} {C c ε : ℝ} {u : ℕ → ℂ → ℂ}
    (hu : HasKernelEstimates φ μ u C c ε) (z : ℂ) : 0 < (covKernel u z z).re :=
  (mul_pos (inv_pos.2 (one_pos.trans_le hu.one_le)) (Real.exp_pos _)).trans_le (hu.le_diag z)

/-- The modulus of the correlation is continuous in both variables. -/
private theorem continuous_norm_corr {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) : Continuous fun q : ℂ × ℂ ↦ ‖corr u q.1 q.2‖ := by
  have h : Continuous fun w ↦ covKernel u w w :=
    hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id)
  refine (hu.continuous_covKernel.div (Complex.continuous_ofReal.comp
    (((Complex.continuous_re.comp (h.comp continuous_fst)).mul
      (Complex.continuous_re.comp (h.comp continuous_snd))).sqrt)) fun q ↦ ?_).norm
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos (hK q.1) (hK q.2))).ne'

/-- The correlation is Hermitian. -/
private theorem conj_corr (u : ℕ → ℂ → ℂ) (z w : ℂ) : conj (corr u z w) = corr u w z := by
  rw [corr, corr, map_div₀, conj_covKernel, Complex.conj_ofReal, mul_comm]

/-- `Δψ` is continuous with compact support and has integral zero. -/
private theorem laplacian_facts {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    Continuous (Δ ψ) ∧ HasCompactSupport (Δ ψ) ∧ ∫ z, Δ ψ z = 0 := by
  have h2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  exact ⟨h2.continuous_laplacian, hψc.laplacian,
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport h2 hψc⟩

section LogNormGaf

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

/-- `log |f̂(z)|` is square integrable. -/
private theorem memLp_log_norm_normGaf (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) (ha : IsGaussianSeq a P) (z : ℂ) :
    MemLp (fun ω ↦ Real.log ‖normGaf u a ω z‖) 2 P := by
  have hlaw := hasLaw_normGaf_apply hu ha (hK z)
  have h := memLp_log_norm_stdComplexGaussian 2 (by simp)
  rw [← hlaw.map_eq] at h
  exact h.comp_of_map hlaw.aemeasurable

/-- `E log |f̂(z)| = -γ / 2`. -/
private theorem integral_log_norm_normGaf (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) (ha : IsGaussianSeq a P) (z : ℂ) :
    ∫ ω, Real.log ‖normGaf u a ω z‖ ∂P = -Real.eulerMascheroniConstant / 2 := by
  rw [← integral_log_norm_stdComplexGaussian]
  exact (hasLaw_normGaf_apply hu ha (hK z)).integral_comp
    (Real.measurable_log.comp measurable_norm).aestronglyMeasurable

/-- `E (log |f̂(z)| log |f̂(w)|) = Li₂(|θ(z, w)|²) / 4 + (γ / 2)²`. -/
private theorem integral_log_normGaf_mul (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) (z w : ℂ) :
    ∫ ω, Real.log ‖normGaf u a ω z‖ * Real.log ‖normGaf u a ω w‖ ∂P =
      dilog (‖corr u z w‖ ^ 2) / 4 + (-Real.eulerMascheroniConstant / 2) ^ 2 := by
  have := ha.isProbabilityMeasure
  set θ := corr u z w with hθ
  have hmat : (Matrix.of fun i j ↦ corr u (![z, w] i) (![z, w] j)) = !![1, θ; conj θ, 1] := by
    have h1 : corr u w z = conj θ := (conj_corr u z w).symm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [corr_self (hK _), h1, ← hθ]
  have hlaw := hasLaw_normGaf hu ha (![z, w])
  rw [hmat] at hlaw
  have hcov := covariance_log_norm (norm_corr_le_one hu.summable z w) hlaw
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hcov
  rw [covariance_eq_sub (memLp_log_norm_normGaf hu hK ha z) (memLp_log_norm_normGaf hu hK ha w),
    integral_log_norm_normGaf hu hK ha, integral_log_norm_normGaf hu hK ha, ← hθ] at hcov
  simp only [Pi.mul_apply] at hcov
  rw [sq (-Real.eulerMascheroniConstant / 2)]
  linarith

end LogNormGaf

/-! ### Integrals of a random field against a test function

`G` is a jointly measurable random field whose values at every point have second moment `M`. -/

section Field

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Ω → ℂ → ℝ} {h : ℂ → ℝ} {M : ℝ}

/-- `h(z) G(ω, z)` is integrable in `(ω, z)` if `h` is integrable. -/
private theorem integrable_mul_field (hGm : Measurable (Function.uncurry G))
    (hmem : ∀ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ z, ∫ ω, G ω z ^ 2 ∂P = M)
    (hh : Measurable h) (hhi : Integrable h) :
    Integrable (fun p : Ω × ℂ ↦ h p.2 * G p.1 p.2) (P.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : Ω × ℂ ↦ h p.2 * G p.1 p.2) (P.prod volume) :=
    ((hh.comp measurable_snd).mul hGm).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨.of_forall fun z ↦ (((hmem z).integrable one_le_two).const_mul (h z) :), ?_⟩
  refine (hhi.norm.mul_const ((1 + M) / 2)).mono' hm.norm.prod_swap.integral_prod_right'
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  simp only [norm_mul]
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hi := (integrable_const (1 : ℝ)).add (hmem z).integrable_sq
  refine (integral_mono ((hmem z).integrable one_le_two).norm (hi.div_const 2)
    fun ω ↦ ?_).trans_eq ?_
  · simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [← sq_abs (G ω z)]
    nlinarith [sq_nonneg (|G ω z| - 1)]
  · simp only [Pi.add_apply]
    rw [integral_div, integral_add (integrable_const _) (hmem z).integrable_sq, hsq,
      integral_const, probReal_univ, one_smul]

/-- `h(z) G(ω, z) h(w) G(ω, w)` is integrable in `(ω, z, w)` if `h` is integrable. -/
private theorem integrable_mul_mul_field (hGm : Measurable (Function.uncurry G))
    (hmem : ∀ z, MemLp (fun ω ↦ G ω z) 2 P) (hsq : ∀ z, ∫ ω, G ω z ^ 2 ∂P = M)
    (hh : Measurable h) (hhi : Integrable h) :
    Integrable (Function.uncurry fun ω (q : ℂ × ℂ) ↦ (h q.1 * G ω q.1) * (h q.2 * G ω q.2))
      (P.prod (volume.prod volume)) := by
  have hHm : Measurable (Function.uncurry fun ω (q : ℂ × ℂ) ↦
      (h q.1 * G ω q.1) * (h q.2 * G ω q.2)) :=
    (((hh.comp (measurable_fst.comp measurable_snd)).mul
      (hGm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))).mul
    ((hh.comp (measurable_snd.comp measurable_snd)).mul
      (hGm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))))
  rw [integrable_prod_iff' hHm.aestronglyMeasurable]
  have hi (q : ℂ × ℂ) : Integrable (fun ω ↦ G ω q.1 * G ω q.2) P :=
    (hmem q.1).integrable_mul (hmem q.2)
  constructor
  · refine .of_forall fun q ↦ ((hi q).const_mul (h q.1 * h q.2)).congr (.of_forall fun ω ↦ ?_)
    simp only [Function.uncurry]
    ring
  · refine ((hhi.norm.mul_prod hhi.norm).mul_const M).mono'
      hHm.aestronglyMeasurable.norm.prod_swap.integral_prod_right' (.of_forall fun q ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have e (ω : Ω) : ‖(h q.1 * G ω q.1) * (h q.2 * G ω q.2)‖ =
        ‖h q.1‖ * ‖h q.2‖ * ‖G ω q.1 * G ω q.2‖ := by
      simp only [norm_mul]
      ring
    simp only [Function.uncurry, e]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hs := (hmem q.1).integrable_sq.add (hmem q.2).integrable_sq
    refine (integral_mono (hi q).norm (hs.div_const 2) fun ω ↦ ?_).trans_eq ?_
    · simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul]
      rw [← sq_abs (G ω q.1), ← sq_abs (G ω q.2)]
      nlinarith [sq_nonneg (|G ω q.1| - |G ω q.2|)]
    · simp only [Pi.add_apply]
      rw [integral_div, integral_add (hmem q.1).integrable_sq (hmem q.2).integrable_sq, hsq,
        hsq, add_self_div_two]

end Field

/-- For `h` continuous with compact support, `∫ h log |f̂| dm` is in `L²(P)`, has mean
`-(γ/2) ∫ h dm` and variance `¼ ∬ h(z) h(w) Li₂(|θ(z, w)|²)`. -/
theorem integral_mul_log_normGaf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ}
    {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {h : ℂ → ℝ} (hh : Continuous h) (hhc : HasCompactSupport h) :
    MemLp (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) 2 P ∧
      ∫ ω, (∫ z, h z * Real.log ‖normGaf u a ω z‖) ∂P =
        -Real.eulerMascheroniConstant / 2 * ∫ z, h z ∧
      variance (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) P =
        4⁻¹ * ∫ z, ∫ w, h z * h w * dilog (‖corr u z w‖ ^ 2) := by
  have := ha.isProbabilityMeasure
  -- a jointly measurable version of `log |f̂|`
  obtain ⟨F, hFm, hF⟩ := exists_measurable_gaf hu ha
  set G : Ω → ℂ → ℝ := fun ω z ↦ Real.log ‖F ω z / (√(covKernel u z z).re : ℂ)‖ with hG
  set γ₀ : ℝ := -Real.eulerMascheroniConstant / 2
  have hKc : Continuous fun z ↦ covKernel u z z :=
    hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id)
  have hGm : Measurable (Function.uncurry G) := by
    have hs : Measurable fun z : ℂ ↦ ((√(covKernel u z z).re : ℝ) : ℂ) :=
      (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hKc).sqrt).measurable
    exact Real.measurable_log.comp (hFm.div (hs.comp measurable_snd)).norm
  have hGn : ∀ᵐ ω ∂P, ∀ z, Real.log ‖normGaf u a ω z‖ = G ω z := by
    filter_upwards [hF] with ω hω z
    simp only [hG, normGaf, hω]
  have hae (z : ℂ) : (fun ω ↦ Real.log ‖normGaf u a ω z‖) =ᵐ[P] fun ω ↦ G ω z :=
    hGn.mono fun ω hω ↦ hω z
  have hmem (z : ℂ) : MemLp (fun ω ↦ G ω z) 2 P :=
    (memLp_log_norm_normGaf hu hK ha z).ae_eq (hae z)
  set M : ℝ := ∫ x, Real.log ‖x‖ ^ 2 ∂stdComplexGaussian with hM
  have hsq (z : ℂ) : ∫ ω, G ω z ^ 2 ∂P = M := by
    rw [hM, ← (hasLaw_normGaf_apply hu ha (hK z)).integral_comp (f := fun x ↦ Real.log ‖x‖ ^ 2)
      ((Real.measurable_log.comp measurable_norm).pow_const 2).aestronglyMeasurable]
    exact integral_congr_ae ((hae z).mono fun ω hω ↦ by simp only [Function.comp, hω])
  have hmean (z : ℂ) : ∫ ω, G ω z ∂P = γ₀ := by
    rw [← integral_congr_ae (hae z), integral_log_norm_normGaf hu hK ha]
  have hprodmean (z w : ℂ) : ∫ ω, G ω z * G ω w ∂P =
      dilog (‖corr u z w‖ ^ 2) / 4 + γ₀ ^ 2 := by
    rw [← integral_log_normGaf_mul hu hK ha z w]
    refine integral_congr_ae (hGn.mono fun ω hω ↦ ?_)
    simp only [hω]
  have hhi : Integrable h := hh.integrable_of_hasCompactSupport hhc
  have h1 := integrable_mul_field hGm hmem hsq hh.measurable hhi
  set H : Ω → ℂ × ℂ → ℝ := fun ω q ↦ (h q.1 * G ω q.1) * (h q.2 * G ω q.2) with hH
  have h2 : Integrable (Function.uncurry H) (P.prod (volume.prod volume)) :=
    integrable_mul_mul_field hGm hmem hsq hh.measurable hhi
  set Y : Ω → ℝ := fun ω ↦ ∫ z, h z * G ω z with hY
  have hYae : (fun ω ↦ ∫ z, h z * Real.log ‖normGaf u a ω z‖) =ᵐ[P] Y := by
    refine hGn.mono fun ω hω ↦ ?_
    simp only [hY, hω]
  have hYm : AEStronglyMeasurable Y P := h1.integral_prod_left.aestronglyMeasurable
  have hYsq (ω : Ω) : Y ω ^ 2 = ∫ q, H ω q ∂volume.prod volume := by
    rw [sq]
    exact (integral_prod_mul (fun z ↦ h z * G ω z) (fun z ↦ h z * G ω z)).symm
  have hYL : MemLp Y 2 P := by
    rw [memLp_two_iff_integrable_sq hYm]
    simp only [hYsq]
    exact h2.integral_prod_left
  have hYmean : ∫ ω, Y ω ∂P = γ₀ * ∫ z, h z := by
    simp only [hY]
    rw [integral_integral_swap (f := fun ω z ↦ h z * G ω z) h1]
    simp only [integral_const_mul, hmean]
    rw [integral_mul_const, mul_comm]
  have hval (q : ℂ × ℂ) : ∫ ω, H ω q ∂P =
      4⁻¹ * (h q.1 * h q.2 * dilog (‖corr u q.1 q.2‖ ^ 2)) + γ₀ ^ 2 * (h q.1 * h q.2) := by
    have e (ω : Ω) : H ω q = h q.1 * h q.2 * (G ω q.1 * G ω q.2) := by
      simp only [hH]
      ring
    simp only [e]
    rw [integral_const_mul, hprodmean]
    ring
  have hhh : Integrable (fun q : ℂ × ℂ ↦ γ₀ ^ 2 * (h q.1 * h q.2)) (volume.prod volume) :=
    (hhi.mul_prod hhi).const_mul _
  have hD : Integrable (fun q : ℂ × ℂ ↦
      4⁻¹ * (h q.1 * h q.2 * dilog (‖corr u q.1 q.2‖ ^ 2))) (volume.prod volume) := by
    refine (h2.integral_prod_right.sub hhh).congr (.of_forall fun q ↦ ?_)
    simp only [Pi.sub_apply, Function.uncurry, hval, add_sub_cancel_right]
  refine ⟨hYL.ae_eq hYae.symm, ?_, ?_⟩
  · rw [integral_congr_ae hYae, hYmean]
  · rw [variance_congr hYae, variance_eq_sub hYL]
    simp only [Pi.pow_apply, hYsq]
    rw [integral_integral_swap (f := H) h2]
    simp only [hval]
    rw [integral_add hD hhh, integral_const_mul, integral_const_mul,
      integral_prod_mul h h, hYmean]
    have hD' : Integrable (fun q : ℂ × ℂ ↦ h q.1 * h q.2 * dilog (‖corr u q.1 q.2‖ ^ 2))
        (volume.prod volume) := by
      refine (hD.const_mul 4).congr (.of_forall fun q ↦ ?_)
      simp only [mul_inv_cancel_left₀ (four_ne_zero (α := ℝ))]
    rw [integral_prod _ hD']
    ring

/-- The Edelman–Kostlan formula: `E ∫ ψ dn = (4π)⁻¹ ∫ Δψ log K(z, z) dm`. -/
theorem integral_integral_zeroMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    MemLp (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) 2 P ∧
      ∫ ω, (∫ z, ψ z ∂zeroMeasure (gaf u a ω)) ∂P =
        (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
  have := ha.isProbabilityMeasure
  obtain ⟨hc, hcs, h0⟩ := laplacian_facts hψ hψc
  obtain ⟨hL, hE, -⟩ := integral_mul_log_normGaf hu hK ha hc hcs
  have hae := ae_integral_zeroMeasure_gaf hu hK ha hψ hψc
  have hL' := (hL.const_mul (2 * Real.pi)⁻¹).add (memLp_const (p := 2)
    ((4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re))
  refine ⟨hL'.ae_eq (hae.mono fun ω hω ↦ hω.symm), ?_⟩
  rw [integral_congr_ae hae, integral_add ((hL.integrable one_le_two).const_mul _)
    (integrable_const _), integral_const_mul, hE, h0, integral_const, probReal_univ, one_smul]
  ring

/-- The variance of a smooth linear statistic. -/
theorem variance_integral_zeroMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ} (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    variance (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P =
      (16 * Real.pi ^ 2)⁻¹ * ∫ z, ∫ w, Δ ψ z * Δ ψ w * dilog (‖corr u z w‖ ^ 2) := by
  have := ha.isProbabilityMeasure
  obtain ⟨hc, hcs, -⟩ := laplacian_facts hψ hψc
  obtain ⟨hL, -, hV⟩ := integral_mul_log_normGaf hu hK ha hc hcs
  have hae := ae_integral_zeroMeasure_gaf hu hK ha hψ hψc
  rw [variance_congr hae, variance_add_const (hL.aestronglyMeasurable.const_mul _),
    variance_const_mul, hV]
  ring

/-- Theorem 1.2 (a), for one weight. -/
theorem abs_integral_integral_zeroMeasure_sub_le {φ : ℂ → ℝ} {μ : Measure ℂ} {C c ε : ℝ}
    {u : ℕ → ℂ → ℂ} (hφ : IsDoublingWeight φ μ) (hu : HasKernelEstimates φ μ u C c ε)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} (ha : IsGaussianSeq a P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    |∫ ω, (∫ z, ψ z ∂zeroMeasure (gaf u a ω)) ∂P - (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ| ≤
      Real.log C * ∫ z, |Δ ψ z| := by
  have hg := hu.isGAFSystem hφ
  have hC : 0 < C := one_pos.trans_le hu.one_le
  have hK := re_covKernel_self_pos hu
  obtain ⟨hc, hcs, -⟩ := laplacian_facts hψ hψc
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hlK : Continuous fun z ↦ Real.log (covKernel u z z).re :=
    (Complex.continuous_re.comp
      (hg.continuous_covKernel.comp (continuous_id.prodMk continuous_id))).log
      fun z ↦ (hK z).ne'
  have hbd (z : ℂ) : |Real.log (covKernel u z z).re - 2 * φ z| ≤ Real.log C := by
    have h1 := Real.log_le_log (mul_pos (inv_pos.2 hC) (Real.exp_pos _)) (hu.le_diag z)
    have h2 := Real.log_le_log (hK z) (hu.diag_le z)
    rw [Real.log_mul (inv_ne_zero hC.ne') (Real.exp_ne_zero _), Real.log_inv,
      Real.log_exp] at h1
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp] at h2
    rw [abs_le]
    constructor <;> linarith
  have i1 : Integrable fun z ↦ Δ ψ z * Real.log (covKernel u z z).re :=
    (hc.mul hlK).integrable_of_hasCompactSupport hcs.mul_right
  have i2 : Integrable fun z ↦ φ z * Δ ψ z :=
    (hφc.mul hc).integrable_of_hasCompactSupport hcs.mul_left
  have hμψ : ∫ z, ψ z ∂μ = ∫ z, φ z * Δ ψ z :=
    (hφ.weight.integral_mul_laplacian ψ hψ hψc (subset_univ _)).symm
  have hdiff : (4 * Real.pi)⁻¹ * (∫ z, Δ ψ z * Real.log (covKernel u z z).re) -
      (2 * Real.pi)⁻¹ * ∫ z, ψ z ∂μ =
      (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * (Real.log (covKernel u z z).re - 2 * φ z) := by
    have e : (fun z ↦ Δ ψ z * (Real.log (covKernel u z z).re - 2 * φ z)) =
        fun z ↦ Δ ψ z * Real.log (covKernel u z z).re - 2 * (φ z * Δ ψ z) := by
      funext z
      ring
    rw [hμψ, e, integral_sub i1 (i2.const_mul 2), integral_const_mul]
    ring
  rw [(integral_integral_zeroMeasure hg hK ha hψ hψc).2, hdiff, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (4 * Real.pi)⁻¹)]
  have h1 : |∫ z, Δ ψ z * (Real.log (covKernel u z z).re - 2 * φ z)| ≤
      Real.log C * ∫ z, |Δ ψ z| := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le
      ((hc.integrable_of_hasCompactSupport hcs).abs.const_mul _) (.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbd z) (abs_nonneg _)
  have h4 : (4 * Real.pi)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  exact (mul_le_of_le_one_left (abs_nonneg _) h4).trans h1

/-- The correlation is integrable in each variable, and `∫ |θ(z, w)| dm(w) ≤ C' ρ(z)²`, with `C'`
depending only on the constants. -/
theorem integral_norm_corr_le (Cd : ℝ≥0) (C c ε : ℝ) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε → ∀ z,
      (Integrable fun w ↦ ‖corr u z w‖) ∧ ∫ w, ‖corr u z w‖ ≤ C' * massRadius μ z ^ 2 := by
  by_cases h : 0 < ε ∧ 0 < c
  swap
  · exact ⟨1, one_pos, fun φ μ _ _ u hu _ ↦ absurd ⟨hu.pos_ε, hu.pos_c⟩ h⟩
  obtain ⟨hε, hc⟩ := h
  obtain ⟨K, hK, Hρ⟩ := massRadius_rpow_mul_exp_le Cd hε hc 2
  obtain ⟨C₂, hC₂, H27⟩ := lemma2_7 Cd (k := 0) hε (half_pos hc) le_rfl
  refine ⟨max C 1 * K * C₂, by positivity, fun φ μ hφ hμ u hu z ↦ ?_⟩
  have hD := hφ.isDoublingMeasure hμ
  have hg := hu.isGAFSystem hφ
  have hC : 0 < C := one_pos.trans_le hu.one_le
  have hcont : Continuous fun w ↦ ‖corr u z w‖ :=
    (continuous_norm_corr hg (re_covKernel_self_pos hu)).comp
      (continuous_const.prodMk continuous_id)
  have hρm : Measurable (massRadius μ) := (continuous_massRadius μ).measurable
  set g : ℂ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (Real.exp (-(c / 2 * phiDist μ w z ^ ε))) with hg'
  have hρz := hD.massRadius_pos z
  have hpt (w : ℂ) : ENNReal.ofReal ‖corr u z w‖ ≤
      ENNReal.ofReal (C * K * massRadius μ z ^ 2) *
        (ENNReal.ofReal ((massRadius μ w ^ 2)⁻¹) * g w) := by
    have hρw := hD.massRadius_pos w
    rw [hg', ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ((hu.norm_corr_le z w).trans ?_)
    have h := Hρ μ hD z w
    rw [Real.rpow_two, Real.rpow_two, phiDist_comm μ z w] at h
    rw [phiDist_comm μ z w]
    rw [show C * K * massRadius μ z ^ 2 * ((massRadius μ w ^ 2)⁻¹ *
        Real.exp (-(c / 2 * phiDist μ w z ^ ε))) =
      C * (K * massRadius μ z ^ 2 * Real.exp (-(c / 2 * phiDist μ w z ^ ε))) /
        massRadius μ w ^ 2 by ring, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hC.le)
    ring
  have hlint : ∫⁻ w, ENNReal.ofReal ‖corr u z w‖ ≤
      ENNReal.ofReal (max C 1 * K * C₂ * massRadius μ z ^ 2) := by
    have h27 := (H27 μ hD z).2
    simp only [Real.rpow_zero, one_mul, mul_one] at h27
    rw [sigmaMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable₀] at h27
    rotate_left
    · exact ((hρm.pow_const 2).inv.ennreal_ofReal).aemeasurable
    · exact .of_forall fun _ ↦ ENNReal.ofReal_lt_top
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right h27 _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : C * K * C₂ * massRadius μ z ^ 2 ≤ max C 1 * K * C₂ * massRadius μ z ^ 2 := by
      gcongr
      exact le_max_left _ _
    linarith
  have hint : Integrable fun w ↦ ‖corr u z w‖ := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ norm_nonneg _)]
    exact hlint.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ norm_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hlint

/-- Theorem 1.3, upper bound, for one weight. -/
theorem variance_integral_zeroMeasure_le (Cd : ℝ≥0) (C c ε : ℝ) : ∃ C' : ℝ, 0 < C' ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates φ μ u C c ε →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) (a : ℕ → Ω → ℂ), IsGaussianSeq a P →
    ∀ ψ : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
      variance (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P ≤
        C' * ∫ z, Δ ψ z ^ 2 * massRadius μ z ^ 2 := by
  obtain ⟨C₁, hC₁, H⟩ := integral_norm_corr_le Cd C c ε
  refine ⟨C₁, hC₁, fun φ μ hφ hμ u hu Ω _ P a ha ψ hψ hψc ↦ ?_⟩
  have hg := hu.isGAFSystem hφ
  have hK := re_covKernel_self_pos hu
  obtain ⟨hc, hcs, -⟩ := laplacian_facts hψ hψc
  rw [variance_integral_zeroMeasure hg hK ha hψ hψc]
  set b : ℂ → ℝ := Δ ψ
  have hρc := continuous_massRadius μ
  have hb2 : Integrable fun z ↦ b z ^ 2 :=
    (hc.pow 2).integrable_of_hasCompactSupport (by rw [sq]; exact hcs.mul_right)
  have hbρ : Integrable fun z ↦ b z ^ 2 * massRadius μ z ^ 2 :=
    ((hc.pow 2).mul (hρc.pow 2)).integrable_of_hasCompactSupport
      (by rw [sq (Δ ψ)]; exact hcs.mul_right.mul_right)
  set F : ℂ × ℂ → ℝ := fun q ↦ b q.1 ^ 2 * ‖corr u q.1 q.2‖ with hF
  have hcorr := continuous_norm_corr hg hK
  have hFm : AEStronglyMeasurable F (volume.prod volume) :=
    (((hc.comp continuous_fst).pow 2).mul hcorr).aestronglyMeasurable
  have hFi : Integrable F (volume.prod volume) := by
    rw [integrable_prod_iff hFm]
    refine ⟨.of_forall fun z ↦ ((H φ μ hφ hμ u hu z).1.const_mul (b z ^ 2)), ?_⟩
    refine (hbρ.const_mul C₁).mono' hFm.norm.integral_prod_right' (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have e (w : ℂ) : ‖F (z, w)‖ = b z ^ 2 * ‖corr u z w‖ := Real.norm_of_nonneg (by positivity)
    simp only [e]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (H φ μ hφ hμ u hu z).2 (sq_nonneg _)).trans_eq (by ring)
  have hFint : ∫ q, F q ∂volume.prod volume ≤ C₁ * ∫ z, b z ^ 2 * massRadius μ z ^ 2 := by
    rw [integral_prod _ hFi, ← integral_const_mul]
    refine integral_mono hFi.integral_prod_left (hbρ.const_mul _) fun z ↦ ?_
    simp only [hF]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (H φ μ hφ hμ u hu z).2 (sq_nonneg _)).trans_eq (by ring)
  have hsymm (z w : ℂ) : ‖corr u w z‖ = ‖corr u z w‖ := by
    rw [← conj_corr u z w, RCLike.norm_conj]
  have hGi : Integrable (fun q ↦ F q + F q.swap) (volume.prod volume) := hFi.add hFi.swap
  have hGint : ∫ q, F q + F q.swap ∂volume.prod volume ≤
      2 * (C₁ * ∫ z, b z ^ 2 * massRadius μ z ^ 2) := by
    rw [integral_add hFi (by exact hFi.swap), integral_prod_swap F]
    linarith
  have hbound (z w : ℂ) : ‖b z * b w * dilog (‖corr u z w‖ ^ 2)‖ ≤ F (z, w) + F (w, z) := by
    have h1 := norm_corr_le_one hg.summable z w
    have h0 := norm_nonneg (corr u z w)
    obtain ⟨hd1, hd2⟩ := dilog_bounds (sq_nonneg ‖corr u z w‖) (pow_le_one₀ h0 h1)
    have hd0 : 0 ≤ dilog (‖corr u z w‖ ^ 2) := (sq_nonneg _).trans hd1
    have hd : dilog (‖corr u z w‖ ^ 2) ≤ 2 * ‖corr u z w‖ :=
      hd2.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one h0 h1 two_ne_zero) zero_le_two)
    have hbb : |b z| * |b w| ≤ (b z ^ 2 + b w ^ 2) / 2 := by
      rw [← sq_abs (b z), ← sq_abs (b w)]
      nlinarith [sq_nonneg (|b z| - |b w|)]
    simp only [hF, hsymm z w]
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_of_nonneg hd0]
    refine (mul_le_mul hbb hd hd0 (by positivity)).trans_eq ?_
    ring
  have hmain : ‖∫ z, ∫ w, b z * b w * dilog (‖corr u z w‖ ^ 2)‖ ≤
      ∫ q, F q + F q.swap ∂volume.prod volume := by
    rw [integral_prod _ hGi]
    refine norm_integral_le_of_norm_le hGi.integral_prod_left (.of_forall fun z ↦ ?_)
    have hi : Integrable fun w ↦ F (z, w) + F (w, z) := by
      refine ((H φ μ hφ hμ u hu z).1.const_mul (b z ^ 2)).add ?_
      have hm : Continuous fun w ↦ F (w, z) :=
        (hc.pow 2).mul (hcorr.comp (continuous_id.prodMk continuous_const))
      refine hb2.mono' hm.aestronglyMeasurable (.of_forall fun w ↦ ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (sq_nonneg _) (norm_corr_le_one hg.summable _ _)
    exact norm_integral_le_of_norm_le hi (.of_forall fun w ↦ hbound z w)
  have hI : ∫ z, ∫ w, b z * b w * dilog (‖corr u z w‖ ^ 2) ≤
      2 * (C₁ * ∫ z, b z ^ 2 * massRadius μ z ^ 2) :=
    (Real.le_norm_self _).trans (hmain.trans hGint)
  have hnn : 0 ≤ C₁ * ∫ z, b z ^ 2 * massRadius μ z ^ 2 :=
    mul_nonneg hC₁.le (integral_nonneg fun z ↦ by positivity)
  have h16 : (16 * Real.pi ^ 2)⁻¹ ≤ 2⁻¹ :=
    inv_anti₀ two_pos (by nlinarith [Real.pi_gt_three])
  refine (mul_le_mul_of_nonneg_left hI (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right h16 (mul_nonneg zero_le_two hnn)).trans_eq ?_
  rw [inv_mul_cancel_left₀ two_ne_zero]

end RandomZeros
