/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.CanonicalKernel.Bound
public import WeightedFock.SolutionKernel

/-!
# Polynomial weights: admissible data and the decay of the kernels

For the second part of Theorem 1.2 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the
Bergman kernel of the weighted Fock space*, J. Geom. Anal. **19** (2009), one needs to know that the
integrals which define the Bergman projection of `kernelOp φ G f` converge absolutely.  Here:

* admissible data (`IsAdmissible`) are integrable against all large negative powers of `1 + |ζ|`,
  and are closed under differences and changes on null sets;
* the integral of a solution kernel `‖G(·, ζ)‖` against a large negative power of `1 + |ξ|` decays
  polynomially in `ζ`;
* `K(z, ·) e^{-φ}` decays faster than any power, locally uniformly in `z`.

The decay comes from `exp(-d_φ^ε)`, which dominates all negative powers of `1 + |z - ξ| / ρ(z)`,
and from the fact that `ρ(ζ)` grows strictly slower than `|ζ|`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}

/-- The function `ζ ↦ (1 + ‖ζ‖) ^ s` is continuous. -/
theorem continuous_one_add_norm_rpow (s : ℝ) : Continuous fun ζ : ℂ ↦ (1 + ‖ζ‖) ^ s :=
  (continuous_const.add continuous_norm).rpow_const fun ζ ↦
    Or.inl (add_pos_of_pos_of_nonneg one_pos (norm_nonneg ζ)).ne'

private theorem norm_mul_weight (f : ℂ → ℂ) (M : ℝ) (ζ : ℂ) :
    ‖f ζ * ((Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M) : ℝ) : ℂ)‖ =
      ‖f ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]

/-- Admissible data are a.e. strongly measurable. -/
theorem IsAdmissible.aestronglyMeasurable (hφ : Continuous φ) {f : ℂ → ℂ}
    (hf : IsAdmissible φ f) : AEStronglyMeasurable f volume :=
  (hf.locallyIntegrable hφ).aestronglyMeasurable

/-- `‖f‖ e^{-φ} (1 + |ζ|)^{-N}` is a.e. strongly measurable if `f` is. -/
theorem aestronglyMeasurable_norm_mul_weight (hφ : Continuous φ) {f : ℂ → ℂ}
    (hf : AEStronglyMeasurable f volume) (N : ℝ) :
    AEStronglyMeasurable (fun ζ ↦ ‖f ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-N)) volume :=
  (hf.norm.mul (Real.continuous_exp.comp hφ.neg).aestronglyMeasurable).mul
    (continuous_one_add_norm_rpow _).aestronglyMeasurable

/-- An admissible function is integrable against all large negative powers of `1 + |ζ|`. -/
theorem IsAdmissible.exists_integrable (hφ : Continuous φ) {f : ℂ → ℂ} (hf : IsAdmissible φ f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ N, M ≤ N →
      Integrable fun ζ ↦ ‖f ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-N) := by
  have hfm := hf.aestronglyMeasurable hφ
  obtain ⟨M, hM⟩ := hf
  refine ⟨max M 0, le_max_right _ _, fun N hN ↦ ?_⟩
  have h := hM.norm
  simp only [norm_mul_weight] at h
  refine h.mono' (aestronglyMeasurable_norm_mul_weight hφ hfm N) (.of_forall fun ζ ↦ ?_)
  · rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left
      (appendix_one_add_rpow_neg_le (norm_nonneg _) ((le_max_left _ _).trans hN)) (by positivity)

/-- The criterion of admissibility by the integral of the norm. -/
theorem isAdmissible_of_integrable (hφ : Continuous φ) {f : ℂ → ℂ}
    (hfm : AEStronglyMeasurable f volume) {M : ℝ}
    (hf : Integrable fun ζ ↦ ‖f ζ‖ * Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M)) :
    IsAdmissible φ f := by
  refine ⟨M, hf.mono' (hfm.mul ?_) (.of_forall fun ζ ↦ (norm_mul_weight f M ζ).le)⟩
  exact (Complex.continuous_ofReal.comp
    ((Real.continuous_exp.comp hφ.neg).mul (continuous_one_add_norm_rpow _))).aestronglyMeasurable

/-- The difference of two admissible functions is admissible. -/
theorem IsAdmissible.sub (hφ : Continuous φ) {f g : ℂ → ℂ} (hf : IsAdmissible φ f)
    (hg : IsAdmissible φ g) : IsAdmissible φ (f - g) := by
  obtain ⟨M, -, hM⟩ := hf.exists_integrable hφ
  obtain ⟨M', -, hM'⟩ := hg.exists_integrable hφ
  have hm := (hf.aestronglyMeasurable hφ).sub (hg.aestronglyMeasurable hφ)
  refine isAdmissible_of_integrable hφ hm (M := max M M') ?_
  refine ((hM _ (le_max_left M M')).add (hM' _ (le_max_right M M'))).mono'
    (aestronglyMeasurable_norm_mul_weight hφ hm _) (.of_forall fun ζ ↦ ?_)
  · rw [Real.norm_of_nonneg (by positivity), Pi.add_apply, ← add_mul, ← add_mul]
    gcongr
    exact norm_sub_le _ _

/-- Admissibility only depends on the class modulo null sets. -/
theorem IsAdmissible.congr_ae {f g : ℂ → ℂ} (hf : IsAdmissible φ f) (h : f =ᵐ[volume] g) :
    IsAdmissible φ g := by
  obtain ⟨M, hM⟩ := hf
  exact ⟨M, hM.congr (h.mono fun ζ hζ ↦ by simp only [hζ])⟩

/-- `ρ` grows strictly slower than `|ζ|`. -/
private theorem exists_one_add_massRadius_le (h : IsDoublingMeasure μ Cd) :
    ∃ C β : ℝ, 0 < C ∧ 0 ≤ β ∧ β < 1 ∧ ∀ ζ : ℂ, 1 + massRadius μ ζ ≤ C * (1 + ‖ζ‖) ^ β := by
  obtain ⟨C₀, η, β, hC₀, -, hβ, hβ1, H⟩ := remark1_five h
  have h0 := h.massRadius_pos 0
  refine ⟨C₀ + massRadius μ 0 + 2, β, by positivity, hβ.le, hβ1, fun ζ ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ (1 + ‖ζ‖) ^ β :=
    Real.one_le_rpow (le_add_of_nonneg_right (norm_nonneg _)) hβ.le
  rcases lt_or_ge 1 ‖ζ‖ with hz | hz
  · have h2 : massRadius μ ζ ≤ C₀ * (1 + ‖ζ‖) ^ β :=
      (H ζ hz).2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) (by linarith) hβ.le) hC₀.le)
    nlinarith
  · have h2 := (h.lipschitzWith_massRadius).dist_le_mul ζ 0
    rw [NNReal.coe_one, one_mul, dist_zero_right, Real.dist_eq] at h2
    have h3 := (le_abs_self _).trans h2
    nlinarith

/-- `1 + |b| ≤ (1 + |a|) (1 + |a - b|)`. -/
private theorem one_add_norm_le_mul_one_add_dist (a b : ℂ) :
    1 + ‖b‖ ≤ (1 + ‖a‖) * (1 + dist a b) := by
  have : ‖b‖ ≤ ‖a‖ + dist a b := by
    rw [dist_comm, dist_eq_norm]
    exact norm_le_norm_add_norm_sub' b a
  nlinarith [norm_nonneg a, dist_nonneg (x := a) (y := b)]

/-- `1 + |z - ξ| ≤ (1 + ρ(z)) (1 + |z - ξ| / ρ(z))`. -/
private theorem one_add_dist_le_mul_qdist (h : IsDoublingMeasure μ Cd) (z ξ : ℂ) :
    1 + dist z ξ ≤ (1 + massRadius μ z) * (1 + qdist μ z ξ) := by
  have hρ := h.massRadius_pos z
  have e : massRadius μ z * qdist μ z ξ = dist z ξ := mul_div_cancel₀ _ hρ.ne'
  have : 0 ≤ qdist μ z ξ := div_nonneg dist_nonneg hρ.le
  nlinarith

/-- A negative power of `1 + q` is bounded by the same power of `1 + |ξ|`. -/
theorem one_add_qdist_rpow_neg_le (h : IsDoublingMeasure μ Cd) (z ξ : ℂ) {N : ℝ} (hN : 0 ≤ N) :
    (1 + qdist μ z ξ) ^ (-N) ≤
      ((1 + ‖z‖) * (1 + massRadius μ z)) ^ N * (1 + ‖ξ‖) ^ (-N) := by
  have hρ := h.massRadius_pos z
  have hq : 0 ≤ qdist μ z ξ := div_nonneg dist_nonneg hρ.le
  refine rpow_neg_le_mul_rpow_neg (by positivity) (by positivity) (by positivity) ?_ hN
  rw [mul_assoc]
  exact (one_add_norm_le_mul_one_add_dist z ξ).trans
    (mul_le_mul_of_nonneg_left (one_add_dist_le_mul_qdist h z ξ) (by positivity))

/-- The weight at `ξ` is bounded by the weight at `ζ` times a power of `1 + q`, where
`q = |ζ - ξ| / ρ(ζ)`. -/
private theorem one_add_norm_rpow_neg_le_mul_qdist (h : IsDoublingMeasure μ Cd) (ζ ξ : ℂ) {N : ℝ}
    (hN : 0 ≤ N) :
    (1 + ‖ξ‖) ^ (-N) ≤
      (1 + ‖ζ‖) ^ (-N) * ((1 + massRadius μ ζ) ^ N * (1 + qdist μ ζ ξ) ^ N) := by
  have hρ := h.massRadius_pos ζ
  have hq : 0 ≤ qdist μ ζ ξ := div_nonneg dist_nonneg hρ.le
  have h1 : 1 + ‖ζ‖ ≤ (1 + massRadius μ ζ) * (1 + qdist μ ζ ξ) * (1 + ‖ξ‖) := by
    rw [mul_comm _ (1 + ‖ξ‖)]
    refine (one_add_norm_le_mul_one_add_dist ξ ζ).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [dist_comm]
    exact one_add_dist_le_mul_qdist h ζ ξ
  rw [← Real.mul_rpow (by positivity) (by positivity), mul_comm ((1 + ‖ζ‖) ^ (-N))]
  exact rpow_neg_le_mul_rpow_neg (by positivity) (by positivity) (by positivity) h1 hN

/-- The pointwise bound behind `exists_lintegral_weight_kernel_le`: the integrand is dominated by a
multiple of the integrand of the column integral. -/
private theorem one_add_norm_rpow_neg_mul_norm_kernel_le (h : IsDoublingMeasure μ Cd)
    {G : ℂ → ℂ → ℂ} {C₂ C₃ N ε : ℝ} (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hN : 0 ≤ N) {ζ ξ : ℂ}
    (hG : ‖G ξ ζ‖ ≤ C₂ * (dist ξ ζ)⁻¹ * Real.exp (-(1 / 2 * phiDist μ ξ ζ ^ ε)))
    (hdecay : Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ ε)) ≤ C₃ * (1 + qdist μ ζ ξ) ^ (-N)) :
    (1 + ‖ξ‖) ^ (-N) * ‖G ξ ζ‖ ≤
      (1 + ‖ζ‖) ^ (-N) * (1 + massRadius μ ζ) ^ N * (C₂ * C₃) * massRadius μ ζ *
        ((dist ξ ζ)⁻¹ * Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ ε)) /
          min (massRadius μ ξ) (massRadius μ ζ)) := by
  have hρ := h.massRadius_pos ζ
  have hρξ := h.massRadius_pos ξ
  have hw := one_add_norm_rpow_neg_le_mul_qdist h ζ ξ hN
  set q := qdist μ ζ ξ
  have hq0 : 0 ≤ q := div_nonneg dist_nonneg hρ.le
  set d := phiDist μ ξ ζ
  have hk : ‖G ξ ζ‖ ≤ C₂ * (dist ξ ζ)⁻¹ *
      (C₃ * (1 + q) ^ (-N) * Real.exp (-(1 / 4 * d ^ ε))) := by
    refine hG.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₂.le (inv_nonneg.2 dist_nonneg)))
    have e : Real.exp (-(1 / 2 * d ^ ε)) =
        Real.exp (-(1 / 4 * d ^ ε)) * Real.exp (-(1 / 4 * d ^ ε)) := by
      rw [← Real.exp_add]; ring_nf
    rw [e]
    exact mul_le_mul_of_nonneg_right hdecay (Real.exp_pos _).le
  have hmin : 1 ≤ massRadius μ ζ / min (massRadius μ ξ) (massRadius μ ζ) := by
    rw [one_le_div (lt_min hρξ hρ)]
    exact min_le_right _ _
  set E := (dist ξ ζ)⁻¹ * Real.exp (-(1 / 4 * d ^ ε)) with hE
  have hE0 : 0 ≤ E := mul_nonneg (inv_nonneg.2 dist_nonneg) (Real.exp_pos _).le
  have hcancel : (1 + q) ^ N * (1 + q) ^ (-N) = 1 := by
    rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  calc (1 + ‖ξ‖) ^ (-N) * ‖G ξ ζ‖
      ≤ ((1 + ‖ζ‖) ^ (-N) * ((1 + massRadius μ ζ) ^ N * (1 + q) ^ N)) *
          (C₂ * (dist ξ ζ)⁻¹ * (C₃ * (1 + q) ^ (-N) * Real.exp (-(1 / 4 * d ^ ε)))) :=
        mul_le_mul hw hk (norm_nonneg _) (by positivity)
    _ = (1 + ‖ζ‖) ^ (-N) * (1 + massRadius μ ζ) ^ N * (C₂ * C₃) * E *
          ((1 + q) ^ N * (1 + q) ^ (-N)) := by rw [hE]; ring
    _ = (1 + ‖ζ‖) ^ (-N) * (1 + massRadius μ ζ) ^ N * (C₂ * C₃) * E := by
        rw [hcancel, mul_one]
    _ ≤ (1 + ‖ζ‖) ^ (-N) * (1 + massRadius μ ζ) ^ N * (C₂ * C₃) * E *
          (massRadius μ ζ / min (massRadius μ ξ) (massRadius μ ζ)) :=
        le_mul_of_one_le_right (mul_nonneg (by positivity) hE0) hmin
    _ = _ := by ring

/-- The integral in the first variable of a solution kernel against a large negative power of
`1 + |ξ|` decays polynomially in the second variable. -/
theorem exists_lintegral_weight_kernel_le (h : IsDoublingMeasure μ Cd) {C ε : ℝ} (hC : 0 < C)
    (hε : 0 < ε) {G : ℂ → ℂ → ℂ} (hG : HasKernelBound μ C ε G) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N C' : ℝ, 0 ≤ N ∧ 0 ≤ C' ∧ ∀ ζ : ℂ,
      ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖) ^ (-N) * ‖G ξ ζ‖) ≤
        ENNReal.ofReal (C' * (1 + ‖ζ‖) ^ (-M)) := by
  obtain ⟨B, β, hB, hβ, hβ1, hρB⟩ := exists_one_add_massRadius_le h
  set N : ℝ := (M + β) / (1 - β)
  have h1β : 0 < 1 - β := by linarith
  have hN : 0 ≤ N := div_nonneg (by linarith) h1β.le
  have hNM : -N + β * (N + 1) = -M := by
    have : N * (1 - β) = M + β := div_mul_cancel₀ _ h1β.ne'
    linear_combination -this
  obtain ⟨C₂, hC₂, H₂⟩ := HasKernelBound.exists_le Cd hC hε
  obtain ⟨C₃, hC₃, H₃⟩ := exp_neg_phiDist_le Cd hε (show (0 : ℝ) < 1 / 4 by norm_num) N
  obtain ⟨A, hA, H₄⟩ := exists_lintegral_column_le Cd hε (show (0 : ℝ) < 1 / 4 by norm_num)
  refine ⟨N, C₂ * C₃ * A * B ^ (N + 1), hN, by positivity, fun ζ ↦ ?_⟩
  have hρ := h.massRadius_pos ζ
  set D : ℝ := (1 + ‖ζ‖) ^ (-N) * (1 + massRadius μ ζ) ^ N * (C₂ * C₃) * massRadius μ ζ
    with hD
  have hD0 : 0 ≤ D := by positivity
  have key : ∀ᵐ ξ : ℂ, ENNReal.ofReal ((1 + ‖ξ‖) ^ (-N) * ‖G ξ ζ‖) ≤
      ENNReal.ofReal D * ENNReal.ofReal ((dist ξ ζ)⁻¹ *
        Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ ε)) / min (massRadius μ ξ) (massRadius μ ζ)) := by
    filter_upwards [volume.ae_ne ζ] with ξ hξ
    rw [← ENNReal.ofReal_mul hD0]
    exact ENNReal.ofReal_le_ofReal (one_add_norm_rpow_neg_mul_norm_kernel_le h hC₂ hC₃ hN
      (H₂ μ h G hG ξ ζ hξ) (H₃ μ h ξ ζ).2)
  refine (lintegral_mono_ae key).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (H₄ μ h ζ) _).trans ?_
  rw [← ENNReal.ofReal_mul hD0]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 + massRadius μ ζ) ^ N * massRadius μ ζ ≤ (1 + massRadius μ ζ) ^ (N + 1) := by
    rw [Real.rpow_add_one (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (1 + massRadius μ ζ) ^ (N + 1) ≤ B ^ (N + 1) * (1 + ‖ζ‖) ^ (β * (N + 1)) := by
    rw [Real.rpow_mul (by positivity), ← Real.mul_rpow hB.le (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (hρB ζ) (by linarith)
  have h3 : (1 + ‖ζ‖) ^ (-N) * (1 + ‖ζ‖) ^ (β * (N + 1)) = (1 + ‖ζ‖) ^ (-M) := by
    rw [← Real.rpow_add (by positivity), hNM]
  calc D * A = C₂ * C₃ * A * ((1 + ‖ζ‖) ^ (-N) *
        ((1 + massRadius μ ζ) ^ N * massRadius μ ζ)) := by rw [hD]; ring
    _ ≤ C₂ * C₃ * A * ((1 + ‖ζ‖) ^ (-N) *
        (B ^ (N + 1) * (1 + ‖ζ‖) ^ (β * (N + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity))
          (by positivity)
    _ = C₂ * C₃ * A * B ^ (N + 1) * (1 + ‖ζ‖) ^ (-M) := by rw [← h3]; ring

/-- The Bergman kernel `K(z, ξ) e^{-φ(ξ)}` decays faster than any power of `1 + |ξ|`, locally
uniformly in `z`. -/
theorem exists_norm_bergmanKernel_le (hφ : IsDoublingWeight φ μ) {K : ℂ → ℂ → ℂ}
    (hK : IsBergmanKernel φ K) {N : ℝ} (hN : 0 ≤ N) :
    ∃ B : ℂ → ℝ, Continuous B ∧ (∀ z, 0 ≤ B z) ∧
      ∀ z ξ, ‖K z ξ‖ * Real.exp (-φ ξ) ≤ B z * (1 + ‖ξ‖) ^ (-N) := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have h := hφ.isDoublingMeasure hd
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨C₁, ε, hC₁, hε, -, H₁⟩ := theorem1_1_phiDist Cd
  obtain ⟨C₂, hC₂, H₂⟩ := massRadius_rpow_mul_exp_le Cd hε one_pos (-1)
  obtain ⟨C₃, hC₃, H₃⟩ := exp_neg_phiDist_le Cd hε (show (0 : ℝ) < 1 / 2 by norm_num) N
  refine ⟨fun z ↦ C₁ * C₂ * C₃ * (massRadius μ z)⁻¹ * (massRadius μ z)⁻¹ * Real.exp (φ z) *
    ((1 + ‖z‖) * (1 + massRadius μ z)) ^ N, ?_, fun z ↦ ?_, fun z ξ ↦ ?_⟩
  · have hρc := continuous_massRadius_any μ
    have hρi := hρc.inv₀ fun z ↦ (h.massRadius_pos z).ne'
    refine ((((continuous_const.mul hρi).mul hρi).mul
      (Real.continuous_exp.comp hφc)).mul ?_)
    exact ((continuous_const.add continuous_norm).mul
      (continuous_const.add hρc)).rpow_const fun _ ↦ Or.inr hN
  · have := h.massRadius_pos z
    positivity
  · have hρz := h.massRadius_pos z
    have hρξ := h.massRadius_pos ξ
    set d := phiDist μ z ξ with hddef
    have h1 : ‖K z ξ‖ * Real.exp (-φ ξ) ≤
        C₁ * (massRadius μ z)⁻¹ * Real.exp (φ z) * ((massRadius μ ξ)⁻¹ * Real.exp (-d ^ ε)) := by
      refine (mul_le_mul_of_nonneg_right (H₁ φ μ hφ hd K hK z ξ) (Real.exp_pos _).le).trans_eq ?_
      rw [← hddef, Real.exp_add, Real.exp_neg, Real.exp_neg]
      field_simp
    have h2 : (massRadius μ ξ)⁻¹ * Real.exp (-d ^ ε) ≤
        C₂ * (massRadius μ z)⁻¹ * Real.exp (-(1 / 2 * d ^ ε)) := by
      have := H₂ μ h z ξ
      rwa [Real.rpow_neg_one, Real.rpow_neg_one, one_mul, ← hddef] at this
    have h3 : Real.exp (-(1 / 2 * d ^ ε)) ≤
        C₃ * (((1 + ‖z‖) * (1 + massRadius μ z)) ^ N * (1 + ‖ξ‖) ^ (-N)) :=
      (H₃ μ h z ξ).1.trans
        (mul_le_mul_of_nonneg_left (one_add_qdist_rpow_neg_le h z ξ hN) hC₃.le)
    refine h1.trans ?_
    refine (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
      (by positivity))) (by positivity)).trans_eq ?_
    ring

end WeightedFock
