/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.MainEstimate
public import AnalysisToolkit.Complex.CauchyTransform

/-!
# Theorem 1.2, first part: a solution operator with an explicit kernel

Theorem 1.2 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the
weighted Fock space*, J. Geom. Anal. **19** (2009): there is a kernel `G` with the estimates
`HasKernelBound` such that `u = kernelOp φ G f` solves `∂̄u = f` for all admissible `f`
(`exists_solutionKernel`).

The kernel is built from the normalized reproducing kernels `k_w = K_w / √K(w, w)`, which are unit
vectors of `F²_φ`, decay as `ρ⁻¹ e^φ exp(-d_φ^ε)` and are bounded below by `ρ(w)⁻¹ e^φ` near `w`
(from Theorem 1.1 and Propositions 2.10 and 2.11).  For every `ζ` a centre `c(ζ)` with
`ζ ∈ D^r(c(ζ))` is chosen measurably, and
`G(z, ζ) = π⁻¹ (z - ζ)⁻¹ k_{c(ζ)}(z) / k_{c(ζ)}(ζ) · e^{φ(ζ) - φ(z)}`.
The estimate of `G` follows from those of `k_w`, and the equation from Pompeiu's formula for each
`ζ` and Fubini's theorem.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The normalized reproducing kernel `k_w(z) = K(z, w) / √K(w, w)`. -/
def normKernel (K : ℂ → ℂ → ℂ) (w z : ℂ) : ℂ :=
  K z w / (Real.sqrt ‖K w w‖ : ℂ)

/-- `K(w, w) ≠ 0`, in the form of its norm. -/
private theorem norm_kernel_self_pos {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w : ℂ) : 0 < ‖K w w‖ := by
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨C, hC, H⟩ := proposition2_10 Cd
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos w
  exact lt_of_lt_of_le (by positivity) (H φ μ hφ hd K hK w).1

/-- `|K(z, w)| = |K(w, z)|`. -/
private theorem norm_kernel_comm {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K)
    (z w : ℂ) : ‖K z w‖ = ‖K w z‖ := by
  rw [← hK.conj_symm w z, RCLike.norm_conj]

private theorem norm_normKernel (K : ℂ → ℂ → ℂ) (w z : ℂ) :
    ‖normKernel K w z‖ = ‖K z w‖ / Real.sqrt ‖K w w‖ := by
  rw [normKernel, norm_div, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- `√K(w, w) ≃ e^{φ(w)} / ρ(w)`. -/
private theorem sqrt_norm_kernel_self (Cd : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w,
        C⁻¹ * (Real.exp (φ w) / massRadius μ w) ≤ Real.sqrt ‖K w w‖ ∧
          Real.sqrt ‖K w w‖ ≤ C * (Real.exp (φ w) / massRadius μ w) := by
  obtain ⟨C, hC, H⟩ := proposition2_10 Cd
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun φ μ hφ hd K hK w ↦ ?_⟩
  have hρ := (hφ.isDoublingMeasure hd).massRadius_pos w
  have hsq : Real.sqrt (Real.exp (2 * φ w) / massRadius μ w ^ 2) =
      Real.exp (φ w) / massRadius μ w := by
    rw [← Real.sqrt_sq (div_nonneg (Real.exp_pos (φ w)).le hρ.le), div_pow,
      ← Real.exp_natCast_mul]
    norm_num
  obtain ⟨h1, h2⟩ := H φ μ hφ hd K hK w
  constructor
  · rw [← hsq, ← Real.sqrt_inv, ← Real.sqrt_mul (inv_nonneg.2 hC.le)]
    exact Real.sqrt_le_sqrt h1
  · rw [← hsq, ← Real.sqrt_mul hC.le]
    exact Real.sqrt_le_sqrt h2

/-- `k_w` is a unit vector of `F²_φ`. -/
theorem memFock_normKernel {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsBergmanKernel φ K) (w : ℂ) :
    MemFock φ 2 (normKernel K w) ∧
      eLpNorm (fun z ↦ normKernel K w z * (Real.exp (-φ z) : ℂ)) 2 volume = 1 := by
  have hpos := norm_kernel_self_pos hφ hK w
  set s := Real.sqrt ‖K w w‖ with hs
  have hfun : normKernel K w = fun z ↦ (s : ℂ)⁻¹ * conj (K w z) := by
    funext z
    rw [hK.conj_symm, normKernel, ← hs, div_eq_inv_mul]
  have hmem : MemFock φ 2 (normKernel K w) := by
    obtain ⟨h1, h2⟩ := hK.memFock w
    rw [hfun]
    refine ⟨h1.const_mul _, ?_⟩
    simpa only [mul_assoc] using h2.const_mul (s : ℂ)⁻¹
  refine ⟨hmem, ?_⟩
  have hI : ∫ ζ, ‖K w ζ‖ ^ 2 * Real.exp (-2 * φ ζ) = s ^ 2 := by
    rw [hs, Real.sq_sqrt (norm_nonneg _), hK.self_eq_integral w, norm_real,
      Real.norm_of_nonneg]
    exact integral_nonneg fun ζ ↦ by positivity
  have hsq : ∀ z, ‖normKernel K w z * (Real.exp (-φ z) : ℂ)‖ ^ (2 : ℝ) =
      (s ^ 2)⁻¹ * (‖K w z‖ ^ 2 * Real.exp (-2 * φ z)) := by
    intro z
    have he : Real.exp (-2 * φ z) = Real.exp (-φ z) ^ 2 := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [Real.rpow_two, norm_mul, norm_normKernel, ← hs, norm_kernel_comm hK z w, norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, he]
    ring
  rw [hmem.2.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
  simp only [ENNReal.toReal_ofNat, hsq]
  rw [integral_const_mul, hI, inv_mul_cancel₀ (pow_ne_zero 2 (Real.sqrt_pos.2 hpos).ne'),
    Real.one_rpow,
    ENNReal.ofReal_one]

/-- The estimate of `k_w` that follows from Theorem 1.1 and Proposition 2.10. -/
theorem norm_normKernel_le (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w z,
        ‖normKernel K w z‖ ≤
          C * (massRadius μ z)⁻¹ * Real.exp (φ z) * Real.exp (-phiDist μ z w ^ ε) := by
  obtain ⟨C₁, ε, hC₁, hε, hε1, H₁⟩ := theorem1_1_phiDist Cd
  obtain ⟨C₂, hC₂, H₂⟩ := sqrt_norm_kernel_self Cd
  refine ⟨C₁ * C₂, ε, mul_pos hC₁ hC₂, hε, hε1, fun φ μ hφ hd K hK w z ↦ ?_⟩
  have hρw := (hφ.isDoublingMeasure hd).massRadius_pos w
  have hρz := (hφ.isDoublingMeasure hd).massRadius_pos z
  have hs0 : 0 < Real.sqrt ‖K w w‖ := Real.sqrt_pos.2 (norm_kernel_self_pos hφ hK w)
  have h1 := H₁ φ μ hφ hd K hK z w
  have h2 := (H₂ φ μ hφ hd K hK w).1
  rw [norm_normKernel, div_le_iff₀ hs0]
  refine h1.trans ?_
  have h3 : C₁ * (1 / (massRadius μ z * massRadius μ w)) *
      (Real.exp (φ z + φ w) / Real.exp (phiDist μ z w ^ ε)) =
      C₁ * C₂ * (massRadius μ z)⁻¹ * Real.exp (φ z) * Real.exp (-phiDist μ z w ^ ε) *
        (C₂⁻¹ * (Real.exp (φ w) / massRadius μ w)) := by
    rw [Real.exp_add, Real.exp_neg]
    field_simp
  rw [h3]
  gcongr

/-- The lower estimate of `k_w` near `w`. -/
theorem le_norm_normKernel (Cd : ℝ≥0) :
    ∃ r c : ℝ, 0 < r ∧ 0 < c ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ w z, dist w z < r * massRadius μ w →
        c * (massRadius μ w)⁻¹ * Real.exp (φ z) ≤ ‖normKernel K w z‖ := by
  obtain ⟨r, c, hr, hc, H₁⟩ := proposition2_11_lower Cd
  obtain ⟨C₂, hC₂, H₂⟩ := sqrt_norm_kernel_self Cd
  refine ⟨r, c / (C₂ * (1 + r)), hr, by positivity, fun φ μ hφ hd K hK w z hz ↦ ?_⟩
  have hρw := (hφ.isDoublingMeasure hd).massRadius_pos w
  have hρz := (hφ.isDoublingMeasure hd).massRadius_pos z
  have hs0 : 0 < Real.sqrt ‖K w w‖ := Real.sqrt_pos.2 (norm_kernel_self_pos hφ hK w)
  have hρ : massRadius μ z ≤ (1 + r) * massRadius μ w := by
    have := AnalysisToolkit.massRadius_le_add_dist μ z w
    rw [dist_comm] at this
    linarith
  have h1 := H₁ φ μ hφ hd K hK w z hz
  have h2 := (H₂ φ μ hφ hd K hK w).2
  rw [norm_normKernel, le_div_iff₀ hs0, norm_kernel_comm hK z w]
  refine le_trans ?_ h1
  calc c / (C₂ * (1 + r)) * (massRadius μ w)⁻¹ * Real.exp (φ z) * Real.sqrt ‖K w w‖
      ≤ c / (C₂ * (1 + r)) * (massRadius μ w)⁻¹ * Real.exp (φ z) *
          (C₂ * (Real.exp (φ w) / massRadius μ w)) := by gcongr
    _ = c * (Real.exp (φ w + φ z) / (massRadius μ w * ((1 + r) * massRadius μ w))) := by
        rw [Real.exp_add]
        field_simp
    _ ≤ c * (Real.exp (φ w + φ z) / (massRadius μ w * massRadius μ z)) := by gcongr

/-- A measurable choice, for every `ζ`, of a centre `c ζ` with `ζ ∈ D^r(c ζ)`. -/
private theorem exists_measurable_centre {ρ : ℂ → ℝ} (hρ : Continuous ρ) (hpos : ∀ z, 0 < ρ z)
    {r : ℝ} (hr : 0 < r) :
    ∃ c : ℂ → ℂ, Measurable c ∧ ∀ ζ, dist (c ζ) ζ < r * ρ (c ζ) := by
  have hex : ∀ ζ, ∃ j, dist (TopologicalSpace.denseSeq ℂ j) ζ <
      r * ρ (TopologicalSpace.denseSeq ℂ j) := by
    intro ζ
    have ho : IsOpen {y : ℂ | dist y ζ < r * ρ y} :=
      isOpen_lt (by fun_prop) (continuous_const.mul hρ)
    have hmem : ζ ∈ {y : ℂ | dist y ζ < r * ρ y} := by
      rw [mem_ofPred_eq, dist_self]
      exact mul_pos hr (hpos ζ)
    exact (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open ho ⟨ζ, hmem⟩
  refine ⟨fun ζ ↦ TopologicalSpace.denseSeq ℂ (Nat.find (hex ζ)), ?_,
    fun ζ ↦ Nat.find_spec (hex ζ)⟩
  refine (measurable_from_nat (f := TopologicalSpace.denseSeq ℂ)).comp
    (measurable_find hex fun j ↦ ?_)
  exact (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- Admissible data are locally integrable. -/
theorem IsAdmissible.locallyIntegrable {φ : ℂ → ℝ} (hφ : Continuous φ) {f : ℂ → ℂ}
    (hf : IsAdmissible φ f) : LocallyIntegrable f volume := by
  obtain ⟨M, hM⟩ := hf
  have hpos : ∀ ζ : ℂ, 0 < 1 + ‖ζ‖ := fun ζ ↦ by positivity
  have hg : Continuous fun ζ : ℂ ↦ ((Real.exp (φ ζ) * (1 + ‖ζ‖) ^ M : ℝ) : ℂ) :=
    continuous_ofReal.comp ((Real.continuous_exp.comp hφ).mul
      ((continuous_const.add continuous_norm).rpow_const fun ζ ↦ Or.inl (hpos ζ).ne'))
  rw [← locallyIntegrableOn_univ]
  have h := (hM.locallyIntegrable.locallyIntegrableOn univ).mul_continuousOn
    hg.continuousOn isOpen_univ.isLocallyClosed
  refine h.congr (Eventually.of_forall fun ζ ↦ ?_)
  have h1 : Real.exp (-φ ζ) * (1 + ‖ζ‖) ^ (-M) * (Real.exp (φ ζ) * (1 + ‖ζ‖) ^ M) = 1 := by
    rw [Real.exp_neg, Real.rpow_neg (hpos ζ).le]
    have := (Real.rpow_pos_of_pos (hpos ζ) M).ne'
    field_simp
  simp only [mul_assoc, ← ofReal_mul]
  rw [← mul_assoc (Real.exp (-φ ζ)), h1, ofReal_one, mul_one]

/-- The solution kernel built from a family `k` of holomorphic functions, `k (c ζ)` being used in
the variable `ζ`. -/
private def localKernel (φ : ℂ → ℝ) (k : ℂ → ℂ → ℂ) (c : ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  (Real.pi : ℂ)⁻¹ * (z - ζ)⁻¹ * (k (c ζ) z / k (c ζ) ζ) * (Real.exp (φ ζ - φ z) : ℂ)

/-- The integral in `z` against `∂̄α`, which is Pompeiu's formula for `k (c ζ) α`. -/
private theorem integral_localKernel_mul_dbar {φ : ℂ → ℝ} {k : ℂ → ℂ → ℂ} {c : ℂ → ℂ} {ζ : ℂ}
    (hk : Differentiable ℂ (k (c ζ))) (hk0 : k (c ζ) ζ ≠ 0) (f : ℂ → ℂ) {α : ℂ → ℂ}
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α) :
    ∫ z, (Real.exp (φ z - φ ζ) : ℂ) * localKernel φ k c z ζ * f ζ * dbar α z = -(f ζ * α ζ) := by
  have hpt : ∀ z, (Real.exp (φ z - φ ζ) : ℂ) * localKernel φ k c z ζ * f ζ * dbar α z =
      -(f ζ / k (c ζ) ζ) *
        ((Real.pi : ℂ)⁻¹ * ((ζ - z)⁻¹ * (k (c ζ) z * dbar α z))) := by
    intro z
    have he : (Real.exp (φ z - φ ζ) : ℂ) * (Real.exp (φ ζ - φ z) : ℂ) = 1 := by
      rw [← ofReal_mul, ← Real.exp_add, sub_add_sub_cancel, sub_self, Real.exp_zero, ofReal_one]
    have hz : (z - ζ)⁻¹ = -(ζ - z)⁻¹ := by rw [← neg_sub, inv_neg]
    rw [localKernel, hz]
    linear_combination (-(f ζ / k (c ζ) ζ) *
      ((Real.pi : ℂ)⁻¹ * ((ζ - z)⁻¹ * (k (c ζ) z * dbar α z)))) * he
  have hP := cauchyTransform_mul_dbar isOpen_univ hk.differentiableOn hα hc (subset_univ _) ζ
  rw [TauCeti.cauchyTransform_apply] at hP
  simp only [smul_eq_mul] at hP
  simp only [hpt]
  rw [integral_const_mul, integral_const_mul, hP]
  field_simp

/-- Fubini: the identity for each `ζ` gives the weak equation for the kernel operator. -/
private theorem integral_kernelOp_mul_dbar {φ : ℂ → ℝ} {μ : Measure ℂ}
    (hφ : IsDoublingWeight φ μ) {C ε : ℝ} (hε : 0 < ε) {G : ℂ → ℂ → ℂ}
    (hG : HasKernelBound μ C ε G) {f : ℂ → ℂ} (hf : IsAdmissible φ f) {α : ℂ → ℂ}
    (hα : ContDiff ℝ 1 α) (hc : HasCompactSupport α)
    (hinner : ∀ ζ, ∫ z, (Real.exp (φ z - φ ζ) : ℂ) * G z ζ * f ζ * dbar α z = -(f ζ * α ζ)) :
    ∫ z, kernelOp φ G f z * dbar α z = -∫ z, f z * α z := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : ℂ)
  have hzero : ∀ z ∉ ball (0 : ℂ) R, dbar α z = 0 := fun z hz ↦
    dbar_eq_zero_of_notMem_tsupport fun h ↦ hz (hR h)
  have hcont : Continuous (dbar α) := continuous_dbar hα
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support (hasCompactSupport_dbar hc)
  have hint : Integrable (fun p : ℂ × ℂ ↦
      (Real.exp (φ p.1 - φ p.2) : ℂ) * G p.1 p.2 * f p.2 * dbar α p.1)
      ((volume.restrict (ball 0 R)).prod volume) :=
    ((integrable_kernelOp hφ hε hG hf).1 R).mul_bdd
      (hcont.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p ↦ hB p.1)
  have hset : ∀ g : ℂ → ℂ, ∫ z in ball 0 R, g z * dbar α z = ∫ z, g z * dbar α z := fun g ↦
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ by rw [hzero z hz, mul_zero]
  rw [← hset]
  simp only [kernelOp, ← integral_mul_const]
  rw [integral_integral_swap hint]
  simp only [hset (fun z ↦ (Real.exp (φ z - φ _) : ℂ) * G z _ * f _), hinner, integral_neg]

/-- The solution kernel is measurable. -/
private theorem measurable_localKernel {φ : ℂ → ℝ} (hφ : Continuous φ) {k : ℂ → ℂ → ℂ}
    (hk : Measurable (Function.uncurry k)) {c : ℂ → ℂ} (hc : Measurable c) :
    Measurable (Function.uncurry (localKernel φ k c)) := by
  have h1 : Measurable fun p : ℂ × ℂ ↦ k (c p.2) p.1 :=
    hk.comp ((hc.comp measurable_snd).prodMk measurable_fst)
  have h2 : Measurable fun p : ℂ × ℂ ↦ k (c p.2) p.2 :=
    h1.comp (measurable_snd.prodMk measurable_snd)
  have h3 : Measurable fun p : ℂ × ℂ ↦ (Real.exp (φ p.2 - φ p.1) : ℂ) :=
    (continuous_ofReal.comp (by fun_prop)).measurable
  exact ((measurable_const.mul (measurable_fst.sub measurable_snd).inv).mul (h1.div h2)).mul h3

/-- The pointwise estimate of the solution kernel: the upper bound of `k_c` at `z`, its lower bound
at `ζ`, the change from `ρ(c)` to `ρ(z)` and `d_φ(c, ζ) ≤ R`, where `c = c ζ`. -/
private theorem norm_localKernel_le {φ : ℂ → ℝ} {μ : Measure ℂ} {k : ℂ → ℂ → ℂ} {c : ℂ → ℂ}
    {z ζ : ℂ} {C₀ c₀ C₂ C₃ ε R : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hC₂ : 0 < C₂) (hε : 0 < ε)
    (hε1 : ε < 1) (hR : 0 ≤ R) (hρz : 0 < massRadius μ z) (hρc : 0 < massRadius μ (c ζ))
    (hup : ‖k (c ζ) z‖ ≤
      C₀ * (massRadius μ z)⁻¹ * Real.exp (φ z) * Real.exp (-phiDist μ z (c ζ) ^ ε))
    (hlow : c₀ * (massRadius μ (c ζ))⁻¹ * Real.exp (φ ζ) ≤ ‖k (c ζ) ζ‖)
    (hmove : massRadius μ (c ζ) / massRadius μ z * Real.exp (-phiDist μ z (c ζ) ^ ε) ≤
      C₂ * Real.exp (-(1 / 2 * phiDist μ z (c ζ) ^ ε)))
    (hnear : phiDist μ (c ζ) ζ ≤ R)
    (Hexp : ∀ d : ℝ, 0 ≤ d → Real.exp (-(1 / 2 * d ^ ε)) ≤ C₃ * Real.exp (-d ^ (ε / 2))) :
    ‖localKernel φ k c z ζ‖ ≤ Real.pi⁻¹ * (C₀ / c₀) * C₂ * Real.exp (1 / 2 * R ^ ε) * C₃ *
      (dist z ζ)⁻¹ * Real.exp (-phiDist μ z ζ ^ (ε / 2)) := by
  have hratio : ‖k (c ζ) z‖ / ‖k (c ζ) ζ‖ * Real.exp (φ ζ - φ z) ≤
      C₀ / c₀ * (massRadius μ (c ζ) / massRadius μ z *
        Real.exp (-phiDist μ z (c ζ) ^ ε)) := by
    calc _ ≤ C₀ * (massRadius μ z)⁻¹ * Real.exp (φ z) * Real.exp (-phiDist μ z (c ζ) ^ ε) /
            (c₀ * (massRadius μ (c ζ))⁻¹ * Real.exp (φ ζ)) * Real.exp (φ ζ - φ z) := by
          gcongr
      _ = _ := by
          rw [Real.exp_sub]
          field_simp
  have hdist : phiDist μ z ζ ^ ε ≤ phiDist μ z (c ζ) ^ ε + R ^ ε := by
    have h : phiDist μ z ζ ≤ phiDist μ z (c ζ) + R :=
      (phiDist_triangle μ z (c ζ) ζ).trans (by gcongr)
    exact (Real.rpow_le_rpow (phiDist_nonneg _ _ _) h hε.le).trans
      (Real.rpow_add_le_add_rpow (phiDist_nonneg _ _ _) hR hε.le hε1.le)
  have hexp : Real.exp (-(1 / 2 * phiDist μ z (c ζ) ^ ε)) ≤
      Real.exp (1 / 2 * R ^ ε) * (C₃ * Real.exp (-phiDist μ z ζ ^ (ε / 2))) := by
    calc _ ≤ Real.exp (1 / 2 * R ^ ε) * Real.exp (-(1 / 2 * phiDist μ z ζ ^ ε)) := by
          rw [← Real.exp_add, Real.exp_le_exp]
          linarith
      _ ≤ _ := by
          gcongr
          exact Hexp _ (phiDist_nonneg _ _ _)
  have hnorm : ‖localKernel φ k c z ζ‖ = Real.pi⁻¹ * (dist z ζ)⁻¹ *
      (‖k (c ζ) z‖ / ‖k (c ζ) ζ‖ * Real.exp (φ ζ - φ z)) := by
    rw [localKernel, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, norm_div,
      norm_real, norm_real, Real.norm_of_nonneg Real.pi_pos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le, dist_eq_norm]
    ring
  rw [hnorm]
  calc _ ≤ Real.pi⁻¹ * (dist z ζ)⁻¹ * (C₀ / c₀ * (C₂ *
          (Real.exp (1 / 2 * R ^ ε) * (C₃ * Real.exp (-phiDist μ z ζ ^ (ε / 2)))))) :=
        mul_le_mul_of_nonneg_left (hratio.trans (mul_le_mul_of_nonneg_left
          (hmove.trans (mul_le_mul_of_nonneg_left hexp hC₂.le)) (by positivity)))
          (mul_nonneg (by positivity) (inv_nonneg.2 dist_nonneg))
    _ = _ := by ring

/-- A kernel with the estimates of Theorem 1.2 which solves `∂̄u = f` for all admissible data. -/
theorem exists_solutionKernel (Cd : ℝ≥0) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∃ G : ℂ → ℂ → ℂ, HasKernelBound μ C ε G ∧
        ∀ f, IsAdmissible φ f → IsWeakDbarSol univ (kernelOp φ G f) f := by
  obtain ⟨C₀, ε, hC₀, hε, hε1, Hup⟩ := norm_normKernel_le Cd
  obtain ⟨r, c₀, hr, hc₀, Hlow⟩ := le_norm_normKernel Cd
  obtain ⟨C₁, hC₁, Hnear⟩ := lemma2_6_near Cd r
  obtain ⟨C₂, hC₂, Hρ⟩ := massRadius_rpow_mul_exp_le Cd hε one_pos 1
  obtain ⟨C₃, hC₃, Hexp⟩ := exists_exp_neg_mul_rpow_le (ε := ε) (ε' := ε / 2) (c := 1 / 2)
    (half_pos hε) (half_lt_self hε) (by norm_num)
  set A := Real.pi⁻¹ * (C₀ / c₀) * C₂ * Real.exp (1 / 2 * (C₁ * r) ^ ε) * C₃
  have hA0 : 0 < A := by positivity
  refine ⟨A, ε / 2, hA0, half_pos hε, by linarith, fun φ μ hφ hd ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hρ : ∀ z, 0 < massRadius μ z := hμ.massRadius_pos
  have hφc : Continuous φ := hφ.continuous
  obtain ⟨K, hK, -⟩ := existsUnique_isBergmanKernel hφc
  have hKc := hK.continuous hφc
  obtain ⟨c, hcm, hc⟩ := exists_measurable_centre hμ.continuous_massRadius hρ hr
  have hk0 : ∀ ζ, 0 < ‖normKernel K (c ζ) ζ‖ := fun ζ ↦ by
    have := hρ (c ζ)
    exact lt_of_lt_of_le (by positivity) (Hlow φ μ hφ hd K hK (c ζ) ζ (hc ζ))
  set G := localKernel φ (normKernel K) c
  have hk : Measurable (Function.uncurry (normKernel K)) := by
    have h : Measurable fun p : ℂ × ℂ ↦ normKernel K p.1 p.2 :=
      (hKc.measurable.comp (measurable_snd.prodMk measurable_fst)).div
        (measurable_ofReal.comp
          (hKc.measurable.comp (measurable_fst.prodMk measurable_fst)).norm.sqrt)
    exact h
  have hbound : HasKernelBound μ A (ε / 2) G := by
    refine hasKernelBound_of_le hμ hA0.le (measurable_localKernel hφc hk hcm) fun z ζ _ ↦ ?_
    have hρz := hρ z
    have hρc := hρ (c ζ)
    have hmove : massRadius μ (c ζ) / massRadius μ z * Real.exp (-phiDist μ z (c ζ) ^ ε) ≤
        C₂ * Real.exp (-(1 / 2 * phiDist μ z (c ζ) ^ ε)) := by
      have h := Hρ μ hμ z (c ζ)
      rw [Real.rpow_one, Real.rpow_one, one_mul] at h
      rw [div_mul_eq_mul_div, div_le_iff₀ hρz]
      linarith
    have hnear : phiDist μ (c ζ) ζ ≤ C₁ * r := by
      refine (Hnear μ hμ (c ζ) ζ (hc ζ).le).2.trans ?_
      gcongr
      exact (div_le_iff₀ hρc).2 (hc ζ).le
    exact norm_localKernel_le hC₀ hc₀ hC₂ hε hε1 (by positivity) hρz hρc
      (Hup φ μ hφ hd K hK (c ζ) z) (Hlow φ μ hφ hd K hK (c ζ) ζ (hc ζ)) hmove hnear Hexp
  refine ⟨G, hbound, fun f hf ↦ ⟨?_, ?_, fun α hα hαc _ ↦ ?_⟩⟩
  · exact (integrable_kernelOp hφ (half_pos hε) hbound hf).2.2.locallyIntegrableOn _
  · exact (hf.locallyIntegrable hφc).locallyIntegrableOn _
  have hα1 : ContDiff ℝ 1 α := hα.of_le (by exact_mod_cast le_top)
  refine integral_kernelOp_mul_dbar hφ (half_pos hε) hbound hf hα1 hαc fun ζ ↦ ?_
  exact integral_localKernel_mul_dbar (memFock_normKernel hφ hK (c ζ)).1.1
    (norm_pos_iff.1 (hk0 ζ)) f hα1 hαc

end WeightedFock
