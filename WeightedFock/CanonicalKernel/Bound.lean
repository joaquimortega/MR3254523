/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import WeightedFock.MainEstimate

/-!
# The kernel of the canonical solution and its estimate

Theorem 1.2 of J. Marzo and J. Ortega-Cerdà, *Pointwise estimates for the Bergman kernel of the
weighted Fock space*, J. Geom. Anal. **19** (2009): if `G` satisfies the estimates
`HasKernelBound` and `K` is the Bergman kernel, then the kernel
`canonicalKernel φ K G = G - e^{-φ} ∫ K G e^{-φ}` satisfies them too, with other constants
(`hasKernelBound_canonicalKernel`).

The composition of `K` and `G` is estimated with Theorem 1.1 for `K`.  As in the paper, the
integral is split into three regions, according to which of the two points the variable of
integration is close to.  In each of them a fixed part of `exp(-d_φ(z, ζ)^ε)` can be taken out,
and what remains is bounded by the column integral of `exists_lintegral_column_le`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open scoped ENNReal NNReal ComplexConjugate

@[expose] public noncomputable section

namespace WeightedFock

/-- The kernel `C(z, ζ) = G(z, ζ) - e^{-φ(z)} ∫ K(z, ξ) G(ξ, ζ) e^{-φ(ξ)} dm(ξ)`. -/
def canonicalKernel (φ : ℂ → ℝ) (K G : ℂ → ℂ → ℂ) (z ζ : ℂ) : ℂ :=
  G z ζ - (Real.exp (-φ z) : ℂ) * ∫ ξ, K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)

/-- The column integral of a kernel `|ξ - ζ|⁻¹ exp(-c d_φ(ξ, ζ)^ε)` is bounded. -/
theorem exists_lintegral_column_le (Cd : ℝ≥0) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ ζ : ℂ,
      ∫⁻ ξ, ENNReal.ofReal ((dist ξ ζ)⁻¹ * Real.exp (-(c * phiDist μ ξ ζ ^ ε)) /
        min (massRadius μ ξ) (massRadius μ ζ)) ≤ ENNReal.ofReal A := by
  have hε2 : 0 < ε / 2 := by positivity
  obtain ⟨C₁, hC₁, h₁⟩ := exists_exp_neg_mul_rpow_le hε2 (half_lt_self hε) hc
  obtain ⟨A, hA, h₂⟩ := lintegral_kernel_le Cd one_pos hε2
  refine ⟨C₁ * A, by positivity, fun μ hμ ζ ↦ ?_⟩
  let G₀ : ℂ → ℂ → ℂ := fun z w ↦
    (((dist z w)⁻¹ * Real.exp (-phiDist μ z w ^ (ε / 2)) : ℝ) : ℂ)
  have hm : Measurable (Function.uncurry G₀) := by
    have hd := (continuous_phiDist hμ).measurable
    refine Complex.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact (continuous_fst.dist continuous_snd).measurable.inv
    · exact Real.measurable_exp.comp (hd.pow_const _).neg
  have hn : ∀ z w, ‖G₀ z w‖ = (dist z w)⁻¹ * Real.exp (-phiDist μ z w ^ (ε / 2)) := by
    intro z w
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hG : HasKernelBound μ 1 (ε / 2) G₀ :=
    hasKernelBound_of_le hμ zero_le_one hm fun z w _ ↦ by rw [hn, one_mul]
  calc _ ≤ ∫⁻ ξ, ENNReal.ofReal C₁ *
        ENNReal.ofReal (‖G₀ ξ ζ‖ / min (massRadius μ ξ) (massRadius μ ζ)) := by
        refine lintegral_mono fun ξ ↦ ?_
        rw [← ENNReal.ofReal_mul hC₁.le, hn, ← mul_div_assoc]
        refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_
          (le_min (hμ.massRadius_pos ξ).le (hμ.massRadius_pos ζ).le))
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (h₁ _ (phiDist_nonneg μ ξ ζ))
          (inv_nonneg.2 dist_nonneg)
    _ = ENNReal.ofReal C₁ *
        ∫⁻ ξ, ENNReal.ofReal (‖G₀ ξ ζ‖ / min (massRadius μ ξ) (massRadius μ ζ)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (C₁ * A) := by
        rw [ENNReal.ofReal_mul hC₁.le]
        exact mul_le_mul_right ((h₂ μ hμ G₀ hG).2 ζ) _

/-! ### The three regions of the composition estimate

As in the paper, with `η = 1/2`, the integral over `ξ` of the composition `K G` is split into the
regions (i) `d_φ(ξ, ζ) ≤ d_φ(z, ζ) / 2`, (ii) `d_φ(ξ, z) ≤ d_φ(z, ζ) / 2` and (iii) both
distances larger.  In the next three statements `a = d_φ(ξ, z)`, `b = d_φ(ξ, ζ)` and
`D = d_φ(z, ζ)`. -/

/-- Region (i): `ξ` is close to `ζ`, hence far from `z`. -/
private theorem exp_mul_exp_le_of_near_right {ε a b D : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (h : D ≤ a + b) (hi : b ≤ D / 2) :
    Real.exp (-a ^ ε) * Real.exp (-(1 / 2 * b ^ ε)) ≤
      Real.exp (-(1 / 4 * (D / 2) ^ ε)) * Real.exp (-(1 / 4 * b ^ ε)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have ha : (D / 2) ^ ε ≤ a ^ ε :=
    Real.rpow_le_rpow (by positivity) (by linarith) hε.le
  have hbe : 0 ≤ b ^ ε := Real.rpow_nonneg hb ε
  have hDe : 0 ≤ (D / 2) ^ ε := Real.rpow_nonneg (by positivity) ε
  linarith

/-- Region (ii): `ξ` is close to `z`, hence far from `ζ`. -/
private theorem exp_mul_exp_le_of_near_left {ε a b D : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hD : 0 ≤ D)
    (h : D ≤ a + b) (hii : a ≤ D / 2) :
    Real.exp (-a ^ ε) * Real.exp (-(1 / 2 * b ^ ε)) ≤
      Real.exp (-(1 / 4 * (D / 2) ^ ε)) * Real.exp (-(1 / 4 * b ^ ε)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hb : (D / 2) ^ ε ≤ b ^ ε :=
    Real.rpow_le_rpow (by positivity) (by linarith) hε.le
  have hae : 0 ≤ a ^ ε := Real.rpow_nonneg ha ε
  linarith

/-- Region (iii): `ξ` is far from both points.  Only the distance to `z` is needed here. -/
private theorem exp_mul_exp_le_of_far {ε a b D : ℝ} (hε : 0 < ε) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hiii : D / 2 < a) :
    Real.exp (-a ^ ε) * Real.exp (-(1 / 2 * b ^ ε)) ≤
      Real.exp (-(1 / 4 * (D / 2) ^ ε)) * Real.exp (-(1 / 4 * b ^ ε)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have ha : (D / 2) ^ ε ≤ a ^ ε := Real.rpow_le_rpow (by positivity) hiii.le hε.le
  have hbe : 0 ≤ b ^ ε := Real.rpow_nonneg hb ε
  have hDe : 0 ≤ (D / 2) ^ ε := Real.rpow_nonneg (by positivity) ε
  linarith

/-- The integral over `ℂ` is the sum of the integrals over the three regions defined by two sets
`S` and `T`: `S`, `T \ S` and the complement of `S ∪ T`. -/
private theorem lintegral_eq_add_three_regions (g : ℂ → ℝ≥0∞) {S T : Set ℂ} (hS : MeasurableSet S)
    (hT : MeasurableSet T) :
    ∫⁻ ξ, g ξ = (∫⁻ ξ in S, g ξ) + (∫⁻ ξ in T \ S, g ξ) + ∫⁻ ξ in (S ∪ T)ᶜ, g ξ := by
  rw [← lintegral_union (hT.diff hS) disjoint_sdiff_self_right, union_sdiff_self,
    lintegral_add_compl g (hS.union hT)]

/-! ### The composition estimate -/

/-- The bound of the integrand `K(z, ξ) G(ξ, ζ) e^{-φ(ξ)}` in a region where the exponentials can
be redistributed. -/
private theorem norm_composition_integrand_le {φ : ℂ → ℝ} {μ : Measure ℂ} {K G : ℂ → ℂ → ℂ}
    {z ζ ξ : ℂ} {C₁ C₂ ε η : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hη : 0 < η) (hηε : η ≤ ε)
    (hρz : 0 < massRadius μ z) (hρζ : 0 < massRadius μ ζ) (hρξ : 0 < massRadius μ ξ)
    (hK : ‖K z ξ‖ ≤ C₁ * (1 / (massRadius μ z * massRadius μ ξ)) *
      (Real.exp (φ z + φ ξ) / Real.exp (phiDist μ z ξ ^ ε)))
    (hG : ‖G ξ ζ‖ ≤ C₂ * (dist ξ ζ)⁻¹ * Real.exp (-(1 / 2 * phiDist μ ξ ζ ^ η)))
    (h3 : Real.exp (-phiDist μ ξ z ^ η) * Real.exp (-(1 / 2 * phiDist μ ξ ζ ^ η)) ≤
      Real.exp (-(1 / 4 * (phiDist μ z ζ / 2) ^ η)) *
        Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ η))) :
    ‖K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)‖ ≤
      Real.exp (φ z) * (Real.exp 1 * C₁ * C₂) * (massRadius μ z)⁻¹ *
        Real.exp (-(1 / 4 * (phiDist μ z ζ / 2) ^ η)) *
        ((dist ξ ζ)⁻¹ * Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ η)) /
          min (massRadius μ ξ) (massRadius μ ζ)) := by
  rw [phiDist_comm μ ξ z] at h3
  set a := phiDist μ z ξ
  set b := phiDist μ ξ ζ
  set D := phiDist μ z ζ
  have ha0 : 0 ≤ a := phiDist_nonneg μ z ξ
  have hexp : Real.exp (-a ^ ε) ≤ Real.exp 1 * Real.exp (-a ^ η) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : a ^ η ≤ 1 + a ^ ε := by
      rcases le_total a 1 with h1 | h1
      · exact (Real.rpow_le_one ha0 h1 hη.le).trans
          (le_add_of_nonneg_right (Real.rpow_nonneg ha0 _))
      · exact (Real.rpow_le_rpow_of_exponent_le h1 hηε).trans
          (le_add_of_nonneg_left zero_le_one)
    linarith
  have h1 : ‖K z ξ‖ ≤ C₁ * (1 / (massRadius μ z * massRadius μ ξ)) *
      (Real.exp (φ z + φ ξ) * (Real.exp 1 * Real.exp (-a ^ η))) := by
    refine hK.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
  have hmin : (massRadius μ ξ)⁻¹ ≤ (min (massRadius μ ξ) (massRadius μ ζ))⁻¹ :=
    inv_anti₀ (lt_min hρξ hρζ) (min_le_left _ _)
  have hc : Real.exp (φ z + φ ξ) * Real.exp (-φ ξ) = Real.exp (φ z) := by
    rw [← Real.exp_add, add_neg_cancel_right]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc ‖K z ξ‖ * ‖G ξ ζ‖ * Real.exp (-φ ξ)
      ≤ (C₁ * (1 / (massRadius μ z * massRadius μ ξ)) *
          (Real.exp (φ z + φ ξ) * (Real.exp 1 * Real.exp (-a ^ η)))) *
          (C₂ * (dist ξ ζ)⁻¹ * Real.exp (-(1 / 2 * b ^ η))) * Real.exp (-φ ξ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 hG (norm_nonneg _) (by positivity))
          (Real.exp_pos _).le
    _ = (Real.exp (φ z + φ ξ) * Real.exp (-φ ξ)) * (Real.exp 1 * C₁ * C₂) *
          (massRadius μ z)⁻¹ * ((massRadius μ ξ)⁻¹ * (dist ξ ζ)⁻¹) *
          (Real.exp (-a ^ η) * Real.exp (-(1 / 2 * b ^ η))) := by
        rw [one_div, mul_inv]; ring
    _ ≤ Real.exp (φ z) * (Real.exp 1 * C₁ * C₂) * (massRadius μ z)⁻¹ *
          ((min (massRadius μ ξ) (massRadius μ ζ))⁻¹ * (dist ξ ζ)⁻¹) *
          (Real.exp (-(1 / 4 * (D / 2) ^ η)) * Real.exp (-(1 / 4 * b ^ η))) := by
        rw [hc]
        gcongr
    _ = _ := by ring

/-- The composition estimate: `e^{-φ(z)} ∫ K(z, ξ) G(ξ, ζ) e^{-φ(ξ)} dm(ξ)` is bounded by
`ρ(z)⁻¹ exp(-(d_φ(z, ζ) / 2)^η / 4)`, through the three regions of the paper. -/
private theorem norm_exp_mul_integral_composition_le {φ : ℂ → ℝ} {μ : Measure ℂ} {Cd : ℝ≥0}
    (h : IsDoublingMeasure μ Cd) {K G : ℂ → ℂ → ℂ} {C₁ C₂ A ε η : ℝ} (hC₁ : 0 < C₁)
    (hC₂ : 0 < C₂) (hA : 0 < A) (hη : 0 < η) (hηε : η ≤ ε)
    (HK : ∀ z ξ, ‖K z ξ‖ ≤ C₁ * (1 / (massRadius μ z * massRadius μ ξ)) *
      (Real.exp (φ z + φ ξ) / Real.exp (phiDist μ z ξ ^ ε)))
    (HG : ∀ ξ ζ, ξ ≠ ζ → ‖G ξ ζ‖ ≤ C₂ * (dist ξ ζ)⁻¹ * Real.exp (-(1 / 2 * phiDist μ ξ ζ ^ η)))
    (HA : ∀ ζ, ∫⁻ ξ, ENNReal.ofReal ((dist ξ ζ)⁻¹ * Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ η)) /
      min (massRadius μ ξ) (massRadius μ ζ)) ≤ ENNReal.ofReal A)
    (z ζ : ℂ) :
    ‖(Real.exp (-φ z) : ℂ) * ∫ ξ, K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)‖ ≤
      Real.exp 1 * C₁ * C₂ * A * (massRadius μ z)⁻¹ *
        Real.exp (-(1 / 4 * (phiDist μ z ζ / 2) ^ η)) := by
  have hρz := h.massRadius_pos z
  set D := phiDist μ z ζ
  have hD : 0 ≤ D := phiDist_nonneg μ z ζ
  set B := Real.exp (φ z) * (Real.exp 1 * C₁ * C₂) * (massRadius μ z)⁻¹ *
    Real.exp (-(1 / 4 * (D / 2) ^ η)) with hBdef
  have hB : 0 ≤ B := by positivity
  set F : ℂ → ℂ := fun ξ ↦ K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)
  set col : ℂ → ℝ≥0∞ := fun ξ ↦ ENNReal.ofReal ((dist ξ ζ)⁻¹ *
    Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ η)) / min (massRadius μ ξ) (massRadius μ ζ))
  -- the bound on a region where the exponentials can be redistributed
  have region : ∀ S : Set ℂ, MeasurableSet S →
      (∀ ξ ∈ S, Real.exp (-phiDist μ ξ z ^ η) * Real.exp (-(1 / 2 * phiDist μ ξ ζ ^ η)) ≤
        Real.exp (-(1 / 4 * (D / 2) ^ η)) * Real.exp (-(1 / 4 * phiDist μ ξ ζ ^ η))) →
      ∫⁻ ξ in S, ENNReal.ofReal ‖F ξ‖ ≤ ENNReal.ofReal B * ∫⁻ ξ in S, col ξ := by
    intro S hS h3
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae (volume.ae_ne ζ)] with ξ hξS hξ
    rw [← ENNReal.ofReal_mul hB]
    exact ENNReal.ofReal_le_ofReal (norm_composition_integrand_le hC₁ hC₂ hη hηε hρz
      (h.massRadius_pos ζ) (h.massRadius_pos ξ) (HK z ξ) (HG ξ ζ hξ) (h3 ξ hξS))
  have hm : ∀ w, MeasurableSet {ξ | phiDist μ ξ w ≤ D / 2} := fun w ↦
    (isClosed_le ((continuous_phiDist h).comp (continuous_id.prodMk continuous_const))
      continuous_const).measurableSet
  have htri : ∀ ξ, D ≤ phiDist μ ξ z + phiDist μ ξ ζ := fun ξ ↦ by
    rw [phiDist_comm μ ξ z]
    exact phiDist_triangle μ z ξ ζ
  -- region (i): `d(ξ, ζ) ≤ D / 2`
  have R1 := region {ξ | phiDist μ ξ ζ ≤ D / 2} (hm ζ) fun ξ hξ ↦
    exp_mul_exp_le_of_near_right hη (phiDist_nonneg μ ξ ζ) hD (htri ξ) hξ
  -- region (ii): `d(ξ, z) ≤ D / 2`
  have R2 := region ({ξ | phiDist μ ξ z ≤ D / 2} \ {ξ | phiDist μ ξ ζ ≤ D / 2})
    ((hm z).diff (hm ζ)) fun ξ hξ ↦
    exp_mul_exp_le_of_near_left hη (phiDist_nonneg μ ξ z) hD (htri ξ) hξ.1
  -- region (iii): both distances are larger than `D / 2`
  have R3 := region ({ξ | phiDist μ ξ ζ ≤ D / 2} ∪ {ξ | phiDist μ ξ z ≤ D / 2})ᶜ
    ((hm ζ).union (hm z)).compl fun ξ hξ ↦
    exp_mul_exp_le_of_far hη (phiDist_nonneg μ ξ ζ) hD (not_le.1 (not_or.1 hξ).2)
  have hI : ‖∫ ξ, F ξ‖ ≤ B * A := by
    refine (norm_integral_le_lintegral_norm _).trans
      (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
    rw [lintegral_eq_add_three_regions _ (hm ζ) (hm z)]
    refine (add_le_add (add_le_add R1 R2) R3).trans ?_
    rw [← mul_add, ← mul_add, ← lintegral_eq_add_three_regions col (hm ζ) (hm z),
      ENNReal.ofReal_mul hB]
    exact mul_le_mul_right (HA ζ) _
  have hc : Real.exp (-φ z) * Real.exp (φ z) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc Real.exp (-φ z) * ‖∫ ξ, F ξ‖
      ≤ Real.exp (-φ z) * (B * A) := mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
    _ = (Real.exp (-φ z) * Real.exp (φ z)) * (Real.exp 1 * C₁ * C₂ * A) * (massRadius μ z)⁻¹ *
          Real.exp (-(1 / 4 * (D / 2) ^ η)) := by rw [hBdef]; ring
    _ = _ := by rw [hc, one_mul]

/-- The kernel `canonicalKernel φ K G` is measurable. -/
private theorem measurable_canonicalKernel {φ : ℂ → ℝ} (hφ : Continuous φ) {K G : ℂ → ℂ → ℂ}
    (hK : Continuous (Function.uncurry K)) (hG : Measurable (Function.uncurry G)) :
    Measurable (Function.uncurry (canonicalKernel φ K G)) := by
  have hGm : Measurable fun p : ℂ × ℂ ↦ G p.1 p.2 := hG
  have hec : Continuous fun ξ ↦ (Real.exp (-φ ξ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp hφ.neg)
  have hint : StronglyMeasurable fun p : ℂ × ℂ ↦
      ∫ ξ, K p.1 ξ * G ξ p.2 * (Real.exp (-φ ξ) : ℂ) := by
    refine StronglyMeasurable.integral_prod_right (ν := volume)
      (f := fun (p : ℂ × ℂ) ξ ↦ K p.1 ξ * G ξ p.2 * (Real.exp (-φ ξ) : ℂ)) ?_
    refine Measurable.stronglyMeasurable ((Measurable.mul ?_ ?_).mul ?_)
    · exact (hK.comp (by fun_prop : Continuous fun q : (ℂ × ℂ) × ℂ ↦ (q.1.1, q.2))).measurable
    · exact hGm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    · exact (hec.comp continuous_snd).measurable
  exact hGm.sub ((hec.comp continuous_fst).measurable.mul hint.measurable)

/-- The canonical kernel has the estimates of Theorem 1.2. -/
theorem hasKernelBound_canonicalKernel (Cd : ℝ≥0) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ C' ε' : ℝ, 0 < C' ∧ 0 < ε' ∧ ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ →
      IsDoublingWith μ Cd →
      ∀ K, IsBergmanKernel φ K → ∀ G, HasKernelBound μ C ε G →
        HasKernelBound μ C' ε' (canonicalKernel φ K G) := by
  obtain ⟨C₁, ε₁, hC₁, hε₁, -, HK⟩ := theorem1_1_phiDist Cd
  set η := min ε ε₁
  have hη : 0 < η := lt_min hε hε₁
  have hη2 : 0 < η / 2 := by positivity
  obtain ⟨C₂, hC₂, HG⟩ := HasKernelBound.exists_le Cd (show 0 < Real.exp 1 * C by positivity) hη
  obtain ⟨A, hA, HA⟩ := exists_lintegral_column_le Cd hη (show (0 : ℝ) < 1 / 4 by norm_num)
  obtain ⟨C₃, hC₃, HE⟩ := exists_exp_neg_mul_rpow_le hη2 (half_lt_self hη)
    (show 0 < (1 / 2 : ℝ) ^ η / 4 by positivity)
  set M := Real.exp 1 * C₁ * C₂ * A
  have : 0 < M := by positivity
  refine ⟨Real.exp 1 * (Real.exp 1 * C) + M * C₃, η / 2, by positivity, hη2,
    fun φ μ hφ hd K hK G hG ↦ ?_⟩
  have h := hφ.isDoublingMeasure hd
  have hφc : Continuous φ := hφ.continuous
  have hGη : HasKernelBound μ (Real.exp 1 * C) η G :=
    hG.mono hC.le hη (min_le_left _ _) le_rfl
  have hGε : HasKernelBound μ (Real.exp 1 * (Real.exp 1 * C)) (η / 2) G :=
    hGη.mono (by positivity) hη2 (half_le_self hη.le) le_rfl
  have hJ : ∀ z ζ, ‖(Real.exp (-φ z) : ℂ) * ∫ ξ, K z ξ * G ξ ζ * (Real.exp (-φ ξ) : ℂ)‖ ≤
      M * C₃ * (massRadius μ z)⁻¹ * Real.exp (-phiDist μ z ζ ^ (η / 2)) := by
    intro z ζ
    have hρz := h.massRadius_pos z
    have hD : 0 ≤ phiDist μ z ζ := phiDist_nonneg μ z ζ
    have hhalf : Real.exp (-(1 / 4 * (phiDist μ z ζ / 2) ^ η)) ≤
        C₃ * Real.exp (-phiDist μ z ζ ^ (η / 2)) := by
      refine le_of_eq_of_le ?_ (HE _ hD)
      rw [show phiDist μ z ζ / 2 = 1 / 2 * phiDist μ z ζ by ring,
        Real.mul_rpow (by norm_num) hD]
      ring_nf
    refine (norm_exp_mul_integral_composition_le h hC₁ hC₂ hA hη (min_le_right _ _)
      (HK φ μ hφ hd K hK) (HG μ h G hGη) (HA μ h) z ζ).trans ?_
    rw [mul_right_comm M C₃, mul_assoc (M * (massRadius μ z)⁻¹)]
    exact mul_le_mul_of_nonneg_left hhalf (by positivity)
  refine ⟨measurable_canonicalKernel hφc (hK.continuous hφc) hG.measurable,
    fun z ζ hne hdist ↦ ?_, fun z ζ hdist ↦ ?_⟩
  · have hρz := h.massRadius_pos z
    have h1 := (hJ z ζ).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (phiDist_nonneg μ z ζ) _))))
    have h2 : (massRadius μ z)⁻¹ ≤ (dist z ζ)⁻¹ := inv_anti₀ (dist_pos.2 hne) hdist
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul]
    exact add_le_add (hGε.near z ζ hne hdist)
      (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  · refine (norm_sub_le _ _).trans ?_
    rw [add_mul, add_mul]
    exact add_le_add (hGε.far z ζ hdist) (hJ z ζ)

end WeightedFock
