/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.GAF.Law
import AnalysisToolkit.Complex.LogModulus

/-!
# The zeros of an entire function and of a Gaussian analytic function

The formula `∫ ψ dn = (2π)⁻¹ ∫ Δψ log |f| dm` for the counting measure of the zeros, and its
consequences for the linear statistics of a Gaussian analytic function.  Almost surely the zeros
are simple.

## Implementation notes

The linear statistics are written with `f̂ = f / K(z, z)^{1/2}`, as `log |f| = log |f̂| +
½ log K(z, z)`.  For the simple zeros, one coefficient `aₙ` is separated from the others, which
are independent of it: for fixed values of the others only countably many values of `aₙ` give a
double zero outside the zeros of `uₙ`.

The written proof (blueprint M04) is followed, with two simplifications.  SIMPLIFICATION: the
formula `Δ log |f| = 2π ∑ δ_a` is `AnalysisToolkit.isWeakLogModulus_log_norm`, so no factorization
of `f` is needed.  SIMPLIFICATION: in the proof that the zeros are simple, the measurable set that
contains the bad pairs is described by values on a countable dense subset, so no infimum over a
compact set has to be measurable.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

section Deterministic

variable {f : ℂ → ℂ}

/-- The zeros of a nonzero entire function in a compact set are finitely many. -/
private theorem finite_zeros_inter (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) : (K ∩ {z | f z = 0}).Finite := by
  have hfa : AnalyticOnNhd ℂ f univ := fun z _ ↦ hf.analyticAt z
  have h := (hfa.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left
    fun h ↦ hf0 (funext fun z ↦ h (mem_univ z))
  refine (hK.finite_sdiff_of_mem_codiscreteWithin
    (codiscreteWithin_mono (subset_univ K) h)).subset fun z hz ↦ ⟨hz.1, fun hne ↦ hne hz.2⟩

/-- The order of a nonzero entire function at a point is finite. -/
private theorem analyticOrderAt_ne_top_of_ne_zero (hf : Differentiable ℂ f) (hf0 : f ≠ 0)
    (z : ℂ) : analyticOrderAt f z ≠ ⊤ := by
  have hfa : AnalyticOnNhd ℂ f univ := fun w _ ↦ hf.analyticAt w
  obtain ⟨w, hw⟩ := Function.ne_iff.1 hf0
  exact hfa.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ w) (mem_univ z)
    (by rw [(hf.analyticAt w).analyticOrderAt_eq_zero.2 hw]; exact ENat.zero_ne_top)

/-- A nonzero entire function has order zero exactly at the points where it does not vanish. -/
private theorem analyticOrderNatAt_eq_zero_iff_ne (hf : Differentiable ℂ f) (hf0 : f ≠ 0)
    (z : ℂ) : analyticOrderNatAt f z = 0 ↔ f z ≠ 0 := by
  rw [← (hf.analyticAt z).analyticOrderAt_eq_zero,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_ne_zero hf hf0 z), Nat.cast_eq_zero]

/-- The counting measure of the zeros, evaluated on a measurable subset of a compact set. -/
private theorem zeroMeasure_eq_sum (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {K S : Set ℂ}
    (hK : IsCompact K) (hS : MeasurableSet S) (hSK : S ⊆ K) :
    zeroMeasure f S = ∑ z ∈ (finite_zeros_inter hf hf0 hK).toFinset,
      (analyticOrderNatAt f z : ℝ≥0∞) * S.indicator 1 z := by
  rw [zeroMeasure, Measure.sum_apply _ hS]
  simp only [smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
  refine tsum_eq_sum fun z hz ↦ ?_
  by_cases hzS : z ∈ S
  · have hfz : f z ≠ 0 := fun h ↦ hz ((Set.Finite.mem_toFinset _).2 ⟨hSK hzS, h⟩)
    rw [(analyticOrderNatAt_eq_zero_iff_ne hf hf0 z).2 hfz, Nat.cast_zero, zero_mul]
  · rw [indicator_of_notMem hzS, mul_zero]

/-- The integral against the counting measure of a function supported in a compact set. -/
private theorem integral_zeroMeasure_eq_sum (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {K : Set ℂ}
    (hK : IsCompact K) {ψ : ℂ → ℝ} (hψ : ∀ z ∉ K, ψ z = 0) :
    ∫ z, ψ z ∂zeroMeasure f = ∑ z ∈ (finite_zeros_inter hf hf0 hK).toFinset,
      (analyticOrderNatAt f z : ℝ) * ψ z := by
  set Z := (finite_zeros_inter hf hf0 hK).toFinset
  have hrestr : (zeroMeasure f).restrict K =
      ∑ z ∈ Z, (analyticOrderNatAt f z : ℝ≥0∞) • Measure.dirac z := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.restrict_apply hS, zeroMeasure_eq_sum hf hf0 hK (hS.inter hK.measurableSet)
      inter_subset_right, sum_apply]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzK : z ∈ K := ((Set.Finite.mem_toFinset _).1 hz).1
    rw [smul_apply, Measure.dirac_apply' _ hS, smul_eq_mul]
    congr 1
    by_cases hzS : z ∈ S <;> simp [hzS, hzK]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hψ, hrestr, integral_finsetSum_measure]
  · exact Finset.sum_congr rfl fun z _ ↦ by simp
  · exact fun z _ ↦ (integrable_dirac eNorm_lt_top).smul_measure (ENNReal.natCast_ne_top _)

/-- The zeros in a compact set are finitely many, with multiplicity. -/
theorem zeroMeasure_lt_top (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {S : Set ℂ}
    (hS : Bornology.IsBounded S) : zeroMeasure f S < ∞ := by
  refine (measure_mono subset_closure).trans_lt ?_
  rw [zeroMeasure_eq_sum hf hf0 hS.isCompact_closure isClosed_closure.measurableSet Subset.rfl]
  refine ENNReal.sum_lt_top.2 fun z _ ↦ ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ?_
  exact (indicator_le_self _ _ z).trans_lt ENNReal.one_lt_top

/-- For a measurable set `U`, `f` has no zeros in `U` if and only if its counting measure vanishes
on `U`. -/
theorem zeroMeasure_eq_zero_iff (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {U : Set ℂ}
    (hU : MeasurableSet U) : zeroMeasure f U = 0 ↔ ∀ z ∈ U, f z ≠ 0 := by
  rw [zeroMeasure, Measure.sum_apply _ hU, tsum_eq_zero_iff]
  refine forall_congr' fun z ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hU, smul_eq_mul, mul_eq_zero, Nat.cast_eq_zero,
    analyticOrderNatAt_eq_zero_iff_ne hf hf0]
  by_cases hz : z ∈ U <;> simp [hz]

/-- `Δ log |f| = 2π ∑ δ_a`, from the library. -/
private theorem isWeakLogModulus_log_norm_entire (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    IsWeakLogModulus univ (fun z ↦ Real.log ‖f z‖) (analyticOrderNatAt f) := by
  exact isWeakLogModulus_log_norm isOpen_univ (fun z _ ↦ hf.analyticAt z) fun z _ ↦
    (Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top_of_ne_zero hf hf0 z)).symm

/-- `log |f|` is locally integrable for a nonzero entire function `f`. -/
theorem locallyIntegrable_log_norm (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    LocallyIntegrable (fun z ↦ Real.log ‖f z‖) :=
  locallyIntegrableOn_univ.1 (isWeakLogModulus_log_norm_entire hf hf0).locallyIntegrableOn

/-- `Δ log |f| = 2π n` in the sense of distributions. -/
theorem integral_zeroMeasure (hf : Differentiable ℂ f) (hf0 : f ≠ 0) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    ∫ z, ψ z ∂zeroMeasure f = (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖f z‖ := by
  have h := (isWeakLogModulus_log_norm_entire hf hf0).integral_mul_laplacian ψ hψ hψc
    (subset_univ _)
  simp_rw [mul_comm (Δ ψ _)]
  rw [h, inv_mul_cancel_left₀ (by positivity),
    integral_zeroMeasure_eq_sum hf hf0 hψc fun z hz ↦ image_eq_zero_of_notMem_tsupport hz]
  refine (finsum_eq_sum_of_support_subset _ fun z hz ↦ ?_).symm
  have hz' : (analyticOrderNatAt f z : ℝ) ≠ 0 ∧ ψ z ≠ 0 := mul_ne_zero_iff.1 hz
  refine (Set.Finite.coe_toFinset _).symm ▸ ⟨subset_tsupport _ hz'.2, ?_⟩
  by_contra hfz
  exact hz'.1 (Nat.cast_eq_zero.2 ((analyticOrderNatAt_eq_zero_iff_ne hf hf0 z).2 hfz))

/-- The zeros of a nonzero entire function form a countable set. -/
private theorem countable_zeros (hf : Differentiable ℂ f) (hf0 : f ≠ 0) :
    {z | f z = 0}.Countable := by
  have h : {z | f z = 0} = ⋃ n : ℕ, closedBall (0 : ℂ) n ∩ {z | f z = 0} := by
    rw [← iUnion_inter, iUnion_closedBall_nat, univ_inter]
  rw [h]
  exact countable_iUnion fun n ↦ (finite_zeros_inter hf hf0 (isCompact_closedBall _ _)).countable

end Deterministic

section Random

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {a : ℕ → Ω → ℂ} {u : ℕ → ℂ → ℂ}

/-- If `K(z, z) > 0` then almost surely the Gaussian analytic function does not vanish at `z`. -/
theorem ae_gaf_ne_zero (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) {z : ℂ}
    (hz : 0 < (covKernel u z z).re) : ∀ᵐ ω ∂P, gaf u a ω z ≠ 0 := by
  have h := hasLaw_normGaf_apply hu ha hz
  have h0 : ∀ᵐ w ∂stdComplexGaussian, w ≠ 0 :=
    (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne volume 0)
  rw [← h.map_eq] at h0
  filter_upwards [ae_of_ae_map h.aemeasurable h0] with ω hω hg
  exact hω (by rw [normGaf, hg, zero_div])

/-- Almost surely `∑ aₙ uₙ` is a nonzero entire function. -/
private theorem ae_gaf_entire_ne_zero (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) : ∀ᵐ ω ∂P, Differentiable ℂ (gaf u a ω) ∧ gaf u a ω ≠ 0 := by
  filter_upwards [ae_differentiable_gaf hu ha, ae_gaf_ne_zero hu ha (hK 0)] with ω h1 h2
  exact ⟨h1, fun h ↦ h2 (by rw [h, Pi.zero_apply])⟩

/-- The linear statistics in terms of the normalized function `f̂`. -/
theorem ae_integral_zeroMeasure_gaf (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψc : HasCompactSupport ψ) :
    ∀ᵐ ω ∂P, ∫ z, ψ z ∂zeroMeasure (gaf u a ω) =
      (2 * Real.pi)⁻¹ * (∫ z, Δ ψ z * Real.log ‖normGaf u a ω z‖) +
        (4 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log (covKernel u z z).re := by
  filter_upwards [ae_gaf_entire_ne_zero hu hK ha] with ω ⟨hd, h0⟩
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (WithTop.coe_le_coe.2 le_top)
  have hΔ : Continuous (Δ ψ) := hψ2.continuous_laplacian
  have hK1 : Continuous fun z ↦ Real.log (covKernel u z z).re :=
    Continuous.log (continuous_re.comp
      (hu.continuous_covKernel.comp (continuous_id.prodMk continuous_id))) fun z ↦ (hK z).ne'
  have hi1 : Integrable fun z ↦ Δ ψ z * Real.log ‖gaf u a ω z‖ := by
    have h := (locallyIntegrable_log_norm hd h0).integrable_smul_left_of_hasCompactSupport hΔ
      hψc.laplacian
    exact h
  have hi2 : Integrable fun z ↦ Δ ψ z * Real.log (covKernel u z z).re :=
    (hΔ.mul hK1).integrable_of_hasCompactSupport hψc.laplacian.mul_right
  have hae : (fun z ↦ Δ ψ z * Real.log ‖normGaf u a ω z‖) =ᵐ[volume] fun z ↦
      Δ ψ z * Real.log ‖gaf u a ω z‖ - 2⁻¹ * (Δ ψ z * Real.log (covKernel u z z).re) := by
    filter_upwards [(countable_zeros hd h0).ae_notMem volume] with z hz
    have hs : 0 < √(covKernel u z z).re := Real.sqrt_pos.2 (hK z)
    rw [normGaf, norm_div, norm_real, Real.norm_of_nonneg hs.le,
      Real.log_div (norm_ne_zero_iff.2 hz) hs.ne', Real.log_sqrt (hK z).le]
    ring
  rw [integral_zeroMeasure hd h0 hψ hψc, integral_congr_ae hae,
    integral_sub hi1 (hi2.const_mul _), integral_const_mul,
    show (4 * Real.pi)⁻¹ = (2 * Real.pi)⁻¹ * 2⁻¹ by rw [← mul_inv]; ring_nf]
  ring

/-- The smooth linear statistics of the zeros are random variables. -/
theorem aemeasurable_integral_zeroMeasure (hu : IsGAFSystem u)
    (hK : ∀ z, 0 < (covKernel u z z).re) (ha : IsGaussianSeq a P) {ψ : ℂ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    AEMeasurable (fun ω ↦ ∫ z, ψ z ∂zeroMeasure (gaf u a ω)) P := by
  obtain ⟨F, hF, hFae⟩ := exists_measurable_gaf hu ha
  have hΔ : Continuous (Δ ψ) := (hψ.of_le (WithTop.coe_le_coe.2 le_top)).continuous_laplacian
  have hm : StronglyMeasurable
      (Function.uncurry fun ω z ↦ Δ ψ z * Real.log ‖F ω z‖) :=
    ((hΔ.measurable.comp measurable_snd).mul hF.norm.log).stronglyMeasurable
  refine ⟨fun ω ↦ (2 * Real.pi)⁻¹ * ∫ z, Δ ψ z * Real.log ‖F ω z‖,
    (hm.integral_prod_right (ν := volume)).measurable.const_mul _, ?_⟩
  filter_upwards [ae_gaf_entire_ne_zero hu hK ha, hFae] with ω ⟨hd, h0⟩ hω
  rw [integral_zeroMeasure hd h0 hψ hψc]
  simp_rw [hω]

/-- The number of zeros in a bounded open set is a random variable. -/
theorem aemeasurable_zeroMeasure (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) {U : Set ℂ} (hU : IsOpen U) (hUb : Bornology.IsBounded U) :
    AEMeasurable (fun ω ↦ zeroMeasure (gaf u a ω) U) P := by
  obtain ⟨φ, hsupp, hφ, hrange⟩ := hU.exists_contDiff_support_eq (n := (⊤ : ℕ∞))
  set ψ : ℕ → ℂ → ℝ := fun k z ↦ Real.smoothTransition (k * φ z) with hψ
  have hψd : ∀ k, ContDiff ℝ (⊤ : ℕ∞) (ψ k) := fun k ↦
    Real.smoothTransition.contDiff.comp (contDiff_const.mul hφ)
  have hψ0 : ∀ k, ∀ z ∉ U, ψ k z = 0 := fun k z hz ↦ by
    have : φ z = 0 := by rwa [← hsupp, Function.notMem_support] at hz
    simp [hψ, this]
  have hψc : ∀ k, HasCompactSupport (ψ k) := fun k ↦
    HasCompactSupport.intro hUb.isCompact_closure fun z hz ↦
      hψ0 k z fun h ↦ hz (subset_closure h)
  have hlim : ∀ z, Tendsto (fun k ↦ ψ k z) atTop (𝓝 (U.indicator 1 z)) := by
    intro z
    by_cases hz : z ∈ U
    · have hpos : 0 < φ z := (hrange (mem_range_self z)).1.lt_of_ne'
        (by rwa [← hsupp] at hz)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1]
        with k hk
      rw [indicator_of_mem hz, Pi.one_apply]
      exact (Real.smoothTransition.one_of_one_le hk).symm
    · simp [hψ0 _ z hz, hz]
  refine aemeasurable_of_tendsto_metrizable_ae'
    (f := fun k ω ↦ ENNReal.ofReal (∫ z, ψ k z ∂zeroMeasure (gaf u a ω)))
    (fun k ↦ (aemeasurable_integral_zeroMeasure hu hK ha (hψd k) (hψc k)).ennreal_ofReal) ?_
  filter_upwards [ae_gaf_entire_ne_zero hu hK ha] with ω ⟨hd, h0⟩
  rw [zeroMeasure_eq_sum hd h0 hUb.isCompact_closure hU.measurableSet subset_closure]
  have h : ∀ k, ENNReal.ofReal (∫ z, ψ k z ∂zeroMeasure (gaf u a ω)) =
      ∑ z ∈ (finite_zeros_inter hd h0 hUb.isCompact_closure).toFinset,
        (analyticOrderNatAt (gaf u a ω) z : ℝ≥0∞) * ENNReal.ofReal (ψ k z) := fun k ↦ by
    rw [integral_zeroMeasure_eq_sum hd h0 hUb.isCompact_closure
      fun z hz ↦ hψ0 k z fun h ↦ hz (subset_closure h),
      ENNReal.ofReal_sum_of_nonneg fun z _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Real.smoothTransition.nonneg _)]
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simp_rw [h]
  refine tendsto_finsetSum _ fun z _ ↦ ENNReal.Tendsto.const_mul ?_
    (Or.inr (ENNReal.natCast_ne_top _))
  have he : U.indicator (1 : ℂ → ℝ≥0∞) z = ENNReal.ofReal (U.indicator 1 z) := by
    by_cases hz : z ∈ U <;> simp [hz]
  rw [he]
  exact ENNReal.tendsto_ofReal (hlim z)

/-- For entire `g` and `v`, the numbers `y` for which `g + y v` has a double zero outside the
zeros of `v` form a countable set. -/
private theorem countable_setOf_double_zero {g v : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hv : Differentiable ℂ v) :
    {y : ℂ | ∃ z, v z ≠ 0 ∧ g z + y * v z = 0 ∧ deriv g z + y * deriv v z = 0}.Countable := by
  set W : ℂ → ℂ := fun z ↦ deriv g z * v z - g z * deriv v z with hW
  have hderiv : ∀ {h : ℂ → ℂ}, Differentiable ℂ h → Differentiable ℂ (deriv h) := fun hh z ↦
    ((hh.analyticAt z).deriv).differentiableAt
  have hWd : Differentiable ℂ W := ((hderiv hg).mul hv).sub (hg.mul (hderiv hv))
  have hsol : ∀ y z, v z ≠ 0 → g z + y * v z = 0 → deriv g z + y * deriv v z = 0 →
      y = -g z / v z ∧ W z = 0 := by
    intro y z hz h1 h2
    refine ⟨?_, ?_⟩
    · rw [eq_div_iff hz]
      linear_combination h1
    · simp only [hW]
      linear_combination v z * h2 - deriv v z * h1
  by_cases hW0 : W = 0
  · by_cases hv0 : ∃ z₁, v z₁ ≠ 0
    · obtain ⟨z₁, hz₁⟩ := hv0
      set c := g z₁ / v z₁
      obtain ⟨r, hr, hrv⟩ := Metric.eventually_nhds_iff_ball.1
        (hv.continuous.continuousAt.eventually_ne hz₁)
      have hq : ∀ z ∈ ball z₁ r, g z / v z = c := fun z hz ↦ by
        refine isOpen_ball.is_const_of_deriv_eq_zero (f := fun z ↦ g z / v z)
          (convex_ball z₁ r).isPreconnected
          (fun w hw ↦ ((hg w).div (hv w) (hrv w hw)).differentiableWithinAt)
          (fun w hw ↦ ?_) hz (mem_ball_self hr)
        rw [deriv_fun_div (hg w) (hv w) (hrv w hw)]
        have : W w = 0 := by rw [hW0, Pi.zero_apply]
        simp only [hW] at this
        rw [this, zero_div, Pi.zero_apply]
      have hall : EqOn (fun z ↦ g z - c * v z) 0 univ := by
        refine AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (fun w _ ↦ (hg.sub (hv.const_mul c)).analyticAt w) isPreconnected_univ (mem_univ z₁) ?_
        filter_upwards [ball_mem_nhds z₁ hr] with z hz
        rw [Pi.zero_apply, sub_eq_zero, ← hq z hz, div_mul_cancel₀ _ (hrv z hz)]
      refine (countable_singleton (-c)).mono fun y ⟨z, hz, h1, h2⟩ ↦ ?_
      have hgz : g z = c * v z := sub_eq_zero.1 (hall (mem_univ z))
      rw [mem_singleton_iff, (hsol y z hz h1 h2).1, hgz, neg_div, mul_div_cancel_right₀ _ hz]
    · refine countable_empty.mono fun y ⟨z, hz, _⟩ ↦ hv0 ⟨z, hz⟩
  · refine ((countable_zeros hWd hW0).image fun z ↦ -g z / v z).mono fun y ⟨z, hz, h1, h2⟩ ↦ ?_
    obtain ⟨hy, hWz⟩ := hsol y z hz h1 h2
    exact ⟨z, hWz, hy.symm⟩

/-- Replacing the `n`-th variable of an independent sequence by zero gives a random sequence
which is independent of the `n`-th variable. -/
private theorem indepFun_update_zero (hm : ∀ n, Measurable (a n)) (hind : iIndepFun a P)
    (n : ℕ) : IndepFun (fun ω ↦ Function.update (fun m ↦ a m ω) n 0) (a n) P := by
  have h := indep_iSup_of_disjoint (m := fun m ↦ MeasurableSpace.comap (a m) inferInstance)
    (fun m ↦ (hm m).comap_le) hind (S := {n}ᶜ) (T := {n}) disjoint_compl_left
  rw [IndepFun_iff_Indep]
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left h ?_)
    (le_iSup₂_of_le n rfl le_rfl)
  refine Measurable.comap_le (@Measurable.of_eval _ _ _ (_) _ _ fun m ↦ ?_)
  by_cases hmn : m = n
  · subst hmn
    simp only [Function.update_self]
    exact measurable_const
  · simp only [Function.update_of_ne hmn]
    exact Measurable.of_comap_le (le_iSup₂_of_le m hmn le_rfl)

/-- The sum of the series `∑ xₘ uₘ(z)`, as a limit of the partial sums. -/
private noncomputable def seriesSum (u : ℕ → ℂ → ℂ) (x : ℕ → ℂ) (z : ℂ) : ℂ :=
  limUnder atTop fun N ↦ ∑ m ∈ Finset.range N, x m * u m z

/-- The sum of a series is a measurable function of its coefficients. -/
private theorem measurable_seriesSum (u : ℕ → ℂ → ℂ) (z : ℂ) :
    Measurable fun x ↦ seriesSum u x z :=
  (StronglyMeasurable.limUnder (l := atTop)
    (f := fun N (x : ℕ → ℂ) ↦ ∑ m ∈ Finset.range N, x m * u m z) fun _ ↦
      (Finset.measurable_sum _ fun m _ ↦
        (measurable_pi_apply m).mul_const _).stronglyMeasurable).measurable

/-- Almost surely the series without its `n`-th term is an entire function, which can be
differentiated term by term, and `f = (series without the `n`-th term) + aₙ uₙ`. -/
private theorem ae_gaf_eq_seriesSum_update (hu : IsGAFSystem u) (ha : IsGaussianSeq a P) (n : ℕ) :
    ∀ᵐ ω ∂P, ∀ x, x = Function.update (fun m ↦ a m ω) n 0 →
      Differentiable ℂ (seriesSum u x) ∧
      (∀ z, seriesSum (fun m ↦ deriv (u m)) x z = deriv (seriesSum u x) z) ∧
      gaf u a ω = fun z ↦ seriesSum u x z + a n ω * u n z := by
  filter_upwards [ae_tendstoLocallyUniformly_gaf hu ha] with ω hω x hx
  set S : ℕ → ℂ → ℂ := fun N z ↦ ∑ m ∈ Finset.range N, x m * u m z with hS
  have hsum : ∀ N, n < N → ∀ z, S N z =
      (∑ m ∈ Finset.range N, a m ω * u m z) - a n ω * u n z := by
    intro N hN z
    have hn : n ∈ Finset.range N := Finset.mem_range.2 hN
    simp only [hS, hx]
    rw [← Finset.sum_erase_add _ _ hn, ← Finset.sum_erase_add _ (fun m ↦ a m ω * u m z) hn,
      Function.update_self, zero_mul, add_zero, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  set g : ℂ → ℂ := fun z ↦ gaf u a ω z - a n ω * u n z with hg
  have hconv : TendstoLocallyUniformlyOn S g atTop univ := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).2 fun K _ hKc ↦ ?_
    have h := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ).1
      (tendstoLocallyUniformlyOn_univ.2 hω) K (subset_univ _) hKc
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε, eventually_gt_atTop n] with N hN hnN z hz
    rw [hsum N hnN, hg, dist_sub_right]
    exact hN z hz
  have hGg : seriesSum u x = g := funext fun z ↦ (hconv.tendsto_at (mem_univ z)).limUnder_eq
  have hSd : ∀ N, Differentiable ℂ (S N) := fun N ↦
    Differentiable.fun_sum fun m _ ↦ (hu.differentiable m).const_mul _
  have hgd : DifferentiableOn ℂ g univ :=
    hconv.differentiableOn (.of_forall fun N ↦ (hSd N).differentiableOn) isOpen_univ
  refine ⟨hGg ▸ differentiableOn_univ.1 hgd, fun z ↦ ?_,
    funext fun z ↦ by rw [hGg, hg, sub_add_cancel]⟩
  have hd := hconv.deriv (.of_forall fun N ↦ (hSd N).differentiableOn) isOpen_univ
  have he : ∀ N, deriv (S N) z = ∑ m ∈ Finset.range N, x m * deriv (u m) z := fun N ↦ by
    simp only [hS]
    rw [deriv_fun_sum fun m _ ↦ ((hu.differentiable m) z).const_mul _]
    exact Finset.sum_congr rfl fun m _ ↦ deriv_const_mul _ (hu.differentiable m z)
  rw [hGg]
  exact ((hd.tendsto_at (mem_univ z)).congr he).limUnder_eq

/-- Let `Gₓ` be a family of functions, measurable in the parameter `x`, and `v` an entire
function.  There is a measurable set of pairs `(x, y)` whose section at every `x` with `Gₓ` entire
is the set of the `y` for which `Gₓ + y v` has a double zero outside the zeros of `v`. -/
private theorem exists_measurableSet_double_zero {α : Type*} [MeasurableSpace α]
    {G G' : α → ℂ → ℂ} (hGm : ∀ z, Measurable fun x ↦ G x z)
    (hG'm : ∀ z, Measurable fun x ↦ G' x z) {v : ℂ → ℂ} (hvd : Differentiable ℂ v) :
    ∃ E : Set (α × ℂ), MeasurableSet E ∧ ∀ x, Differentiable ℂ (G x) →
      (∀ z, G' x z = deriv (G x) z) → Prod.mk x ⁻¹' E =
        {y | ∃ z, v z ≠ 0 ∧ G x z + y * v z = 0 ∧ deriv (G x) z + y * deriv v z = 0} := by
  have hvd' : Differentiable ℂ (deriv v) := fun z ↦ ((hvd.analyticAt z).deriv).differentiableAt
  -- compact sets on which `v` does not vanish, with countable dense subsets
  set Kc : ℕ → ℕ → Set ℂ := fun j k ↦ closedBall 0 j ∩ {z | 1 / ((k : ℝ) + 1) ≤ ‖v z‖}
  have hKcc : ∀ j k, IsCompact (Kc j k) := fun j k ↦
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const hvd.continuous.norm)
  have hdense : ∀ j k, ∃ D ⊆ Kc j k, D.Countable ∧ Kc j k ⊆ closure D := fun j k ↦
    (hKcc j k).isSeparable.exists_countable_dense_subset
  choose D hDK hDc hKD using hdense
  set Φ : α × ℂ → ℂ → ℝ := fun p z ↦
    ‖G p.1 z + p.2 * v z‖ + ‖G' p.1 z + p.2 * deriv v z‖ with hΦ
  have hΦm : ∀ z, Measurable fun p ↦ Φ p z := fun z ↦
    ((((hGm z).comp measurable_fst).add (measurable_snd.mul_const _)).norm).add
      ((((hG'm z).comp measurable_fst).add (measurable_snd.mul_const _)).norm)
  refine ⟨⋃ (j : ℕ) (k : ℕ), ⋂ q : ℕ, ⋃ z ∈ D j k, {p | Φ p z < 1 / ((q : ℝ) + 1)},
    .iUnion fun j ↦ .iUnion fun k ↦ .iInter fun q ↦ .biUnion (hDc j k) fun z _ ↦
      measurableSet_lt (hΦm z) measurable_const, fun x hGd hG'e ↦ ?_⟩
  have hcont : ∀ y, Continuous (Φ (x, y)) := fun y ↦ by
    simp only [hΦ, hG'e]
    have : Differentiable ℂ (deriv (G x)) := fun z ↦ ((hGd.analyticAt z).deriv).differentiableAt
    exact ((hGd.continuous.add (continuous_const.mul hvd.continuous)).norm).add
      ((this.continuous.add (continuous_const.mul hvd'.continuous)).norm)
  ext y
  simp only [preimage_iUnion, preimage_iInter, mem_iUnion, mem_iInter, mem_preimage,
    mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨j, k, hy⟩
    obtain ⟨z₀, hz₀, -⟩ := hy 0
    obtain ⟨z, hz, hmin⟩ :=
      (hKcc j k).exists_isMinOn ⟨z₀, hDK j k hz₀⟩ (hcont y).continuousOn
    have h0 : Φ (x, y) z ≤ 0 := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨q, hq⟩ := exists_nat_one_div_lt hε
      obtain ⟨w, hw, hwq⟩ := hy q
      rw [zero_add]
      exact (hmin (hDK j k hw)).trans_lt (hwq.trans hq)
    have h1 := norm_nonneg (G x z + y * v z)
    have h2 := norm_nonneg (G' x z + y * deriv v z)
    simp only [hΦ] at h0
    refine ⟨z, norm_pos_iff.1 (lt_of_lt_of_le Nat.one_div_pos_of_nat hz.2),
      norm_le_zero_iff.1 (by linarith), ?_⟩
    rw [← hG'e]
    exact norm_le_zero_iff.1 (by linarith)
  · rintro ⟨z, hz, h0, h1⟩
    obtain ⟨j, hj⟩ := exists_nat_ge ‖z‖
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.2 hz)
    have hzK : z ∈ Kc j k := ⟨mem_closedBall_zero_iff.2 hj, hk.le⟩
    have hΦz : Φ (x, y) z = 0 := by
      simp only [hΦ, hG'e]
      rw [h0, h1, norm_zero, add_zero]
    refine ⟨j, k, fun q ↦ ?_⟩
    have hopen : IsOpen {w | Φ (x, y) w < 1 / ((q : ℝ) + 1)} :=
      isOpen_lt (hcont y) continuous_const
    obtain ⟨w, hw, hwD⟩ := mem_closure_iff.1 (hKD j k hzK) _ hopen
      (by rw [mem_ofPred_eq, hΦz]; exact Nat.one_div_pos_of_nat)
    exact ⟨w, hwD, hw⟩

/-- Almost surely all the zeros are simple. -/
theorem ae_deriv_ne_zero (hu : IsGAFSystem u) (hK : ∀ z, 0 < (covKernel u z z).re)
    (ha : IsGaussianSeq a P) :
    ∀ᵐ ω ∂P, ∀ z, gaf u a ω z = 0 → deriv (gaf u a ω) z ≠ 0 := by
  have := ha.isProbabilityMeasure
  obtain ⟨a', hm, ha', hae⟩ := ha.exists_measurable
  have hgaf : ∀ᵐ ω ∂P, gaf u a ω = gaf u a' ω := by
    filter_upwards [hae] with ω hω
    funext z
    simp only [gaf, hω]
  -- it is enough to treat each `n` separately
  suffices h : ∀ n, ∀ᵐ ω ∂P, ∀ z, u n z ≠ 0 → gaf u a' ω z = 0 →
      deriv (gaf u a' ω) z ≠ 0 by
    filter_upwards [hgaf, ae_all_iff.2 h] with ω hω h z hz
    rw [hω] at hz ⊢
    obtain ⟨n, hn⟩ : ∃ n, u n z ≠ 0 := by
      by_contra hc
      push Not at hc
      have := hK z
      simp [covKernel, hc] at this
    exact h n z hn hz
  intro n
  have hvd : Differentiable ℂ (u n) := hu.differentiable n
  -- the other coefficients
  set X : Ω → ℕ → ℂ := fun ω ↦ Function.update (fun m ↦ a' m ω) n 0 with hX
  have hXm : Measurable X := Measurable.of_eval fun m ↦ by
    by_cases hmn : m = n
    · subst hmn
      simp only [hX, Function.update_self]
      exact measurable_const
    · simp only [hX, Function.update_of_ne hmn]
      exact hm m
  have hind : IndepFun X (a' n) P := indepFun_update_zero hm ha'.iIndepFun n
  obtain ⟨E, hEm, hE⟩ := exists_measurableSet_double_zero (measurable_seriesSum u)
    (measurable_seriesSum fun m ↦ deriv (u m)) hvd
  have hgood : ∀ᵐ ω ∂P, Differentiable ℂ (seriesSum u (X ω)) ∧
      (∀ z, seriesSum (fun m ↦ deriv (u m)) (X ω) z = deriv (seriesSum u (X ω)) z) ∧
      gaf u a' ω = fun z ↦ seriesSum u (X ω) z + a' n ω * u n z :=
    (ae_gaf_eq_seriesSum_update hu ha' n).mono fun ω h ↦ h (X ω) rfl
  -- the sections of `E` are countable
  have hnull : ∀ᵐ ω ∂P, properComplexGaussianScalar (Prod.mk (X ω) ⁻¹' E) = 0 := by
    filter_upwards [hgood] with ω ⟨hGd, hG'e, _⟩
    rw [hE _ hGd hG'e]
    exact (countable_setOf_double_zero hGd hvd).measure_zero _
  have hlaw : P.map (a' n) = properComplexGaussianScalar := by
    rw [(ha'.hasLaw n).map_eq, stdComplexGaussian_eq]
  have hzero : P ((fun ω ↦ (X ω, a' n ω)) ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (hXm.prodMk (hm n)) hEm,
      (indepFun_iff_map_prod_eq_prod_map_map hXm.aemeasurable (hm n).aemeasurable).1 hind,
      hlaw, Measure.prod_apply hEm, lintegral_map (measurable_measure_prodMk_left hEm) hXm]
    exact (lintegral_congr_ae hnull).trans lintegral_zero
  filter_upwards [hgood, compl_mem_ae_iff.2 hzero] with ω ⟨hGd, hG'e, hdec⟩ hω z hz h0 h1
  -- a double zero would give a point of `E`
  refine hω (?_ : a' n ω ∈ Prod.mk (X ω) ⁻¹' E)
  rw [hE _ hGd hG'e]
  refine ⟨z, hz, by rw [← h0, hdec], ?_⟩
  rw [← h1, hdec, deriv_fun_add (hGd z) ((hvd z).const_mul _), deriv_const_mul _ (hvd z)]

end Random

end RandomZeros
