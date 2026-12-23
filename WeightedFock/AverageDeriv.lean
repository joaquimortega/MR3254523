/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Differentiating averages over discs of radius one

Let `h : ℂ → F` and `h' : ℂ → (ℂ →L[ℝ] F)` be locally integrable and let `g n` be `C¹` functions
with `g n → h` and `D (g n) → h'` in `L¹` on every disc.  Then `x ↦ ∫_{D(0,1)} h(x-u) dm(u)` is
differentiable, with the continuous derivative `x ↦ ∫_{D(0,1)} h'(x-u) dm(u)`.

The proof differentiates under the integral sign for each `g n` and passes to the limit: the
averages of `g n` and of `D (g n)` converge uniformly on every disc.  This is the tool behind the
`C²` regularity of the function `ψ` of Section 3 of J. Marzo and J. Ortega-Cerdà, *Pointwise
estimates for the Bergman kernel of the weighted Fock space*, J. Geom. Anal. **19** (2009),
890–910; see `WeightedFock.AveragedPower`.
-/

open MeasureTheory Metric Set Filter Topology

public section

namespace WeightedFock

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The preimage of the disc `D(x, 1)` under `u ↦ x - u` is the unit disc. -/
theorem preimage_sub_left_ball (x : ℂ) : (fun u ↦ x - u) ⁻¹' ball x 1 = ball (0 : ℂ) 1 := by
  ext u
  simp [mem_ball, dist_eq_norm]

private theorem measurableEmbedding_sub_left (x : ℂ) :
    MeasurableEmbedding (fun u : ℂ ↦ x - u) :=
  (MeasurableEquiv.subLeft x).measurableEmbedding

/-- The change of variables `y = x - u` between the unit disc and the disc `D(x, 1)`. -/
theorem setIntegral_ball_comp_sub (h : ℂ → G) (x : ℂ) :
    ∫ u in ball (0 : ℂ) 1, h (x - u) = ∫ y in ball x 1, h y := by
  have hm := Measure.measurePreserving_sub_left (volume : Measure ℂ) x
  rw [← preimage_sub_left_ball x]
  exact hm.setIntegral_preimage_emb (measurableEmbedding_sub_left x) h (ball x 1)

omit [NormedSpace ℝ G] in
/-- A locally integrable function, translated and reflected, is integrable on the unit disc. -/
theorem integrableOn_ball_comp_sub {h : ℂ → G} (hh : LocallyIntegrable h volume) (x : ℂ) :
    IntegrableOn (fun u ↦ h (x - u)) (ball (0 : ℂ) 1) := by
  have hm := Measure.measurePreserving_sub_left (volume : Measure ℂ) x
  rw [← preimage_sub_left_ball x]
  exact (hm.integrableOn_comp_preimage (measurableEmbedding_sub_left x)).2
    ((hh.integrableOn_isCompact (isCompact_closedBall x 1)).mono_set ball_subset_closedBall)

/-- If `g n → h` in `L¹` on every disc, the integrals of `g n (x - u)` over the unit disc converge
to those of `h (x - u)`, uniformly for `x` in a disc. -/
theorem tendstoUniformlyOn_setIntegral_ball_comp_sub {g : ℕ → ℂ → G} {h : ℂ → G}
    (hg : ∀ n, LocallyIntegrable (g n) volume) (hh : LocallyIntegrable h volume)
    (hlim : ∀ R : ℝ, Tendsto (fun n ↦ ∫ y in ball (0 : ℂ) R, ‖g n y - h y‖) atTop (𝓝 0))
    (R : ℝ) :
    TendstoUniformlyOn (fun n x ↦ ∫ u in ball (0 : ℂ) 1, g n (x - u))
      (fun x ↦ ∫ u in ball (0 : ℂ) 1, h (x - u)) atTop (ball 0 R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro e he
  filter_upwards [(hlim (R + 1)).eventually_lt_const he] with n hn x hx
  rw [dist_comm, dist_eq_norm, ← integral_sub (integrableOn_ball_comp_sub (hg n) x)
    (integrableOn_ball_comp_sub hh x)]
  refine lt_of_le_of_lt (norm_integral_le_integral_norm _) (lt_of_le_of_lt ?_ hn)
  rw [setIntegral_ball_comp_sub (fun y ↦ ‖g n y - h y‖) x]
  refine setIntegral_mono_set ?_ (Eventually.of_forall fun y ↦ norm_nonneg _)
    (ae_of_all _ (ball_subset_ball' ?_))
  · exact ((((hg n).sub hh).integrableOn_isCompact (isCompact_closedBall 0 (R + 1))).mono_set
      ball_subset_closedBall).norm
  · have := mem_ball.1 hx
    linarith

/-- The integral of a continuous function of `x - u` over the unit disc depends
continuously on `x`. -/
theorem continuous_setIntegral_ball_comp_sub {h : ℂ → G} (hh : Continuous h) :
    Continuous fun x ↦ ∫ u in ball (0 : ℂ) 1, h (x - u) := by
  rw [← Measure.restrict_closedBall_eq_restrict_ball]
  exact continuous_parametric_integral_of_continuous (f := fun x u : ℂ ↦ h (x - u))
    (by fun_prop) (isCompact_closedBall 0 1)

/-- Differentiation under the integral sign for the integral of a `C¹` function of `x - u` over
the unit disc. -/
theorem hasFDerivAt_setIntegral_ball_comp_sub_of_contDiff {g : ℂ → G} (hg : ContDiff ℝ 1 g)
    (x : ℂ) :
    HasFDerivAt (fun x ↦ ∫ u in ball (0 : ℂ) 1, g (x - u))
      (∫ u in ball (0 : ℂ) 1, fderiv ℝ g (x - u)) x := by
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) (‖x‖ + 2)).exists_bound_of_continuousOn
    hg'.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z u ↦ g (z - u))
    (F' := fun z u ↦ fderiv ℝ g (z - u)) (bound := fun _ ↦ M) (ball_mem_nhds x one_pos)
    (Eventually.of_forall fun z ↦ ?_)
    (integrableOn_ball_comp_sub hg.continuous.locallyIntegrable x) ?_ ?_
    (integrableOn_const (measure_ball_lt_top.ne)) ?_
  · exact (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact (hg'.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu z hz
    refine hM _ (mem_closedBall_zero_iff.2 ?_)
    have h1 : ‖z - x‖ < 1 := by rwa [← dist_eq_norm]
    have h2 : ‖u‖ < 1 := mem_ball_zero_iff.1 hu
    have h3 : ‖z‖ ≤ ‖x‖ + ‖z - x‖ := norm_le_insert' z x
    linarith [norm_sub_le z u]
  · refine Eventually.of_forall fun u z _ ↦ ?_
    exact (((hg.differentiable one_ne_zero) (z - u)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const u)).congr_fderiv (ContinuousLinearMap.comp_id _)

/-- **Derivative of an average.** If `g n` are `C¹`, `g n → h` and `D (g n) → h'` in `L¹` on every
disc, then `x ↦ ∫_{D(0,1)} h(x-u)` has derivative `∫_{D(0,1)} h'(x-u)`, which is
continuous in `x`. -/
theorem hasFDerivAt_setIntegral_ball_comp_sub {g : ℕ → ℂ → G} {h : ℂ → G}
    {h' : ℂ → ℂ →L[ℝ] G} (hg : ∀ n, ContDiff ℝ 1 (g n)) (hh : LocallyIntegrable h volume)
    (hh' : LocallyIntegrable h' volume)
    (hlim : ∀ R : ℝ, Tendsto (fun n ↦ ∫ y in ball (0 : ℂ) R, ‖g n y - h y‖) atTop (𝓝 0))
    (hlim' : ∀ R : ℝ,
      Tendsto (fun n ↦ ∫ y in ball (0 : ℂ) R, ‖fderiv ℝ (g n) y - h' y‖) atTop (𝓝 0)) :
    (∀ x, HasFDerivAt (fun x ↦ ∫ u in ball (0 : ℂ) 1, h (x - u))
      (∫ u in ball (0 : ℂ) 1, h' (x - u)) x) ∧
      Continuous fun x ↦ ∫ u in ball (0 : ℂ) 1, h' (x - u) := by
  have hc : ∀ n, Continuous (fderiv ℝ (g n)) := fun n ↦ (hg n).continuous_fderiv one_ne_zero
  have hu' := tendstoUniformlyOn_setIntegral_ball_comp_sub
    (fun n ↦ (hc n).locallyIntegrable) hh' hlim'
  have hu := tendstoUniformlyOn_setIntegral_ball_comp_sub
    (fun n ↦ (hg n).continuous.locallyIntegrable) hh hlim
  have hmem : ∀ x : ℂ, x ∈ ball (0 : ℂ) (‖x‖ + 1) := fun x ↦ by simp
  refine ⟨fun x ↦ ?_, continuous_iff_continuousAt.2 fun x ↦ ?_⟩
  · exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_ball
      (hu' (‖x‖ + 1)).tendstoLocallyUniformlyOn
      (fun n z _ ↦ hasFDerivAt_setIntegral_ball_comp_sub_of_contDiff (hg n) z)
      (fun z hz ↦ (hu (‖x‖ + 1)).tendsto_at hz) (hmem x)
  · exact ((hu' (‖x‖ + 1)).continuousOn (Frequently.of_forall fun n ↦
      (continuous_setIntegral_ball_comp_sub (hc n)).continuousOn)).continuousAt
        (isOpen_ball.mem_nhds (hmem x))

end WeightedFock
