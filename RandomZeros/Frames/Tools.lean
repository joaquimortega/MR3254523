/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.System
public import RandomZeros.Kernel.Decay
public import WeightedFock.Integrability

/-!
# Auxiliary results for bases and frames of the Fock space

Three independent tools used in `RandomZeros.Frames`:

* sums of integrals over the discs `D^{1/2}(pₙ)` for a sequence with bounded count;
* the Hilbert space structure of `F²_φ`, with the evaluations as continuous linear maps;
* frames of a Hilbert space indexed by `ℕ`, their operator and its inverse.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

public section

namespace RandomZeros.FramesTools

/-! ### Sequences with bounded count -/

section Counting

variable {μ : Measure ℂ} {Cd : ℝ≥0} {ι : Type} {p : ι → ℂ} {N : ℕ}

/-- A set all of whose finite subsets have at most `N` elements has at most `N` elements. -/
theorem encard_le_of_forall_finset {α : Type*} {s : Set α} {N : ℕ}
    (h : ∀ t : Finset α, (∀ a ∈ t, a ∈ s) → t.card ≤ N) : s.encard ≤ N := by
  by_contra hs
  have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ s.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (not_le.1 hs)
  obtain ⟨t, hts, ht⟩ := exists_subset_encard_eq h1
  have htf : t.Finite := finite_of_encard_eq_coe ht
  have := h htf.toFinset fun a ha ↦ hts (htf.mem_toFinset.1 ha)
  rw [htf.encard_eq_coe_toFinset_card, Nat.cast_inj] at ht
  omega

/-- A point of `D^{1/2}(q)` sees `q` in its disc `D^1`. -/
theorem mem_rhoBall_one_of_mem_half {q w : ℂ} (hw : w ∈ rhoBall μ q (1 / 2)) :
    q ∈ rhoBall μ w 1 := by
  rw [rhoBall, mem_ball] at hw ⊢
  have h := massRadius_le_add_dist μ q w
  rw [dist_comm q w] at h ⊢
  linarith

/-- Bounded overlap of the discs `D^{1/2}(pₙ)`. -/
theorem sum_setLIntegral_le (hp : ∀ w, {n | p n ∈ rhoBall μ w 1}.encard ≤ N) (ν : Measure ℂ)
    {H : ℂ → ℝ≥0∞} (hH : Measurable H) {T : Set ℂ} (hT : MeasurableSet T) (s : Finset ι)
    (hs : ∀ n ∈ s, rhoBall μ (p n) (1 / 2) ⊆ T) :
    ∑ n ∈ s, ∫⁻ w in rhoBall μ (p n) (1 / 2), H w ∂ν ≤ N * ∫⁻ w in T, H w ∂ν := by
  classical
  have hm : ∀ n, MeasurableSet (rhoBall μ (p n) (1 / 2)) := fun n ↦ measurableSet_ball
  simp_rw [← lintegral_indicator (hm _)]
  rw [← lintegral_finsetSum _ fun n _ ↦ hH.indicator (hm n), ← lintegral_indicator hT,
    ← lintegral_const_mul _ (hH.indicator hT)]
  refine lintegral_mono fun w ↦ ?_
  have hsum : ∑ n ∈ s, (rhoBall μ (p n) (1 / 2)).indicator H w =
      (s.filter fun n ↦ w ∈ rhoBall μ (p n) (1 / 2)).card * H w := by
    simp_rw [indicator_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (s.filter fun n ↦ w ∈ rhoBall μ (p n) (1 / 2)).card ≤ N := by
    have : ((s.filter fun n ↦ w ∈ rhoBall μ (p n) (1 / 2) : Finset ι) : Set ι) ⊆
        {n | p n ∈ rhoBall μ w 1} := fun n hn ↦
      mem_rhoBall_one_of_mem_half (Finset.mem_filter.1 hn).2
    have := (encard_le_encard this).trans (hp w)
    rwa [encard_coe_eq_coe_finsetCard, Nat.cast_le] at this
  rw [hsum]
  by_cases hw : w ∈ T
  · rw [indicator_of_mem hw]
    gcongr
  · have : (s.filter fun n ↦ w ∈ rhoBall μ (p n) (1 / 2)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun n hn h ↦ hw (hs n hn h)
    rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact zero_le

/-- The terms of Lemma 2.7 for sums are bounded by integrals over the discs `D^{1/2}(pₙ)`. -/
theorem sum_exp_phiDist_le (Cd : ℝ≥0) {ε c k : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k)
    (N : ℕ) : ∃ c' K B : ℝ, 0 < c' ∧ 0 < K ∧ 0 < B ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (ι : Type) (p : ι → ℂ), (∀ w, {n | p n ∈ rhoBall μ w 1}.encard ≤ N) → ∀ (ζ : ℂ)
      (T : Set ℂ), MeasurableSet T → ∀ s : Finset ι, (∀ n ∈ s, rhoBall μ (p n) (1 / 2) ⊆ T) →
        ∑ n ∈ s, ENNReal.ofReal (dist (p n) ζ ^ k * Real.exp (-(c * phiDist μ (p n) ζ ^ ε))) ≤
          ENNReal.ofReal K * ((∫⁻ w in T, ENNReal.ofReal
              (dist w ζ ^ k * Real.exp (-(c' * phiDist μ w ζ ^ ε))) ∂sigmaMeasure μ) +
            ENNReal.ofReal (B * massRadius μ ζ ^ k) * ∫⁻ w in T, ENNReal.ofReal
              (dist w ζ ^ (0 : ℝ) * Real.exp (-(c' * phiDist μ w ζ ^ ε))) ∂sigmaMeasure μ) := by
  obtain ⟨M, hM, hnear⟩ := lemma2_6_near Cd 1
  obtain ⟨A, hA, hsig⟩ := sigma_rhoBall_bounds Cd 1
  set c₁ : ℝ := c / 2 ^ ε
  have hc₁0 : 0 < c₁ := by positivity
  obtain ⟨B, hB, hρk⟩ := massRadius_rpow_mul_exp_le Cd hε hc₁0 k
  set E : ℝ := Real.exp (c * M ^ ε)
  set K₀ : ℝ := E * 2 ^ k
  have hK₀0 : 0 < K₀ := by positivity
  refine ⟨c₁ / 2, K₀ * (4 * A) * (N + 1), B, by positivity, by positivity, hB,
    fun μ hμ ι p hp ζ T hT s hs ↦ ?_⟩
  set f₁ : ℂ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (dist w ζ ^ k * Real.exp (-(c₁ / 2 * phiDist μ w ζ ^ ε)))
  set f₀ : ℂ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (dist w ζ ^ (0 : ℝ) * Real.exp (-(c₁ / 2 * phiDist μ w ζ ^ ε)))
  have hphi : Continuous fun w ↦ phiDist μ w ζ :=
    (continuous_phiDist hμ).comp (by fun_prop : Continuous fun w : ℂ ↦ (w, ζ))
  have hmeas : ∀ m : ℝ, Measurable fun w ↦
      ENNReal.ofReal (dist w ζ ^ m * Real.exp (-(c₁ / 2 * phiDist μ w ζ ^ ε))) := by
    intro m
    have := hphi.measurable
    fun_prop
  set ρk := ENNReal.ofReal (B * massRadius μ ζ ^ k)
  set H : ℂ → ℝ≥0∞ := fun w ↦ f₁ w + ρk * f₀ w
  have hHm : Measurable H := (hmeas k).add (measurable_const.mul (hmeas 0))
  have hρζ := hμ.massRadius_pos ζ
  have key : ∀ n, ENNReal.ofReal
      (dist (p n) ζ ^ k * Real.exp (-(c * phiDist μ (p n) ζ ^ ε))) ≤
      ENNReal.ofReal (K₀ * (4 * A)) * ∫⁻ w in rhoBall μ (p n) (1 / 2), H w ∂sigmaMeasure μ := by
    intro n
    set a := dist (p n) ζ ^ k * Real.exp (-(c * phiDist μ (p n) ζ ^ ε)) with ha
    have hρp := hμ.massRadius_pos (p n)
    have hpt : ∀ w ∈ rhoBall μ (p n) (1 / 2), ENNReal.ofReal a ≤ ENNReal.ofReal K₀ * H w := by
      intro w hw
      rw [rhoBall, mem_ball, dist_comm] at hw
      have hwρ : dist (p n) w ≤ massRadius μ w := by
        have h := massRadius_le_add_dist μ (p n) w
        linarith
      have hdwp : phiDist μ w (p n) ≤ M := by
        rw [phiDist_comm]
        refine (hnear μ hμ (p n) w (by linarith)).2.trans ?_
        refine mul_le_of_le_one_right hM.le ?_
        rw [div_le_one hρp]
        linarith
      set d := phiDist μ (p n) ζ
      set d' := phiDist μ w ζ
      have hd0 : 0 ≤ d := phiDist_nonneg _ _ _
      have hd'0 : 0 ≤ d' := phiDist_nonneg _ _ _
      have htri : d' ≤ M + d := (phiDist_triangle μ w (p n) ζ).trans (by linarith)
      have hpow : d' ^ ε ≤ 2 ^ ε * (M ^ ε + d ^ ε) := by
        have h1 : d' ≤ 2 * max M d := by
          have := le_max_left M d
          have := le_max_right M d
          linarith
        have h2 : (max M d) ^ ε ≤ M ^ ε + d ^ ε := by
          rcases max_cases M d with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
          · exact le_add_of_nonneg_right (Real.rpow_nonneg hd0 _)
          · exact le_add_of_nonneg_left (Real.rpow_nonneg hM.le _)
        calc d' ^ ε ≤ (2 * max M d) ^ ε := Real.rpow_le_rpow hd'0 h1 hε.le
          _ = 2 ^ ε * (max M d) ^ ε := Real.mul_rpow (by norm_num) (le_max_of_le_left hM.le)
          _ ≤ _ := by gcongr
      have hexp : Real.exp (-(c * d ^ ε)) ≤ E * Real.exp (-(c₁ * d' ^ ε)) := by
        rw [show E = Real.exp (c * M ^ ε) from rfl, ← Real.exp_add, Real.exp_le_exp]
        have : c₁ * d' ^ ε ≤ c * (M ^ ε + d ^ ε) := by
          calc c₁ * d' ^ ε ≤ c₁ * (2 ^ ε * (M ^ ε + d ^ ε)) := by gcongr
            _ = _ := by
              rw [show c₁ = c / 2 ^ ε from rfl]
              field_simp
        linarith
      have hdist : dist (p n) ζ ^ k ≤ 2 ^ k * (dist w ζ ^ k + massRadius μ w ^ k) := by
        have h1 : dist (p n) ζ ≤ 2 * max (dist w ζ) (massRadius μ w) := by
          have := dist_triangle (p n) w ζ
          have := le_max_left (dist w ζ) (massRadius μ w)
          have := le_max_right (dist w ζ) (massRadius μ w)
          linarith
        have h2 : (max (dist w ζ) (massRadius μ w)) ^ k ≤ dist w ζ ^ k + massRadius μ w ^ k := by
          rcases max_cases (dist w ζ) (massRadius μ w) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
          · exact le_add_of_nonneg_right (Real.rpow_nonneg (massRadius_nonneg _ _) _)
          · exact le_add_of_nonneg_left (Real.rpow_nonneg dist_nonneg _)
        calc dist (p n) ζ ^ k ≤ (2 * max (dist w ζ) (massRadius μ w)) ^ k :=
              Real.rpow_le_rpow dist_nonneg h1 hk
          _ = 2 ^ k * (max (dist w ζ) (massRadius μ w)) ^ k :=
              Real.mul_rpow (by norm_num) (le_max_of_le_left dist_nonneg)
          _ ≤ _ := by gcongr
      have hρw : massRadius μ w ^ k * Real.exp (-(c₁ * d' ^ ε)) ≤
          B * massRadius μ ζ ^ k * Real.exp (-(c₁ / 2 * d' ^ ε)) := by
        have := hρk μ hμ ζ w
        rwa [phiDist_comm] at this
      have hhalf : Real.exp (-(c₁ * d' ^ ε)) ≤ Real.exp (-(c₁ / 2 * d' ^ ε)) := by
        rw [Real.exp_le_exp]
        have := mul_nonneg hc₁0.le (Real.rpow_nonneg hd'0 ε)
        linarith
      have hreal : a ≤ K₀ * (dist w ζ ^ k * Real.exp (-(c₁ / 2 * d' ^ ε)) +
          B * massRadius μ ζ ^ k * (dist w ζ ^ (0 : ℝ) * Real.exp (-(c₁ / 2 * d' ^ ε)))) := by
        rw [Real.rpow_zero, one_mul]
        calc a ≤ (2 ^ k * (dist w ζ ^ k + massRadius μ w ^ k)) *
              (E * Real.exp (-(c₁ * d' ^ ε))) :=
              mul_le_mul hdist hexp (Real.exp_nonneg _)
                (mul_nonneg (by positivity) (add_nonneg (Real.rpow_nonneg dist_nonneg _)
                  (Real.rpow_nonneg (massRadius_nonneg _ _) _)))
          _ = K₀ * (dist w ζ ^ k * Real.exp (-(c₁ * d' ^ ε)) +
              massRadius μ w ^ k * Real.exp (-(c₁ * d' ^ ε))) := by
              rw [show K₀ = E * 2 ^ k from rfl]
              ring
          _ ≤ _ := by
              gcongr
      refine (ENNReal.ofReal_le_ofReal hreal).trans_eq ?_
      have h1 : 0 ≤ dist w ζ ^ k := Real.rpow_nonneg dist_nonneg _
      have h2 : 0 ≤ B * massRadius μ ζ ^ k :=
        mul_nonneg hB.le (Real.rpow_nonneg hρζ.le _)
      rw [ENNReal.ofReal_mul hK₀0.le, ENNReal.ofReal_add (mul_nonneg h1 (Real.exp_nonneg _))
        (mul_nonneg h2 (mul_nonneg (Real.rpow_nonneg dist_nonneg _) (Real.exp_nonneg _))),
        ENNReal.ofReal_mul h2]
    have hint : ENNReal.ofReal a * sigmaMeasure μ (rhoBall μ (p n) (1 / 2)) ≤
        ENNReal.ofReal K₀ * ∫⁻ w in rhoBall μ (p n) (1 / 2), H w ∂sigmaMeasure μ := by
      rw [← setLIntegral_const, ← lintegral_const_mul _ hHm]
      exact setLIntegral_mono' measurableSet_ball hpt
    have hσ : ENNReal.ofReal (4 * A)⁻¹ ≤ sigmaMeasure μ (rhoBall μ (p n) (1 / 2)) := by
      refine le_trans (le_of_eq ?_) (hsig μ hμ (p n) (1 / 2) (by norm_num) (by norm_num)).1
      congr 1
      field_simp
      ring
    calc ENNReal.ofReal a = ENNReal.ofReal (4 * A) *
          (ENNReal.ofReal a * ENNReal.ofReal (4 * A)⁻¹) := by
          rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity),
            mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
      _ ≤ ENNReal.ofReal (4 * A) *
          (ENNReal.ofReal K₀ * ∫⁻ w in rhoBall μ (p n) (1 / 2), H w ∂sigmaMeasure μ) := by
          exact mul_le_mul' le_rfl ((mul_le_mul' le_rfl hσ).trans hint)
      _ = _ := by
          rw [ENNReal.ofReal_mul hK₀0.le]
          ring
  have hsplit : ∫⁻ w in T, H w ∂sigmaMeasure μ =
      (∫⁻ w in T, f₁ w ∂sigmaMeasure μ) + ρk * ∫⁻ w in T, f₀ w ∂sigmaMeasure μ := by
    rw [show H = fun w ↦ f₁ w + ρk * f₀ w from rfl, lintegral_add_left (hmeas k),
      lintegral_const_mul _ (hmeas 0)]
  calc ∑ n ∈ s, ENNReal.ofReal (dist (p n) ζ ^ k * Real.exp (-(c * phiDist μ (p n) ζ ^ ε)))
      ≤ ∑ n ∈ s, ENNReal.ofReal (K₀ * (4 * A)) *
          ∫⁻ w in rhoBall μ (p n) (1 / 2), H w ∂sigmaMeasure μ := Finset.sum_le_sum fun n _ ↦ key n
    _ ≤ ENNReal.ofReal (K₀ * (4 * A)) * (N * ∫⁻ w in T, H w ∂sigmaMeasure μ) := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_setLIntegral_le hp _ hHm hT s hs
    _ ≤ ENNReal.ofReal (K₀ * (4 * A) * (N + 1)) * ∫⁻ w in T, H w ∂sigmaMeasure μ := by
        rw [ENNReal.ofReal_mul (p := K₀ * (4 * A)) (by positivity),
          mul_assoc (ENNReal.ofReal (K₀ * (4 * A)))]
        refine mul_le_mul' le_rfl (mul_le_mul' ?_ le_rfl)
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    _ = _ := by rw [hsplit]

end Counting

/-! ### The Hilbert space `F²_φ` -/

noncomputable section Space

variable {φ : ℂ → ℝ} {μ : Measure ℂ}

/-- The Hilbert space `F²_φ`, as the Bergman space of the weight `φ + log ρ`. -/
abbrev FockH (φ : ℂ → ℝ) (μ : Measure ℂ) :=
  TauCeti.weightedBergmanSpace ℂ ⊤ (fockMeasure (fockWeight φ μ))

theorem isBergman (hφ : IsDoublingWeight φ μ) :
    TauCeti.IsBergmanMeasure ⊤ (fockMeasure (fockWeight φ μ)) :=
  isBergmanMeasure_fockMeasure (continuous_fockWeight hφ)

variable [TauCeti.IsBergmanMeasure ⊤ (fockMeasure (fockWeight φ μ))]

/-- The evaluation at `z`. -/
def ev (z : ℂ) : FockH φ μ →L[ℂ] ℂ :=
  TauCeti.WeightedBergmanSpace.evalCLM (U := ⊤) (μ := fockMeasure (fockWeight φ μ))
    (F := ℂ) (z := z) trivial

private theorem ev_eq (x : FockH φ μ) :
    (fun z ↦ ev z x) = TauCeti.WeightedBergmanSpace.representative x :=
  funext fun _ ↦ TauCeti.WeightedBergmanSpace.evalCLM_apply _ _

theorem memFockSpace_ev (hφ : IsDoublingWeight φ μ) (x : FockH φ μ) :
    MemFockSpace φ μ fun z ↦ ev z x := by
  rw [memFockSpace_iff hφ, memFock_two_iff (continuous_fockWeight hφ), ev_eq]
  exact ⟨differentiableOn_univ.1
      (TauCeti.WeightedBergmanSpace.differentiableOn_representative x),
    (Lp.memLp (x : Lp ℂ 2 (fockMeasure (fockWeight φ μ)))).ae_eq
      (TauCeti.WeightedBergmanSpace.coeFn_ae_eq_representative x)⟩

/-- Every element of `F²_φ` is given by an element of the Hilbert space. -/
theorem exists_ev_eq (hφ : IsDoublingWeight φ μ) {f : ℂ → ℂ} (hf : MemFockSpace φ μ f) :
    ∃ x : FockH φ μ, (fun z ↦ ev z x) = f := by
  rw [memFockSpace_iff hφ, memFock_two_iff (continuous_fockWeight hφ)] at hf
  have hd : DifferentiableOn ℂ f (⊤ : TopologicalSpace.Opens ℂ) := hf.1.differentiableOn
  refine ⟨TauCeti.WeightedBergmanSpace.of f hd hf.2, funext fun z ↦ ?_⟩
  exact (TauCeti.WeightedBergmanSpace.evalCLM_apply _ _).trans
    (TauCeti.WeightedBergmanSpace.representative_of f hd hf.2 trivial)

theorem inner_eq_fockInner (hφ : IsDoublingWeight φ μ) (x y : FockH φ μ) :
    ⟪x, y⟫_ℂ = fockInner φ μ (fun z ↦ ev z y) (fun z ↦ ev z x) := by
  have h : ∀ u : FockH φ μ, ∃ hu : MemLp (fun z ↦ ev z u) 2 (fockMeasure (fockWeight φ μ)),
      hu.toLp _ = (u : Lp ℂ 2 (fockMeasure (fockWeight φ μ))) := by
    intro u
    have hae : (u : Lp ℂ 2 (fockMeasure (fockWeight φ μ)))
        =ᵐ[fockMeasure (fockWeight φ μ)] fun z ↦ ev z u := by
      rw [ev_eq]
      exact TauCeti.WeightedBergmanSpace.coeFn_ae_eq_representative u
    have hu : MemLp (fun z ↦ ev z u) 2 (fockMeasure (fockWeight φ μ)) :=
      (Lp.memLp (u : Lp ℂ 2 (fockMeasure (fockWeight φ μ)))).ae_eq hae
    exact ⟨hu, Lp.ext (hu.coeFn_toLp.trans hae.symm)⟩
  obtain ⟨hx, ex⟩ := h x
  obtain ⟨hy, ey⟩ := h y
  rw [Submodule.coe_inner, ← ex, ← ey, inner_toLp_fockMeasure (continuous_fockWeight hφ),
    fockInner_eq_integral hφ]

theorem norm_sq_eq_fockNormSq (hφ : IsDoublingWeight φ μ) (x : FockH φ μ) :
    ‖x‖ ^ 2 = fockNormSq φ μ fun z ↦ ev z x := by
  have h := inner_eq_fockInner hφ x x
  rw [fockInner_self, inner_self_eq_norm_sq_to_K] at h
  have h' := congrArg Complex.re h
  simpa [← Complex.ofReal_pow] using h'

end Space

/-! ### Frames of a Hilbert space -/

section Frame

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A frame of `H` with constant `B`: `B⁻¹ ‖x‖² ≤ ∑ |⟨x, Uₙ⟩|² ≤ B ‖x‖²`. -/
structure IsFrame (U : ℕ → H) (B : ℝ) : Prop where
  pos : 0 < B
  summable : ∀ x, Summable fun n ↦ ‖⟪U n, x⟫_ℂ‖ ^ 2
  le : ∀ x, ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2
  ge : ∀ x, ‖x‖ ^ 2 ≤ B * ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2

/-- The analysis operator, the synthesis operator, and the inverse of the frame operator. -/
theorem IsFrame.exists_operators {U : ℕ → H} {B : ℝ} (h : IsFrame U B) :
    ∃ Si : H →L[ℂ] H,
      (∀ x y : H, ⟪Si x, y⟫_ℂ = ⟪x, Si y⟫_ℂ) ∧
      (∀ x, HasSum (fun n ↦ ⟪U n, Si x⟫_ℂ • U n) x) ∧
      (∀ x, HasSum (fun n ↦ ⟪U n, x⟫_ℂ • U n) (Si.inverse x)) ∧
      (∀ x, Si (Si.inverse x) = x) ∧ (∀ x, Si.inverse (Si x) = x) ∧
      (∀ x, ∑' n, ‖⟪U n, Si x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2) ∧
      ∀ (s : Finset ℕ) (b : ℕ → ℂ), ‖∑ n ∈ s, b n • U n‖ ^ 2 ≤ B * ∑ n ∈ s, ‖b n‖ ^ 2 := by
  have hmem : ∀ x, Memℓp (fun n ↦ ⟪U n, x⟫_ℂ) 2 := fun x ↦
    memℓp_gen (by simpa using h.summable x)
  have hsq : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, ‖y‖ ^ 2 = ∑' n, ‖y n‖ ^ 2 := by
    intro y
    have := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) y
    simpa using this
  let T₀ : H →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    { toFun := fun x ↦ ⟨fun n ↦ ⟪U n, x⟫_ℂ, hmem x⟩
      map_add' := fun x y ↦ by
        ext n
        exact inner_add_right _ _ _
      map_smul' := fun a x ↦ by
        ext n
        exact inner_smul_right _ _ _ }
  have hT₀ : ∀ x, ‖T₀ x‖ ^ 2 = ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2 := fun x ↦ hsq _
  have hbound : ∀ x, ‖T₀ x‖ ≤ √B * ‖x‖ := by
    intro x
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt h.pos.le, hT₀]
    exact h.le x
  set T := T₀.mkContinuous (√B) hbound
  set A := ContinuousLinearMap.adjoint T with hA
  have hTn : ‖T‖ ≤ √B := T₀.mkContinuous_norm_le (Real.sqrt_nonneg _) hbound
  have hAn : ‖A‖ ≤ √B := by
    rwa [hA, LinearIsometryEquiv.norm_map]
  have hAsingle : ∀ n (a : ℂ), A (lp.single 2 n a) = a • U n := by
    intro n a
    refine ext_inner_right ℂ fun x ↦ ?_
    rw [hA, ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, inner_smul_left]
    exact RCLike.inner_apply' _ _
  have hAsum : ∀ y : lp (fun _ : ℕ ↦ ℂ) 2, HasSum (fun n ↦ y n • U n) (A y) := by
    intro y
    have := (lp.hasSum_single (p := 2) ENNReal.ofNat_ne_top y).mapL A
    simpa only [hAsingle] using this
  set S := A ∘L T with hS
  have hSinner : ∀ x, ⟪S x, x⟫_ℂ = ((‖T x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [hS, ContinuousLinearMap.comp_apply, hA, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have hlow : ∀ x, ‖x‖ ^ 2 ≤ B * ‖T x‖ ^ 2 := fun x ↦ (h.ge x).trans_eq (by rw [← hT₀]; rfl)
  have hunit : IsUnit S := by
    refine S.isUnit_of_forall_le_norm_inner_map (c := (B.toNNReal)⁻¹)
      (inv_pos.2 (Real.toNNReal_pos.2 h.pos)) fun x ↦ ?_
    rw [hSinner, Complex.norm_of_nonneg (sq_nonneg _), NNReal.coe_inv,
      Real.coe_toNNReal B h.pos.le, ← div_eq_mul_inv, div_le_iff₀ h.pos, mul_comm]
    exact hlow x
  obtain ⟨u, hu⟩ := hunit
  set Si : H →L[ℂ] H := ↑u⁻¹
  have h1 : ∀ x, S (Si x) = x := by
    intro x
    have := congrArg (fun F : H →L[ℂ] H ↦ F x) u.mul_inv
    rw [← hu]
    exact this
  have h2 : ∀ x, Si (S x) = x := by
    intro x
    have := congrArg (fun F : H →L[ℂ] H ↦ F x) u.inv_mul
    rw [← hu]
    exact this
  have hinv : Si.inverse = S := ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext h2)
    (ContinuousLinearMap.ext h1)
  have hSsym : ∀ x y, ⟪S x, y⟫_ℂ = ⟪x, S y⟫_ℂ := by
    intro x y
    simp only [hS, ContinuousLinearMap.comp_apply, hA, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_right]
  have hsum : ∀ x, HasSum (fun n ↦ ⟪U n, x⟫_ℂ • U n) (S x) := fun x ↦ hAsum (T x)
  refine ⟨Si, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_, ?_, ?_, fun x ↦ ?_, fun s b ↦ ?_⟩
  · calc ⟪Si x, y⟫_ℂ = ⟪Si x, S (Si y)⟫_ℂ := by rw [h1]
      _ = ⟪S (Si x), Si y⟫_ℂ := (hSsym _ _).symm
      _ = ⟪x, Si y⟫_ℂ := by rw [h1]
  · simpa only [h1] using hsum (Si x)
  · rw [hinv]
    exact hsum x
  · rw [hinv]
    exact h2
  · rw [hinv]
    exact h1
  · set g := Si x with hg
    have hTg : ‖T g‖ ^ 2 = RCLike.re ⟪x, g⟫_ℂ := by
      have := hSinner g
      rw [hg, h1] at this
      rw [this]
      rfl
    have hle : ‖T g‖ ^ 2 ≤ ‖x‖ * ‖g‖ := by
      rw [hTg]
      exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
    have hgx : ‖g‖ ≤ B * ‖x‖ := by
      have h3 : ‖g‖ * ‖g‖ ≤ (B * ‖x‖) * ‖g‖ := by
        calc ‖g‖ * ‖g‖ = ‖g‖ ^ 2 := (sq _).symm
          _ ≤ B * ‖T g‖ ^ 2 := hlow g
          _ ≤ B * (‖x‖ * ‖g‖) := mul_le_mul_of_nonneg_left hle h.pos.le
          _ = _ := by ring
      rcases (norm_nonneg g).eq_or_lt with h0 | h0
      · rw [← h0]
        exact mul_nonneg h.pos.le (norm_nonneg _)
      · exact le_of_mul_le_mul_right h3 h0
    calc ∑' n, ‖⟪U n, g⟫_ℂ‖ ^ 2 = ‖T g‖ ^ 2 := (hT₀ g).symm
      _ ≤ ‖x‖ * ‖g‖ := hle
      _ ≤ ‖x‖ * (B * ‖x‖) := mul_le_mul_of_nonneg_left hgx (norm_nonneg _)
      _ = B * ‖x‖ ^ 2 := by ring
  · have hsum' : ∑ n ∈ s, b n • U n = A (∑ n ∈ s, lp.single 2 n (b n)) := by
      rw [map_sum]
      simp only [hAsingle]
    have hns : ‖∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (b n)‖ ^ 2 = ∑ n ∈ s, ‖b n‖ ^ 2 := by
      have := lp.norm_sum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) (by norm_num) b s
      simpa using this
    rw [hsum', ← hns]
    calc ‖A (∑ n ∈ s, lp.single 2 n (b n))‖ ^ 2
        ≤ (√B * ‖∑ n ∈ s, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (b n)‖) ^ 2 := by
          gcongr
          exact A.le_of_opNorm_le hAn _
      _ = _ := by rw [mul_pow, Real.sq_sqrt h.pos.le]

end Frame

end RandomZeros.FramesTools
