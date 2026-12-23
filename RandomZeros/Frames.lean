/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames.Basis

/-!
# Bases and frames of the Fock space

Proposition 2.13 of the paper and the existence of sampling sequences with uniform constants.

The auxiliary results are in `RandomZeros.Frames.Tools` and `RandomZeros.Frames.Basis`.

## Implementation notes

* SIMPLIFICATION: in the counting lemmas the discs `D^{1/2}(pₙ)` are used.  On them `ρ` is
  comparable to `ρ(pₙ)` because `ρ` is `1`-Lipschitz, so no comparison theorem for `ρ` is needed.
* SIMPLIFICATION: `exists_canonicalDual` does not use that `T S⁻¹ T*` is self-adjoint.  With
  `S = ∑ kₙ ⟨·, kₙ⟩` one has `K_w' = covKernel k (·, w) = S K_w`, hence
  `⟨K_w', S⁻¹ kₙ⟩ = ⟨K_w, kₙ⟩ = conj (kₙ w)`, and the last expansion is the third one at `w`.
  In the same way the bound `covKernel_self_bounds` for `(conj kₙ(w))ₙ ∈ ℓ²` is not needed.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian InnerProductSpace
open RandomZeros.FramesTools

public section

namespace RandomZeros

section Counting

/-- A family of points with at most `N` terms in each disc `D^1(ζ)`. -/
@[expose] noncomputable def HasBoundedCount {ι : Type} (μ : Measure ℂ) (p : ι → ℂ) (N : ℕ) : Prop :=
  ∀ ζ : ℂ, {n | p n ∈ rhoBall μ ζ 1}.encard ≤ N

/-- **Lemma 2.7 for sums**: the version of `WeightedFock.lemma2_7` for a sequence with bounded
count. -/
theorem tsum_exp_phiDist_le (Cd : ℝ≥0) {ε c k : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k)
    (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (ι : Type) (p : ι → ℂ), HasBoundedCount μ p N → ∀ ζ : ℂ,
        ∑' n, ENNReal.ofReal (dist (p n) ζ ^ k * Real.exp (-(c * phiDist μ (p n) ζ ^ ε))) ≤
          ENNReal.ofReal (C * massRadius μ ζ ^ k) := by
  obtain ⟨c', K, B, hc', hK, hB, H⟩ := sum_exp_phiDist_le Cd hε hc hk N
  obtain ⟨C₁, hC₁, H₁⟩ := lemma2_7 Cd hε hc' hk
  obtain ⟨C₀, hC₀, H₀⟩ := lemma2_7 Cd hε hc' (le_refl (0 : ℝ))
  refine ⟨K * (C₁ + B * C₀), by positivity, fun μ hμ ι p hp ζ ↦ ?_⟩
  have hρ := hμ.massRadius_pos ζ
  have hρk : 0 ≤ massRadius μ ζ ^ k := Real.rpow_nonneg hρ.le _
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ (H μ hμ ι p hp ζ univ MeasurableSet.univ s
    fun _ _ ↦ subset_univ _).trans ?_
  have h₀ := (H₀ μ hμ ζ).2
  rw [Real.rpow_zero, mul_one] at h₀
  rw [setLIntegral_univ, setLIntegral_univ]
  refine (mul_le_mul' le_rfl (add_le_add (H₁ μ hμ ζ).2 (mul_le_mul' le_rfl h₀))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hB.le hρk), ← ENNReal.ofReal_add (mul_nonneg hC₁.le hρk)
    (mul_nonneg (mul_nonneg hB.le hρk) hC₀.le), ← ENNReal.ofReal_mul hK.le]
  congr 1
  ring

/-- The part of the sum of Lemma 2.7 outside a large disc is small. -/
theorem tsum_exp_phiDist_tail_le (Cd : ℝ≥0) {ε c k η : ℝ} (hε : 0 < ε) (hc : 0 < c) (hk : 0 ≤ k)
    (hη : 0 < η) (N : ℕ) : ∃ R : ℝ, 1 ≤ R ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd →
      ∀ (ι : Type) (p : ι → ℂ), HasBoundedCount μ p N → ∀ ζ : ℂ,
        ∑' n, (rhoBall μ ζ R)ᶜ.indicator (fun w ↦ ENNReal.ofReal
            (dist w ζ ^ k * Real.exp (-(c * phiDist μ w ζ ^ ε)))) (p n) ≤
          ENNReal.ofReal (η * massRadius μ ζ ^ k) := by
  classical
  obtain ⟨c', K, B, hc', hK, hB, H⟩ := sum_exp_phiDist_le Cd hε hc hk N
  set η' : ℝ := η / (K * (1 + B)) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨R₁, hR₁, H₁⟩ := lemma2_7_tail Cd hε hc' hk hη'0
  obtain ⟨R₀, -, H₀⟩ := lemma2_7_tail Cd hε hc' (le_refl (0 : ℝ)) hη'0
  set R' := max R₁ R₀
  have hR'1 : 1 ≤ R' := hR₁.trans (le_max_left _ _)
  refine ⟨2 * R' + 1, by linarith, fun μ hμ ι p hp ζ ↦ ?_⟩
  have hρ := hμ.massRadius_pos ζ
  have hρk : 0 ≤ massRadius μ ζ ^ k := Real.rpow_nonneg hρ.le _
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  simp_rw [indicator_apply]
  rw [← Finset.sum_filter]
  set t := s.filter fun n ↦ p n ∈ (rhoBall μ ζ (2 * R' + 1))ᶜ
  have hsub : ∀ n ∈ t, rhoBall μ (p n) (1 / 2) ⊆ (rhoBall μ ζ R')ᶜ := by
    intro n hn w hw hw'
    have hfar := (Finset.mem_filter.1 hn).2
    rw [rhoBall, mem_compl_iff, mem_ball, not_lt] at hfar
    rw [rhoBall, mem_ball] at hw hw'
    have h1 := massRadius_le_add_dist μ (p n) ζ
    have h2 := dist_triangle (p n) w ζ
    rw [dist_comm (p n) w] at h2
    nlinarith
  refine (H μ hμ ι p hp ζ _ measurableSet_ball.compl t hsub).trans ?_
  have hmono : ∀ r ≤ R', (rhoBall μ ζ R')ᶜ ⊆ (rhoBall μ ζ r)ᶜ := fun r hr ↦
    compl_subset_compl.2 (ball_subset_ball (mul_le_mul_of_nonneg_right hr hρ.le))
  have h₁ := (lintegral_mono_set (hmono R₁ (le_max_left _ _))).trans (H₁ μ hμ ζ)
  have h₀ := (lintegral_mono_set (hmono R₀ (le_max_right _ _))).trans (H₀ μ hμ ζ)
  rw [Real.rpow_zero, mul_one] at h₀
  refine (mul_le_mul' le_rfl (add_le_add h₁ (mul_le_mul' le_rfl h₀))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (mul_nonneg hB.le hρk), ← ENNReal.ofReal_add
    (mul_nonneg hη'0.le hρk) (mul_nonneg (mul_nonneg hB.le hρk) hη'0.le),
    ← ENNReal.ofReal_mul hK.le]
  congr 1
  rw [hη']
  field_simp

/-- The number of terms in a disc `D(ζ, R)` with `R ≥ ρ(ζ)` is at most `C μ(D(ζ, R))`. -/
theorem encard_mem_ball_le (Cd : ℝ≥0) (N : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ,
    IsDoublingMeasure μ Cd → ∀ (ι : Type) (p : ι → ℂ), HasBoundedCount μ p N →
    ∀ (ζ : ℂ) (R : ℝ),
      massRadius μ ζ ≤ R → {n | p n ∈ ball ζ R}.Finite ∧
        ({n | p n ∈ ball ζ R}.ncard : ℝ) ≤ C * μ.real (ball ζ R) := by
  classical
  obtain ⟨γ, A, -, -, hA, hm⟩ := measure_rhoBall_bounds Cd
  set c : ℝ := A⁻¹ * min ((1 / 2 : ℝ) ^ γ) ((1 / 2 : ℝ) ^ (1 / γ))
  have hc0 : 0 < c :=
    mul_pos (inv_pos.2 hA) (lt_min (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by norm_num) _))
  refine ⟨N * Cd / c + 1, by positivity, fun μ hμ ι p hp ζ R hR ↦ ?_⟩
  have hR0 : 0 < R := (hμ.massRadius_pos ζ).trans_le hR
  set M : ℝ := N * Cd / c * μ.real (ball ζ R) with hM
  have hfin : ∀ t : Finset ι, (∀ n ∈ t, p n ∈ ball ζ R) → (t.card : ℝ) ≤ M := by
    intro t ht
    have hsub : ∀ n ∈ t, rhoBall μ (p n) (1 / 2) ⊆ ball ζ (2 * R) := by
      intro n hn w hw
      have h1 := massRadius_le_add_dist μ (p n) ζ
      have h2 := mem_ball.1 (ht n hn)
      have h3 := dist_triangle w (p n) ζ
      rw [rhoBall, mem_ball] at hw
      rw [mem_ball]
      linarith
    have h := sum_setLIntegral_le hp μ (H := fun _ ↦ 1) measurable_const
      measurableSet_ball t hsub
    simp only [setLIntegral_one] at h
    have hlow : (t.card : ℝ≥0∞) * ENNReal.ofReal c ≤
        ∑ n ∈ t, μ (rhoBall μ (p n) (1 / 2)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun n _ ↦ (hm μ hμ (p n) (1 / 2) (by norm_num)).1
    have htop := (hμ.measure_ball_lt_top ζ R).ne
    have h2 : (t.card : ℝ≥0∞) * ENNReal.ofReal c ≤ N * (Cd * μ (ball ζ R)) :=
      (hlow.trans h).trans (mul_le_mul' le_rfl (hμ.doublingWith ζ R hR0))
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.coe_ne_top htop)) h2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal hc0.le,
      ENNReal.coe_toReal] at h3
    rw [hM, div_mul_eq_mul_div, le_div_iff₀ hc0, measureReal_def]
    linarith
  have hF : {n | p n ∈ ball ζ R}.Finite := by
    by_contra h
    obtain ⟨t, ht, hcard⟩ := Set.Infinite.exists_subset_card_eq h (⌊M⌋₊ + 1)
    have := hfin t fun n hn ↦ ht hn
    rw [hcard, Nat.cast_add, Nat.cast_one] at this
    exact absurd this (not_le.2 (Nat.lt_floor_add_one M))
  refine ⟨hF, ?_⟩
  rw [ncard_eq_toFinset_card _ hF]
  refine (hfin _ fun n hn ↦ hF.mem_toFinset.1 hn).trans ?_
  rw [hM]
  exact mul_le_mul_of_nonneg_right (by linarith) measureReal_nonneg

/-- Maximal separated sequences: discs `D^{δ/4}(pₙ)` pairwise disjoint and discs `D^δ(pₙ)` covering
the plane. -/
theorem exists_separated_covering (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ N : ℕ, (N : ℝ) ≤ C / δ ^ 2 ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∃ p : ℕ → ℂ,
      Pairwise (fun m n ↦ Disjoint (rhoBall μ (p m) (δ / 4)) (rhoBall μ (p n) (δ / 4))) ∧
        (⋃ n, rhoBall μ (p n) δ) = univ ∧ HasBoundedCount μ p N := by
  obtain ⟨A, hA, hsig⟩ := sigma_rhoBall_bounds Cd (3 / 2)
  refine ⟨36 * A ^ 2, by positivity, fun δ hδ hδ1 ↦
    ⟨⌊36 * A ^ 2 / δ ^ 2⌋₊, Nat.floor_le (by positivity), fun μ hμ ↦ ?_⟩⟩
  have hρ := hμ.massRadius_pos
  set sep : ℂ → ℂ → Prop := fun a b ↦ δ / 4 * (massRadius μ a + massRadius μ b) ≤ dist a b
    with hsep
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, Maximal (fun S ↦ S.Pairwise sep) S := by
    refine zorn_subset {S : Set ℂ | S.Pairwise sep} fun c hc hchain ↦
      ⟨⋃₀ c, ?_, fun s hs ↦ subset_sUnion_of_mem hs⟩
    exact (pairwise_sUnion hchain.directedOn).2 hc
  have hdisj : S.PairwiseDisjoint fun a ↦ rhoBall μ a (δ / 4) := by
    intro a ha b hb hab
    refine ball_disjoint_ball ?_
    have := hS.prop ha hb hab
    simp only [hsep] at this
    linarith
  have hcov : ∀ z, ∃ a ∈ S, z ∈ rhoBall μ a δ := by
    intro z
    by_cases hz : z ∈ S
    · exact ⟨z, hz, mem_ball_self (mul_pos hδ (hρ z))⟩
    have : ∃ a ∈ S, dist z a < δ / 4 * (massRadius μ z + massRadius μ a) := by
      by_contra h
      push Not at h
      have hins : (insert z S).Pairwise sep := by
        refine pairwise_insert.2 ⟨hS.prop, fun b hb _ ↦ ⟨h b hb, ?_⟩⟩
        simp only [hsep]
        rw [add_comm, dist_comm]
        exact h b hb
      exact hz (hS.le_of_ge hins (subset_insert z S) (mem_insert z S))
    obtain ⟨a, ha, hza⟩ := this
    refine ⟨a, ha, ?_⟩
    rw [rhoBall, mem_ball]
    have h1 := massRadius_le_add_dist μ z a
    have h2 : δ / 4 * dist z a ≤ 1 / 4 * dist z a :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    have h3 : δ / 4 * massRadius μ z ≤ δ / 4 * (massRadius μ a + dist z a) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 := mul_pos hδ (hρ a)
    linarith
  have hcount : S.Countable :=
    hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_ball)
      fun a _ ↦ ⟨a, mem_ball_self (mul_pos (by positivity) (hρ a))⟩
  have hinf : S.Infinite := by
    intro hfin
    have hb : Bornology.IsBounded (⋃ a ∈ S, rhoBall μ a δ) :=
      (Bornology.isBounded_biUnion hfin).2 fun _ _ ↦ isBounded_ball
    have : (⋃ a ∈ S, rhoBall μ a δ) = univ :=
      eq_univ_of_forall fun z ↦ by
        obtain ⟨a, ha, h⟩ := hcov z
        exact mem_biUnion ha h
    rw [this] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ hb
  have := hcount.to_subtype
  have := hinf.to_subtype
  obtain ⟨_⟩ := nonempty_denumerable S
  set e : ℕ ≃ S := (Denumerable.eqv S).symm
  have hne : ∀ m n, m ≠ n → (e m : ℂ) ≠ e n := fun m n h h' ↦
    h (e.injective (Subtype.ext h'))
  have hD : Pairwise fun m n ↦
      Disjoint (rhoBall μ (e m) (δ / 4)) (rhoBall μ (e n) (δ / 4)) :=
    fun m n h ↦ hdisj (e m).property (e n).property (hne m n h)
  refine ⟨fun n ↦ e n, hD, eq_univ_of_forall fun z ↦ ?_,
    fun ζ ↦ encard_le_of_forall_finset fun t ht ↦ Nat.le_floor ?_⟩
  · obtain ⟨a, ha, h⟩ := hcov z
    refine mem_iUnion.2 ⟨e.symm ⟨a, ha⟩, ?_⟩
    change z ∈ rhoBall μ (e (e.symm ⟨a, ha⟩)) δ
    rwa [e.apply_symm_apply]
  have hsub : (⋃ n ∈ t, rhoBall μ (e n) (δ / 4)) ⊆ rhoBall μ ζ (3 / 2) := by
    refine iUnion₂_subset fun n hn w hw ↦ ?_
    have h1 : dist (e n : ℂ) ζ < 1 * massRadius μ ζ := mem_ball.1 (ht n hn)
    have h2 := massRadius_le_add_dist μ (e n) ζ
    have h3 := dist_triangle w (e n) ζ
    rw [rhoBall, mem_ball] at hw ⊢
    have h4 : δ / 4 * massRadius μ (e n) ≤ 1 / 4 * massRadius μ (e n) :=
      mul_le_mul_of_nonneg_right (by linarith) (hρ _).le
    linarith
  have hsum : (t.card : ℝ≥0∞) * ENNReal.ofReal (A⁻¹ * (δ / 4) ^ 2) ≤
      ENNReal.ofReal (A * (3 / 2) ^ 2) := by
    refine le_trans ?_ (hsig μ hμ ζ (3 / 2) (by norm_num) le_rfl).2
    refine le_trans ?_ (measure_mono hsub)
    rw [measure_biUnion_finset (fun m _ n _ h ↦ hD h)
      (fun n _ ↦ (measurableSet_ball : MeasurableSet (rhoBall μ (e n) (δ / 4)))),
      ← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun n _ ↦
      (hsig μ hμ (e n) (δ / 4) (by positivity) (by linarith)).1
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  rw [le_div_iff₀ (by positivity)]
  have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 16 * A by positivity)
  have e1 : 16 * A * (t.card * (A⁻¹ * (δ / 4) ^ 2)) = t.card * δ ^ 2 := by
    field_simp
    ring
  have e2 : 16 * A * (A * (3 / 2) ^ 2) = 36 * A ^ 2 := by ring
  rwa [e1, e2] at h'

end Counting

/-- An orthonormal basis of `F²_φ` expands it with constant `1`. -/
theorem IsFockBasis.isFockExpansion {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {e : ℕ → ℂ → ℂ} (he : IsFockBasis φ μ e) : IsFockExpansion φ μ e 1 := by
  exact isFockExpansion_of_basis hφ he

/-- The reproducing kernel is the covariance kernel of any orthonormal basis. -/
theorem IsFockBasis.covKernel_eq {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {e : ℕ → ℂ → ℂ} (he : IsFockBasis φ μ e) {K : ℂ → ℂ → ℂ} (hK : IsFockKernel φ μ K) :
    covKernel e = K := by
  exact covKernel_eq_of_basis hφ he hK

/-- A sampling sequence has a bounded number of points in each disc `D^1(ζ)`. -/
theorem IsSamplingWith.hasBoundedCount (Cd : ℝ≥0) (Cs : ℝ) : ∃ N : ℕ,
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ p : ℕ → ℂ, IsSamplingWith φ μ p Cs → HasBoundedCount μ p N := by
  classical
  obtain ⟨C, hC, hdiag⟩ := exists_diag_bounds Cd
  obtain ⟨C', r, hC', hr, hlow⟩ := le_norm_covKernel Cd 1
  set r' : ℝ := min r (1 / 2)
  have hr'0 : 0 < r' := lt_min hr (by norm_num)
  have hr'2 : r' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨Cc, -, hcover⟩ := exists_separated_covering Cd
  obtain ⟨Nc, -, hcov⟩ := hcover r' hr'0 (hr'2.trans (by norm_num))
  obtain ⟨Ce, hCe, henc⟩ := encard_mem_ball_le Cd Nc
  obtain ⟨γ, A, -, -, hA, hm⟩ := measure_rhoBall_bounds Cd
  have hC0 : 0 < C := one_pos.trans_le hC
  set a : ℝ := (C' ^ 2 * C)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set L : ℝ := Ce * (A * max ((3 : ℝ) ^ γ) ((3 : ℝ) ^ (1 / γ)))
  refine ⟨⌈L⌉₊ * ⌈Cs / a⌉₊, fun φ μ hφ hd p hp ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨K, hK, -⟩ := existsUnique_isFockKernel' hφ
  obtain ⟨e, he⟩ := exists_isFockBasis' hφ
  have hCs : 0 < Cs := hp.1
  -- few points in the small discs
  have hsmall : ∀ (ζ : ℂ) (t : Finset ℕ), (∀ n ∈ t, p n ∈ rhoBall μ ζ r') →
      t.card ≤ ⌈Cs / a⌉₊ := by
    intro ζ t ht
    obtain ⟨-, hζlow, hζup⟩ := hdiag φ μ hφ hd K hK ζ
    have hpos : 0 < ‖K ζ ζ‖ := (mul_pos (inv_pos.2 hC0) (Real.exp_pos _)).trans_le hζlow
    have hval : ∀ n ∈ t, a ≤ ‖normalizedKernel K ζ (p n)‖ ^ 2 * Real.exp (-2 * φ (p n)) := by
      intro n hn
      have hw : p n ∈ rhoBall μ ζ r :=
        ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (hμ.massRadius_pos ζ).le) (ht n hn)
      have h1 := hlow φ μ hφ hd e (IsFockBasis.isFockExpansion hφ he) ζ (p n) hw
      rw [IsFockBasis.covKernel_eq hφ he hK, ← hK.conj_symm (p n) ζ, RCLike.norm_conj] at h1
      rw [norm_normalizedKernel, div_pow, Real.sq_sqrt (norm_nonneg _),
        div_mul_eq_mul_div, le_div_iff₀ hpos]
      calc a * ‖K ζ ζ‖ ≤ a * (C * Real.exp (2 * φ ζ)) := mul_le_mul_of_nonneg_left hζup ha0.le
        _ = (C'⁻¹ * Real.exp (φ ζ + φ (p n))) ^ 2 * Real.exp (-2 * φ (p n)) := by
            have : Real.exp (φ ζ + φ (p n)) ^ 2 * Real.exp (-2 * φ (p n)) =
                Real.exp (2 * φ ζ) := by
              rw [← Real.exp_natCast_mul, ← Real.exp_add]
              push_cast
              ring_nf
            rw [mul_pow, mul_assoc, this, ha]
            field_simp
        _ ≤ ‖K (p n) ζ‖ ^ 2 * Real.exp (-2 * φ (p n)) := by
            gcongr
    have h2 := (hp.2 _ (memFockSpace_normalizedKernel hK ζ)).1
    rw [fockNormSq_normalizedKernel hK (hdiag φ μ hφ hd K hK ζ).1 hpos, mul_one] at h2
    have h3 : (t.card : ℝ) * a ≤ Cs := by
      rw [← ENNReal.ofReal_le_ofReal_iff hCs.le, ← nsmul_eq_mul, ← Finset.sum_const,
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ha0.le]
      exact ((Finset.sum_le_sum fun n hn ↦ ENNReal.ofReal_le_ofReal (hval n hn)).trans
        (sum_le_tsum t)).trans h2
    rw [← le_div_iff₀ ha0] at h3
    exact_mod_cast h3.trans (Nat.le_ceil _)
  obtain ⟨q, -, hq, hqc⟩ := hcov μ hμ
  intro ζ
  refine encard_le_of_forall_finset fun t ht ↦ ?_
  have hρ := hμ.massRadius_pos ζ
  obtain ⟨hfin, hcard⟩ := henc μ hμ ℕ q hqc ζ (3 * massRadius μ ζ) (by linarith)
  have hI : hfin.toFinset.card ≤ ⌈L⌉₊ := by
    have h1 : (μ (ball ζ (3 * massRadius μ ζ))).toReal ≤
        A * max ((3 : ℝ) ^ γ) ((3 : ℝ) ^ (1 / γ)) := by
      refine ENNReal.toReal_le_of_le_ofReal ?_ (hm μ hμ ζ 3 (by norm_num)).2
      exact mul_nonneg hA.le (le_max_of_le_left (Real.rpow_nonneg (by norm_num) _))
    have h2 : (hfin.toFinset.card : ℝ) ≤ L := by
      rw [← ncard_eq_toFinset_card _ hfin]
      exact hcard.trans (mul_le_mul_of_nonneg_left h1 hCe.le)
    exact_mod_cast h2.trans (Nat.le_ceil _)
  have hsub : t ⊆ hfin.toFinset.biUnion fun i ↦ t.filter fun n ↦ p n ∈ rhoBall μ (q i) r' := by
    intro n hn
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hq.symm ▸ mem_univ (p n) : p n ∈ ⋃ i, rhoBall μ (q i) r')
    refine Finset.mem_biUnion.2 ⟨i, hfin.mem_toFinset.2 ?_, Finset.mem_filter.2 ⟨hn, hi⟩⟩
    have h1 : dist (p n) ζ < 1 * massRadius μ ζ := mem_ball.1 (ht n hn)
    have h2 : dist (p n) (q i) < r' * massRadius μ (q i) := mem_ball.1 hi
    have h3 := massRadius_le_add_dist μ (q i) ζ
    have h4 := dist_triangle (q i) (p n) ζ
    rw [dist_comm (q i) (p n)] at h4
    have h5 : r' * massRadius μ (q i) ≤ 1 / 2 * massRadius μ (q i) :=
      mul_le_mul_of_nonneg_right hr'2 (massRadius_nonneg _ _)
    change dist (q i) ζ < 3 * massRadius μ ζ
    linarith
  calc t.card ≤ _ := Finset.card_le_card hsub
    _ ≤ hfin.toFinset.card * ⌈Cs / a⌉₊ :=
        Finset.card_biUnion_le_card_mul _ _ _ fun i _ ↦
          hsmall (q i) _ fun n hn ↦ (Finset.mem_filter.1 hn).2
    _ ≤ ⌈L⌉₊ * ⌈Cs / a⌉₊ := Nat.mul_le_mul_right _ hI

/-- A frame of `F²_φ` expands it, with a constant that depends only on the doubling and sampling
constants. -/
theorem IsFockFrame.isFockExpansion (Cd : ℝ≥0) (Cs : ℝ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockFrame φ μ u Cs → IsFockExpansion φ μ u B := by
  obtain ⟨B, hB, H⟩ := exists_isFrame Cd Cs
  refine ⟨B, hB, fun φ μ hφ hd u ⟨K, p, hK, hp, hu⟩ ↦ ?_⟩
  have := isBergman hφ
  have hum : ∀ n, MemFockSpace φ μ (u n) := fun n ↦
    hu n ▸ memFockSpace_normalizedKernel hK (p n)
  choose U hU using fun n ↦ exists_ev_eq hφ (hum n)
  have hfr := H φ μ hφ hd K hK p hp U fun n ↦ (hU n).trans (hu n)
  obtain ⟨Si, -, hsum, -, -, -, hbound, hfin⟩ := hfr.exists_operators
  have hev : ∀ n z, ev z (U n) = u n z := fun n z ↦ congrFun (hU n) z
  refine ⟨hB, hum, fun s b ↦ ?_, fun f hf ↦ ?_⟩
  · have h1 : (fun z ↦ ∑ n ∈ s, b n * u n z) = fun z ↦ ev z (∑ n ∈ s, b n • U n) := by
      ext z
      simp only [map_sum, map_smul, smul_eq_mul, hev]
    rw [h1, ← norm_sq_eq_fockNormSq hφ]
    exact hfin s b
  · obtain ⟨x, hx⟩ := exists_ev_eq hφ hf
    refine ⟨fun n ↦ ⟪U n, Si x⟫_ℂ, hfr.summable _, ?_, fun z ↦ ?_⟩
    · rw [← hx, ← norm_sq_eq_fockNormSq hφ]
      exact hbound x
    · have := (hsum x).mapL (ev z)
      simpa only [map_smul, smul_eq_mul, hev, congrFun hx z] using this

/-- Proposition 2.12: the canonical dual frame `kt n = S⁻¹ (k n)`, with `S f = ∑ₙ ⟨f, k n⟩ k n`. -/
theorem exists_canonicalDual {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    {K : ℂ → ℂ → ℂ} (hK : IsFockKernel φ μ K) {p : ℕ → ℂ} {Cs : ℝ} (hp : IsSamplingWith φ μ p Cs) :
    ∃ kt : ℕ → ℂ → ℂ, (∀ n, MemFockSpace φ μ (kt n)) ∧
      (∀ m z, HasSum (fun n ↦ fockInner φ μ (kt m) (normalizedKernel K (p n)) *
        normalizedKernel K (p n) z) (normalizedKernel K (p m) z)) ∧
      (∀ f, MemFockSpace φ μ f → ∀ z,
        HasSum (fun n ↦ fockInner φ μ f (kt n) * normalizedKernel K (p n) z) (f z)) ∧
      ∀ w, MemFockSpace φ μ (fun z ↦ covKernel (fun n ↦ normalizedKernel K (p n)) z w) ∧
        ∀ f, MemFockSpace φ μ f →
          HasSum (fun n ↦ fockInner φ μ f (kt n) * conj (fockInner φ μ
            (fun z ↦ covKernel (fun n ↦ normalizedKernel K (p n)) z w) (kt n))) (f w) := by
  have := isBergman hφ
  obtain ⟨Cd, hd⟩ := hφ.doubling
  obtain ⟨B, -, H⟩ := exists_isFrame Cd Cs
  choose U hU using fun n ↦ exists_ev_eq hφ (memFockSpace_normalizedKernel hK (p n))
  have hfr := H φ μ hφ hd K hK p hp U hU
  obtain ⟨Si, hsym, hsum, hsumS, hSiS, -, -, -⟩ := hfr.exists_operators
  have hev : ∀ n z, ev z (U n) = normalizedKernel K (p n) z := fun n z ↦ congrFun (hU n) z
  have hcoef : ∀ (x : FockH φ μ) n, fockInner φ μ (fun z ↦ ev z x) (fun z ↦ ev z (Si (U n))) =
      ⟪U n, Si x⟫_ℂ := by
    intro x n
    rw [← inner_eq_fockInner hφ, hsym]
  have hexp : ∀ f, MemFockSpace φ μ f → ∀ z,
      HasSum (fun n ↦ fockInner φ μ f (fun z ↦ ev z (Si (U n))) *
        normalizedKernel K (p n) z) (f z) := by
    intro f hf z
    obtain ⟨x, rfl⟩ := exists_ev_eq hφ hf
    have := (hsum x).mapL (ev z)
    simpa only [map_smul, smul_eq_mul, hev, ← hcoef] using this
  refine ⟨fun n z ↦ ev z (Si (U n)), fun n ↦ memFockSpace_ev hφ _, fun m z ↦ ?_, hexp,
    fun w ↦ ?_⟩
  · have := (hsum (U m)).mapL (ev z)
    simpa only [map_smul, smul_eq_mul, hev, inner_eq_fockInner hφ, hU] using this
  obtain ⟨y, hy⟩ := exists_ev_eq hφ (hK.memFockSpace w)
  have hc : ∀ n, ⟪U n, y⟫_ℂ = conj (normalizedKernel K (p n) w) := by
    intro n
    rw [inner_eq_fockInner hφ, hy, hU, ← conj_fockInner,
      ← hK.reproducing _ (memFockSpace_normalizedKernel hK (p n))]
  have hker : (fun z ↦ covKernel (fun n ↦ normalizedKernel K (p n)) z w) =
      fun z ↦ ev z (Si.inverse y) := by
    ext z
    have h := (hsumS y).mapL (ev z)
    simp only [map_smul, smul_eq_mul, hev, hc] at h
    rw [covKernel, ← h.tsum_eq]
    exact tsum_congr fun n ↦ mul_comm _ _
  rw [hker]
  refine ⟨memFockSpace_ev hφ _, fun f hf ↦ ?_⟩
  have h : ∀ n, conj (fockInner φ μ (fun z ↦ ev z (Si.inverse y)) (fun z ↦ ev z (Si (U n)))) =
      normalizedKernel K (p n) w := by
    intro n
    rw [hcoef, hSiS, hc, Complex.conj_conj]
  simpa only [h] using hexp f hf w

/-- The size of the elements of a frame: `|k_{pₙ}(z)| ≤ C e^{φ(z)} e^{-d(z, pₙ)^ε}`. -/
theorem norm_normalizedKernel_le (Cd : ℝ≥0) : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ε < 1 ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ K : ℂ → ℂ → ℂ, IsFockKernel φ μ K → ∀ ζ z,
      ‖normalizedKernel K ζ z‖ ≤ C * Real.exp (φ z) * Real.exp (-phiDist μ z ζ ^ ε) := by
  obtain ⟨C, hC, hdiag⟩ := exists_diag_bounds Cd
  obtain ⟨C₁, ε, hC₁, hε, hε1, H⟩ := norm_fockKernel_le Cd
  have hC0 : 0 < C := one_pos.trans_le hC
  refine ⟨C₁ * √C, ε, by positivity, hε, hε1, fun φ μ hφ hd K hK ζ z ↦ ?_⟩
  exact norm_normalizedKernel_le_of hC0 hC₁.le (Real.exp_nonneg _)
    (hdiag φ μ hφ hd K hK ζ).2.1 (H φ μ hφ hd K hK z ζ)

/-- A basis or a frame of `F²_φ` expands it, with a constant that depends only on the doubling and
sampling constants. -/
theorem IsFockSystem.isFockExpansion (Cd : ℝ≥0) (Cs : ℝ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem φ μ u Cs → IsFockExpansion φ μ u B := by
  obtain ⟨B, hB, H⟩ := IsFockFrame.isFockExpansion Cd Cs
  refine ⟨B, hB, fun φ μ hφ hd u hu ↦ ?_⟩
  rcases hu with hu | hu
  · have h := IsFockBasis.isFockExpansion hφ hu
    refine ⟨hB, h.memFockSpace, fun s b ↦ ?_, fun f hf ↦ ?_⟩
    · exact (h.fockNormSq_sum_le s b).trans (mul_le_mul_of_nonneg_right hB (by positivity))
    · obtain ⟨b, hs, hle, hsum⟩ := h.exists_expansion f hf
      exact ⟨b, hs, hle.trans (mul_le_mul_of_nonneg_right hB (fockNormSq_nonneg _ _ _)), hsum⟩
  · exact H φ μ hφ hd u hu

/-- **Proposition 2.13 (a).** -/
theorem norm_covKernel_le (Cd : ℝ≥0) (Cs : ℝ) : ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem φ μ u Cs → ∀ z w,
      ‖covKernel u z w‖ ≤ C * Real.exp (φ z + φ w) * Real.exp (-(c * phiDist μ z w ^ ε)) := by
  obtain ⟨C, hC, hdiag⟩ := exists_diag_bounds Cd
  obtain ⟨C₁, ε, hC₁, hε, -, H⟩ := norm_fockKernel_le Cd
  obtain ⟨N, hN⟩ := IsSamplingWith.hasBoundedCount Cd Cs
  obtain ⟨T, hT, htsum⟩ := tsum_exp_phiDist_le Cd hε one_pos (le_refl (0 : ℝ)) N
  have hC0 : 0 < C := one_pos.trans_le hC
  set M : ℝ := C₁ * √C
  set c : ℝ := (2 ^ ε)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_rpow one_le_two hε.le)
  refine ⟨max C₁ (M ^ 2 * (2 * T)), c, ε, lt_max_of_lt_left hC₁, hc0, hε,
    fun φ μ hφ hd u hu z w ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hd0 : 0 ≤ phiDist μ z w := phiDist_nonneg _ _ _
  rcases hu with hu | ⟨K, p, hK, hp, hu⟩
  · obtain ⟨K, hK, -⟩ := existsUnique_isFockKernel' hφ
    rw [IsFockBasis.covKernel_eq hφ hu hK]
    refine (H φ μ hφ hd K hK z w).trans ?_
    have hle : -phiDist μ z w ^ ε ≤ -(c * phiDist μ z w ^ ε) :=
      neg_le_neg (mul_le_of_le_one_left (Real.rpow_nonneg hd0 _) hc1)
    gcongr
    exact le_max_left _ _
  · have hk : ∀ n x, ‖u n x‖ ≤ M * Real.exp (φ x) * Real.exp (-phiDist μ (p n) x ^ ε) := by
      intro n x
      rw [hu n, phiDist_comm]
      exact norm_normalizedKernel_le_of hC0 hC₁.le (Real.exp_nonneg _)
        (hdiag φ μ hφ hd K hK (p n)).2.1 (H φ μ hφ hd K hK x (p n))
    set D := phiDist μ z w
    set P : ℝ := M ^ 2 * Real.exp (φ z + φ w) * Real.exp (-(c * D ^ ε)) with hP
    have hP0 : 0 ≤ P := by positivity
    set E : ℂ → ℕ → ℝ := fun x n ↦ Real.exp (-phiDist μ (p n) x ^ ε)
    have hterm : ∀ n, ‖u n z * conj (u n w)‖ ≤ P * (E z n + E w n) := by
      intro n
      set a := phiDist μ (p n) z with ha
      set b := phiDist μ (p n) w
      have ha0 : 0 ≤ a := phiDist_nonneg _ _ _
      have hb0 : 0 ≤ b := phiDist_nonneg _ _ _
      have htri : D ≤ a + b := by
        rw [ha, phiDist_comm μ (p n)]
        exact phiDist_triangle μ z (p n) w
      have hmax : ∀ x y : ℝ, 0 ≤ x → D ≤ x + y → y ≤ x → c * D ^ ε ≤ x ^ ε := by
        intro x y hx h1 h2
        rw [hc, inv_mul_le_iff₀ (by positivity), ← Real.mul_rpow zero_le_two hx]
        exact Real.rpow_le_rpow hd0 (by linarith) hε.le
      have hexp : Real.exp (-a ^ ε) * Real.exp (-b ^ ε) ≤
          Real.exp (-(c * D ^ ε)) * (E z n + E w n) := by
        have hEz : E z n = Real.exp (-a ^ ε) := rfl
        have hEw : E w n = Real.exp (-b ^ ε) := rfl
        rw [hEz, hEw, mul_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        rcases le_total b a with h | h
        · refine le_add_of_nonneg_of_le (Real.exp_nonneg _) (Real.exp_le_exp.2 ?_)
          linarith [hmax a b ha0 htri h]
        · refine le_add_of_le_of_nonneg (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _)
          linarith [hmax b a hb0 (by linarith) h]
      rw [norm_mul, RCLike.norm_conj]
      calc ‖u n z‖ * ‖u n w‖
          ≤ (M * Real.exp (φ z) * Real.exp (-a ^ ε)) *
              (M * Real.exp (φ w) * Real.exp (-b ^ ε)) :=
            mul_le_mul (hk n z) (hk n w) (norm_nonneg _) (by positivity)
        _ = M ^ 2 * Real.exp (φ z + φ w) * (Real.exp (-a ^ ε) * Real.exp (-b ^ ε)) := by
            rw [Real.exp_add]
            ring
        _ ≤ M ^ 2 * Real.exp (φ z + φ w) *
              (Real.exp (-(c * D ^ ε)) * (E z n + E w n)) := by gcongr
        _ = _ := by rw [hP]; ring
    have hsumE : ∀ x, ∑' n, ENNReal.ofReal (E x n) ≤ ENNReal.ofReal T := by
      intro x
      have := htsum μ hμ ℕ p (hN φ μ hφ hd p hp) x
      simpa only [Real.rpow_zero, one_mul, mul_one] using this
    have htot : ∑' n, ENNReal.ofReal ‖u n z * conj (u n w)‖ ≤ ENNReal.ofReal (P * (2 * T)) := by
      calc ∑' n, ENNReal.ofReal ‖u n z * conj (u n w)‖
          ≤ ∑' n, ENNReal.ofReal P * (ENNReal.ofReal (E z n) + ENNReal.ofReal (E w n)) := by
            refine _root_.tsum_le_tsum fun n ↦ ?_
            rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _),
              ← ENNReal.ofReal_mul hP0]
            exact ENNReal.ofReal_le_ofReal (hterm n)
        _ = ENNReal.ofReal P * (∑' n, ENNReal.ofReal (E z n) + ∑' n, ENNReal.ofReal (E w n)) := by
            rw [ENNReal.tsum_mul_left, _root_.tsum_add]
        _ ≤ ENNReal.ofReal P * (ENNReal.ofReal T + ENNReal.ofReal T) :=
            mul_le_mul' le_rfl (add_le_add (hsumE z) (hsumE w))
        _ = _ := by
            rw [← ENNReal.ofReal_add hT.le hT.le, ← ENNReal.ofReal_mul hP0, two_mul]
    obtain ⟨hs, hle⟩ := summable_of_tsum_ofReal_le (fun _ ↦ norm_nonneg _)
      (mul_nonneg hP0 (by positivity)) htot
    refine ((norm_tsum_le_tsum_norm hs).trans hle).trans ?_
    calc P * (2 * T)
        = (M ^ 2 * (2 * T)) * Real.exp (φ z + φ w) * Real.exp (-(c * D ^ ε)) := by
          rw [hP]
          ring
      _ ≤ _ := by
          gcongr
          exact le_max_right _ _

/-- The covariance kernel of a basis or a frame satisfies all the estimates, with constants that
depend only on the doubling and sampling constants. -/
theorem IsFockSystem.hasKernelEstimates (Cd : ℝ≥0) (Cs : ℝ) : ∃ C c ε : ℝ,
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ u : ℕ → ℂ → ℂ, IsFockSystem φ μ u Cs → HasKernelEstimates φ μ u C c ε := by
  obtain ⟨B, -, hexp⟩ := IsFockSystem.isFockExpansion Cd Cs
  obtain ⟨C₁, hC₁, hdiag⟩ := covKernel_self_bounds Cd B
  obtain ⟨C₂, c, ε, hC₂, hc, hε, hoff⟩ := norm_covKernel_le Cd Cs
  obtain ⟨C₃, hC₃, hsub⟩ := one_sub_corr_bounds Cd B
  set C : ℝ := max (max C₁ (C₁ * C₂)) C₃
  have hC₁C : C₁ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂C : C₁ * C₂ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC₃C : C₃ ≤ C := le_max_right _ _
  have hC₁0 : 0 < C₁ := one_pos.trans_le hC₁
  refine ⟨C, c, ε, fun φ μ hφ hd u hu ↦ ?_⟩
  have hu' := hexp φ μ hφ hd u hu
  have hD := hdiag φ μ hφ hd u hu'
  have hinv : C⁻¹ ≤ C₁⁻¹ := inv_anti₀ hC₁0 hC₁C
  refine ⟨hC₁.trans hC₁C, hc, hε, fun n ↦ (hu'.memFockSpace n).1, fun z ↦ (hD z).1,
    fun z ↦ ?_, fun z ↦ ?_, fun z w ↦ ?_, fun z w ↦ ?_, fun z w ↦ ?_⟩
  · exact (mul_le_mul_of_nonneg_right hinv (Real.exp_nonneg _)).trans (hD z).2.1
  · exact (hD z).2.2.trans (mul_le_mul_of_nonneg_right hC₁C (Real.exp_nonneg _))
  · have hlow : C₁⁻¹ * Real.exp (φ z + φ w) ≤
        √((covKernel u z z).re * (covKernel u w w).re) := by
      refine Real.le_sqrt_of_sq_le ?_
      have h := mul_le_mul (hD z).2.1 (hD w).2.1 (by positivity)
        ((by positivity : (0 : ℝ) ≤ C₁⁻¹ * Real.exp (2 * φ z)).trans (hD z).2.1)
      refine le_of_eq_of_le ?_ h
      rw [mul_pow, ← Real.exp_natCast_mul, Nat.cast_ofNat, mul_add, Real.exp_add]
      ring
    have hpos : 0 < √((covKernel u z z).re * (covKernel u w w).re) :=
      lt_of_lt_of_le (by positivity) hlow
    rw [corr, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_le_iff₀ hpos]
    refine (hoff φ μ hφ hd u hu z w).trans ?_
    calc C₂ * Real.exp (φ z + φ w) * Real.exp (-(c * phiDist μ z w ^ ε))
        = (C₁ * C₂) * Real.exp (-(c * phiDist μ z w ^ ε)) *
            (C₁⁻¹ * Real.exp (φ z + φ w)) := by
          field_simp
      _ ≤ _ := by gcongr
  · refine le_trans ?_ (hsub φ μ hφ hd u hu' z w).1
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact inv_anti₀ (one_pos.trans_le hC₃) hC₃C
  · exact (hsub φ μ hφ hd u hu' z w).2.trans (mul_le_mul_of_nonneg_right hC₃C (sq_nonneg _))

/-- The integral of `|f|² e^{-2φ}` over a small disc `D^δ(p)` is controlled by the value at `p`,
up to a small multiple of the integral over `D^{1/2}(p)`. -/
private theorem exists_setLIntegral_rhoBall_le (Cd : ℝ≥0) : ∃ A : ℝ, 0 < A ∧ ∀ η : ℝ, 0 < η →
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → δ ≤ 1 → ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
      IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∀ f, MemFockSpace φ μ f → ∀ p : ℂ,
        ∫⁻ w in rhoBall μ p δ, ENNReal.ofReal ((‖f w‖ * Real.exp (-φ w)) ^ 2) ∂sigmaMeasure μ ≤
          ENNReal.ofReal (2 * A * δ ^ 2) * ENNReal.ofReal ((‖f p‖ * Real.exp (-φ p)) ^ 2) +
            ENNReal.ofReal (2 * A * δ ^ 2 * η ^ 2) * ∫⁻ w in rhoBall μ p (1 / 2),
              ENNReal.ofReal ((‖f w‖ * Real.exp (-φ w)) ^ 2) ∂sigmaMeasure μ := by
  obtain ⟨A, hA, hsig⟩ := sigma_rhoBall_bounds Cd 1
  refine ⟨A, by positivity, fun η hη0 ↦ ?_⟩
  obtain ⟨δ₀, hδ₀, hosc⟩ := oscillation_small Cd (1 / 2) (by norm_num) η hη0
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδle hδ1 φ μ hφ hd f hf p ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  set σ := sigmaMeasure μ with hσ
  set h : ℂ → ℝ := fun w ↦ ‖f w‖ * Real.exp (-φ w)
  change ∫⁻ w in rhoBall μ p δ, ENNReal.ofReal (h w ^ 2) ∂σ ≤
    ENNReal.ofReal (2 * A * δ ^ 2) * ENNReal.ofReal (h p ^ 2) +
      ENNReal.ofReal (2 * A * δ ^ 2 * η ^ 2) *
        ∫⁻ w in rhoBall μ p (1 / 2), ENNReal.ofReal (h w ^ 2) ∂σ
  have hh0 : ∀ w, 0 ≤ h w := fun w ↦ by positivity
  have hnorm : ∀ w, ‖f w * (Real.exp (-φ w) : ℂ)‖ = h w := fun w ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hpow : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
    intro x hx
    rw [ENNReal.ofReal_rpow_of_nonneg hx zero_le_two, Real.rpow_two]
  set J := ∫⁻ w in rhoBall μ p (1 / 2), ENNReal.ofReal (h w ^ 2) ∂σ
  have hJtop : J ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
    have e : ∀ w, h w ^ 2 = ‖f w‖ ^ 2 * Real.exp (-2 * φ w) := fun w ↦ by
      simp only [h]
      rw [mul_pow, ← Real.exp_natCast_mul]
      ring_nf
    simp only [e]
    rw [hf.lintegral_eq (continuousOn_univ.1 hφ.weight.continuousOn)]
    exact ENNReal.ofReal_ne_top
  set j := J.toReal
  have hj0 : 0 ≤ j := ENNReal.toReal_nonneg
  have hJj : J = ENNReal.ofReal j := (ENNReal.ofReal_toReal hJtop).symm
  have hLp : eLpNorm (fun w ↦ f w * (Real.exp (-φ w) : ℂ)) 2
      (σ.restrict (rhoBall μ p (1 / 2))) = ENNReal.ofReal (√j) := by
    have hm : AEStronglyMeasurable (fun w ↦ f w * (Real.exp (-φ w) : ℂ))
        (σ.restrict (rhoBall μ p (1 / 2))) := hf.2.aestronglyMeasurable.restrict
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hm]
    have : ∫⁻ w in rhoBall μ p (1 / 2),
        ‖f w * (Real.exp (-φ w) : ℂ)‖ₑ ^ (2 : ℝ≥0∞).toReal ∂σ = J := by
      refine lintegral_congr fun w ↦ ?_
      rw [← ofReal_norm, hnorm, ENNReal.toReal_ofNat, hpow _ (hh0 w)]
    rw [this, hJj, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hj0 (by norm_num),
      Real.sqrt_eq_rpow]
  have hpt : ∀ w ∈ rhoBall μ p δ,
      ENNReal.ofReal (h w ^ 2) ≤ ENNReal.ofReal (2 * h p ^ 2 + 2 * η ^ 2 * j) := by
    intro w hw
    have hw' : dist w p ≤ δ₀ * massRadius μ p :=
      (mem_ball.1 hw).le.trans (mul_le_mul_of_nonneg_right hδle (massRadius_nonneg _ _))
    have h1 := hosc φ μ hφ hd 2 one_le_two f p hf.1.differentiableOn w hw'
    rw [← hσ, hLp, ← ENNReal.ofReal_mul hη0.le,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    have h2 : h w ≤ h p + η * √j := by
      have h3 := (le_abs_self _).trans h1
      change h w - h p ≤ η * √j at h3
      linarith
    refine ENNReal.ofReal_le_ofReal ?_
    calc h w ^ 2 ≤ (h p + η * √j) ^ 2 := pow_le_pow_left₀ (hh0 w) h2 2
      _ ≤ 2 * (h p ^ 2 + (η * √j) ^ 2) := add_sq_le
      _ = _ := by
          rw [mul_pow η, Real.sq_sqrt hj0]
          ring
  calc ∫⁻ w in rhoBall μ p δ, ENNReal.ofReal (h w ^ 2) ∂σ
      ≤ ∫⁻ _ in rhoBall μ p δ, ENNReal.ofReal (2 * h p ^ 2 + 2 * η ^ 2 * j) ∂σ :=
        setLIntegral_mono' measurableSet_ball hpt
    _ ≤ ENNReal.ofReal (2 * h p ^ 2 + 2 * η ^ 2 * j) * ENNReal.ofReal (A * δ ^ 2) := by
        rw [setLIntegral_const]
        exact mul_le_mul' le_rfl (hsig μ hμ p δ hδ0 hδ1).2
    _ = _ := by
        rw [hJj, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1
        ring

/-- If `I ≤ a S + I / 2` with `I`, `S` finite and `2 a ≤ C`, then `I ≤ C S`. -/
private theorem le_mul_of_le_mul_add_half {I S : ℝ≥0∞} {a C : ℝ} (hI : I ≠ ∞) (hS : S ≠ ∞)
    (ha : 0 ≤ a) (hC : 2 * a ≤ C) (h : I ≤ ENNReal.ofReal a * S + ENNReal.ofReal (1 / 2) * I) :
    I ≤ ENNReal.ofReal C * S := by
  have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI⟩) h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (by norm_num)] at h1
  have h2 : I.toReal ≤ C * S.toReal := by
    have := mul_le_mul_of_nonneg_right hC (ENNReal.toReal_nonneg (a := S))
    linarith
  have := ENNReal.ofReal_le_ofReal h2
  rwa [ENNReal.ofReal_toReal hI, ENNReal.ofReal_mul (le_trans (by positivity) hC),
    ENNReal.ofReal_toReal hS] at this

/-- **Remark 1 after Proposition 2.13.** -/
theorem exists_isSamplingWith' (Cd : ℝ≥0) : ∃ Cs : ℝ, ∀ (φ : ℂ → ℝ) (μ : Measure ℂ),
    IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∃ p : ℕ → ℂ, IsSamplingWith φ μ p Cs := by
  obtain ⟨C₁₉, hC₁₉, h19⟩ := lemma19a_pow Cd (1 / 2) (by norm_num) 2 one_le_two
  obtain ⟨A, hA, hlocal'⟩ := exists_setLIntegral_rhoBall_le Cd
  obtain ⟨C₀, hC₀, hcover⟩ := exists_separated_covering Cd
  set η : ℝ := √(4 * A * C₀)⁻¹
  have hη0 : 0 < η := by positivity
  have hη2 : η ^ 2 = (4 * A * C₀)⁻¹ := Real.sq_sqrt (by positivity)
  obtain ⟨δ₀, hδ₀, hlocal''⟩ := hlocal' η hη0
  set δ : ℝ := min δ₀ 1
  have hδ0 : 0 < δ := lt_min hδ₀ one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  obtain ⟨N, hN, hcov⟩ := hcover δ hδ0 hδ1
  set Cs : ℝ := max (C₁₉ * N) (4 * A) with hCs
  have hCs0 : 0 < Cs := lt_max_of_lt_right (by positivity)
  refine ⟨Cs, fun φ μ hφ hd ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  obtain ⟨p, -, hp, hpc⟩ := hcov μ hμ
  refine ⟨p, hCs0, fun f hf ↦ ?_⟩
  set σ := sigmaMeasure μ with hσ
  set h : ℂ → ℝ := fun w ↦ ‖f w‖ * Real.exp (-φ w) with hh
  have hh0 : ∀ w, 0 ≤ h w := fun w ↦ by positivity
  have hφc : Continuous φ := continuousOn_univ.1 hφ.weight.continuousOn
  have hsq : ∀ w, ‖f w‖ ^ 2 * Real.exp (-2 * φ w) = h w ^ 2 := fun w ↦ by
    rw [hh, mul_pow, ← Real.exp_natCast_mul]
    ring_nf
  set I := ∫⁻ w, ENNReal.ofReal (h w ^ 2) ∂σ with hI
  have hIeq : I = ENNReal.ofReal (fockNormSq φ μ f) := by
    rw [← hf.lintegral_eq hφc]
    simp only [hsq, I, σ]
  set J : ℕ → ℝ≥0∞ := fun n ↦ ∫⁻ w in rhoBall μ (p n) (1 / 2), ENNReal.ofReal (h w ^ 2) ∂σ
    with hJ
  have hJsum : ∑' n, J n ≤ N * I := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    have := sum_setLIntegral_le hpc σ (H := fun w ↦ ENNReal.ofReal (h w ^ 2))
      (by have := hf.1.continuous; fun_prop) MeasurableSet.univ s fun _ _ ↦ subset_univ _
    rwa [setLIntegral_univ] at this
  have hpow : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x ^ (2 : ℝ) = ENNReal.ofReal (x ^ 2) := by
    intro x hx
    rw [ENNReal.ofReal_rpow_of_nonneg hx zero_le_two, Real.rpow_two]
  set S := ∑' n, ENNReal.ofReal (h (p n) ^ 2) with hS
  have hS' : ∑' n, ENNReal.ofReal (‖f (p n)‖ ^ 2 * Real.exp (-2 * φ (p n))) = S :=
    tsum_congr fun n ↦ by rw [hsq]
  have hupper : S ≤ ENNReal.ofReal (C₁₉ * N) * I := by
    have h1 : ∀ n, ENNReal.ofReal (h (p n) ^ 2) ≤ ENNReal.ofReal C₁₉ * J n := by
      intro n
      have := h19 φ μ hφ hd f (p n) hf.1.differentiableOn
      rw [hpow _ (hh0 _)] at this
      refine this.trans_eq ?_
      congr 1
      exact lintegral_congr fun w ↦ hpow _ (hh0 w)
    calc S ≤ ∑' n, ENNReal.ofReal C₁₉ * J n := _root_.tsum_le_tsum h1
      _ = ENNReal.ofReal C₁₉ * ∑' n, J n := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal C₁₉ * (N * I) := mul_le_mul' le_rfl hJsum
      _ = _ := by rw [ENNReal.ofReal_mul hC₁₉.le, ENNReal.ofReal_natCast, mul_assoc]
  have hItop : I ≠ ∞ := hIeq ▸ ENNReal.ofReal_ne_top
  have hStop : S ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hItop) hupper
  have hlocal : ∀ n, ∫⁻ w in rhoBall μ (p n) δ, ENNReal.ofReal (h w ^ 2) ∂σ ≤
      ENNReal.ofReal (2 * A * δ ^ 2) * ENNReal.ofReal (h (p n) ^ 2) +
        ENNReal.ofReal (2 * A * δ ^ 2 * η ^ 2) * J n := fun n ↦
    hlocal'' δ hδ0 (min_le_left _ _) hδ1 φ μ hφ hd f hf (p n)
  have hsmall : 2 * A * δ ^ 2 * η ^ 2 * N ≤ 1 / 2 := by
    have h1 : δ ^ 2 * N ≤ C₀ := by
      rw [le_div_iff₀ (by positivity)] at hN
      linarith
    calc 2 * A * δ ^ 2 * η ^ 2 * N = 2 * A * η ^ 2 * (δ ^ 2 * N) := by ring
      _ ≤ 2 * A * η ^ 2 * C₀ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 / 2 := by
          rw [hη2]
          field_simp
          ring
  have hlower : I ≤ ENNReal.ofReal (2 * A * δ ^ 2) * S + ENNReal.ofReal (1 / 2) * I := by
    calc I = ∫⁻ w in ⋃ n, rhoBall μ (p n) δ, ENNReal.ofReal (h w ^ 2) ∂σ := by
          rw [hp, setLIntegral_univ]
      _ ≤ ∑' n, ∫⁻ w in rhoBall μ (p n) δ, ENNReal.ofReal (h w ^ 2) ∂σ :=
          lintegral_iUnion_le _ _
      _ ≤ ∑' n, (ENNReal.ofReal (2 * A * δ ^ 2) * ENNReal.ofReal (h (p n) ^ 2) +
            ENNReal.ofReal (2 * A * δ ^ 2 * η ^ 2) * J n) := _root_.tsum_le_tsum hlocal
      _ = ENNReal.ofReal (2 * A * δ ^ 2) * S +
            ENNReal.ofReal (2 * A * δ ^ 2 * η ^ 2) * ∑' n, J n := by
          rw [_root_.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
      _ ≤ ENNReal.ofReal (2 * A * δ ^ 2) * S +
            ENNReal.ofReal (2 * A * δ ^ 2 * η ^ 2) * (N * I) := by
          gcongr
      _ ≤ _ := by
          rw [← mul_assoc (ENNReal.ofReal (2 * A * δ ^ 2 * η ^ 2)), ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (by positivity)]
          gcongr
  rw [hS', ← hIeq]
  constructor
  · rw [ENNReal.ofReal_mul hCs0.le, ← hIeq]
    exact hupper.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _)) le_rfl)
  · refine le_mul_of_le_mul_add_half hItop hStop (by positivity) ?_ hlower
    have h3 : 2 * A * δ ^ 2 ≤ 2 * A :=
      mul_le_of_le_one_right (by positivity) (pow_le_one₀ hδ0.le hδ1)
    have h4 : 4 * A ≤ Cs := le_max_right _ _
    linarith

end RandomZeros
