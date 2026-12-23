/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames
public import RandomZeros.VarianceLower

/-!
# Large deviations: almost independent points

In a fixed disc there are `≃ L` points where the normalized functions are almost independent.
-/

open MeasureTheory ProbabilityTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate Laplacian ComplexOrder

public section

namespace RandomZeros

universe v

/-- For `L` large the radius `ρ` of `L μ` is at most `r / 2` on `D(z₀, r / 2)`. -/
private theorem massRadius_scaled_le_of_mem_ball {μ : Measure ℂ} {z₀ : ℂ} {r γ γ' C L : ℝ}
    (hγ : 0 < γ) (hC : 0 < C) (hr : 0 < r)
    (hρup : ∀ L : ℝ, 1 ≤ L → ∀ z ∈ closedBall (0 : ℂ) (‖z₀‖ + r),
      C⁻¹ * L ^ (-γ') ≤ massRadius (scaled L μ) z ∧ massRadius (scaled L μ) z ≤ C * L ^ (-γ))
    (hL : max 1 ((2 * C / r) ^ (1 / γ)) ≤ L) :
    ∀ z ∈ ball z₀ (r / 2), massRadius (scaled L μ) z ≤ r / 2 := by
  intro z hz
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  have hz' : z ∈ closedBall (0 : ℂ) (‖z₀‖ + r) := by
    rw [mem_closedBall, dist_zero_right]
    rw [mem_ball, dist_eq_norm] at hz
    have := norm_le_norm_add_norm_sub' z z₀
    linarith
  refine (hρup L hL1 z hz').2.trans ?_
  have h1 : 2 * C / r ≤ L ^ γ := by
    have h2 : (2 * C / r) ^ (1 / γ) ≤ L := (le_max_right _ _).trans hL
    have h3 := Real.rpow_le_rpow (by positivity) h2 hγ.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hγ.ne', Real.rpow_one] at h3
  rw [Real.rpow_neg hL0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hL0 _)]
  rw [div_le_iff₀ hr] at h1
  linarith

/-- There is a finite subset of `D(z₀, r / 2)`, separated at the scale `R ρ`, which is maximal:
every point `w` of the disc is at distance less than `R max (ρ z) (ρ w)` from one of its points. -/
private theorem exists_maximal_separated {ν : Measure ℂ} {Cd : ℝ≥0}
    (hνd : IsDoublingMeasure ν Cd) {z₀ : ℂ} {r R₁ : ℝ} (hR₁2 : 2 ≤ R₁)
    (hρsmall : ∀ z ∈ ball z₀ (r / 2), massRadius ν z ≤ r / 2) :
    ∃ S : Finset ℂ, (S : Set ℂ) ⊆ ball z₀ (r / 2) ∧
      (S : Set ℂ).Pairwise (fun z w ↦ R₁ * max (massRadius ν z) (massRadius ν w) ≤ dist z w) ∧
      ∀ w ∈ ball z₀ (r / 2), ∃ z ∈ S,
        dist z w < R₁ * max (massRadius ν z) (massRadius ν w) := by
  set ρ := massRadius ν
  have hρ0 : ∀ z, 0 < ρ z := fun z ↦ hνd.massRadius_pos z
  set Good : Finset ℂ → Prop := fun S ↦ (S : Set ℂ) ⊆ ball z₀ (r / 2) ∧
    (S : Set ℂ).Pairwise fun z w ↦ R₁ * max (ρ z) (ρ w) ≤ dist z w
  have hfin : ∀ x s, ν (ball x s) ≠ ∞ := fun x s ↦ (hνd.measure_ball_lt_top x s).ne
  have hbound : ∀ S, Good S → (S.card : ℝ) ≤ ν.real (ball z₀ r) := by
    intro S hS
    have hdisj : (S : Set ℂ).PairwiseDisjoint fun z ↦ ball z (ρ z) := by
      intro z hz w hw hne
      refine ball_disjoint_ball (le_trans ?_ (hS.2 hz hw hne))
      have h1 := le_max_left (ρ z) (ρ w)
      have h2 := le_max_right (ρ z) (ρ w)
      have h3 := mul_le_mul_of_nonneg_right hR₁2
        (show 0 ≤ max (ρ z) (ρ w) from (hρ0 z).le.trans h1)
      linarith
    have h1 : ∑ z ∈ S, ν (ball z (ρ z)) ≤ ν (ball z₀ r) := by
      rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
      refine measure_mono (iUnion₂_subset fun z hz ↦ ball_subset_ball' ?_)
      have h2 := hρsmall z (hS.1 hz)
      have h3 := mem_ball.1 (hS.1 hz)
      linarith
    rw [Finset.sum_congr rfl fun z _ ↦ hνd.measure_ball_massRadius z, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h1
    have h2 := ENNReal.toReal_mono (hfin _ _) h1
    rwa [ENNReal.toReal_natCast] at h2
  classical
  set N := ⌊ν.real (ball z₀ r)⌋₊
  set k := Nat.findGreatest (fun n ↦ ∃ S, Good S ∧ S.card = n) N
  have h0 : ∃ S, Good S ∧ S.card = 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨S, hS, hSk⟩ : ∃ S, Good S ∧ S.card = k :=
    Nat.findGreatest_spec (P := fun n ↦ ∃ S, Good S ∧ S.card = n) (Nat.zero_le N) h0
  have hmax : ∀ w ∈ ball z₀ (r / 2), ∃ z ∈ S, dist z w < R₁ * max (ρ z) (ρ w) := by
    intro w hw
    by_contra hcontra
    push Not at hcontra
    have hwS : w ∉ S := fun h ↦ by
      have h1 := hcontra w h
      rw [dist_self, max_self] at h1
      have := mul_pos (show 0 < R₁ by linarith) (hρ0 w)
      linarith
    have hG : Good (insert w S) := by
      refine ⟨?_, ?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset hw hS.1
      · rw [Finset.coe_insert]
        refine hS.2.insert fun z hz _ ↦ ⟨?_, hcontra z hz⟩
        rw [dist_comm, max_comm]
        exact hcontra z hz
    have hcard : (insert w S).card = k + 1 := by rw [Finset.card_insert_of_notMem hwS, hSk]
    have hle : k + 1 ≤ N := by
      refine Nat.le_floor ?_
      rw [← hcard]
      exact hbound _ hG
    have := Nat.le_findGreatest (P := fun n ↦ ∃ S, Good S ∧ S.card = n) hle
      ⟨_, hG, hcard⟩
    omega
  exact ⟨S, hS.1, hS.2, hmax⟩

/-- If `S` is maximal as in `exists_maximal_separated` then `ν(D(z₀, r / 2)) ≤ M |S|`, where
`M` bounds the mass of the discs `D^{R₂}(z)`. -/
private theorem measure_le_card_mul {ν : Measure ℂ} {Cd : ℝ≥0} (hνd : IsDoublingMeasure ν Cd)
    {A γc : ℝ} (hcor : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (ζ z : ℂ) (r : ℝ), 1 ≤ r →
      dist ζ z ≤ r * massRadius μ ζ → A⁻¹ * r ^ (-γc) ≤ massRadius μ ζ / massRadius μ z ∧
        massRadius μ ζ / massRadius μ z ≤ A * r ^ γc)
    {z₀ : ℂ} {r R₁ R₂ M : ℝ} {S : Finset ℂ}
    (hbd : ∀ z : ℂ, ν (rhoBall ν z R₂) ≤ ENNReal.ofReal M) (hR₁1 : 1 ≤ R₁)
    (hR₂ : R₂ = A * R₁ ^ γc * R₁) (hR₁R₂ : R₁ ≤ R₂)
    (hmax : ∀ w ∈ ball z₀ (r / 2), ∃ z ∈ S,
      dist z w < R₁ * max (massRadius ν z) (massRadius ν w)) :
    ν (ball z₀ (r / 2)) ≤ ENNReal.ofReal (S.card * M) := by
  set ρ := massRadius ν
  have hρ0 : ∀ z, 0 < ρ z := fun z ↦ hνd.massRadius_pos z
  have hcov : ball z₀ (r / 2) ⊆ ⋃ z ∈ S, rhoBall ν z R₂ := by
    intro w hw
    obtain ⟨z, hz, hzw⟩ := hmax w hw
    refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
    rw [rhoBall, mem_ball, dist_comm]
    change dist z w < R₂ * ρ z
    rcases le_total (ρ w) (ρ z) with h | h
    · rw [max_eq_left h] at hzw
      exact hzw.trans_le (mul_le_mul_of_nonneg_right hR₁R₂ (hρ0 z).le)
    · rw [max_eq_right h] at hzw
      have h1 := (hcor ν hνd w z R₁ hR₁1 (by rw [dist_comm]; exact hzw.le)).2
      change ρ w / ρ z ≤ A * R₁ ^ γc at h1
      rw [div_le_iff₀ (hρ0 z)] at h1
      calc dist z w < R₁ * ρ w := hzw
        _ ≤ R₁ * (A * R₁ ^ γc * ρ z) := mul_le_mul_of_nonneg_left h1 (by linarith)
        _ = R₂ * ρ z := by rw [hR₂]; ring
  have h1 : ν (ball z₀ (r / 2)) ≤ ∑ _z ∈ S, ENNReal.ofReal M :=
    (measure_mono hcov).trans ((measure_biUnion_finset_le S _).trans
      (Finset.sum_le_sum fun z _ ↦ hbd z))
  rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at h1
  exact h1

/-- If `S` is separated at the scale `R₁ ρ` with `R₁` large, then
`∑_{w ∈ S, w ≠ z} |corr(z, w)| ≤ 1/2` for every `z ∈ S`. -/
private theorem sum_norm_corr_le_of_separated {φ : ℂ → ℝ} {ν : Measure ℂ} {Cd : ℝ≥0}
    (hνd : IsDoublingMeasure ν Cd) {A γc : ℝ}
    (hcor : ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ (ζ z : ℂ) (r : ℝ), 1 ≤ r →
      dist ζ z ≤ r * massRadius μ ζ → A⁻¹ * r ^ (-γc) ≤ massRadius μ ζ / massRadius μ z ∧
        massRadius μ ζ / massRadius μ z ≤ A * r ^ γc)
    {C c ε R R₁ : ℝ}
    (htail : ∀ (ι : Type) (p : ι → ℂ), HasBoundedCount ν p 1 → ∀ z : ℂ,
      ∑' n, (rhoBall ν z R)ᶜ.indicator (fun w ↦ ENNReal.ofReal
        (dist w z ^ (0 : ℝ) * Real.exp (-(c * phiDist ν w z ^ ε)))) (p n) ≤
          ENNReal.ofReal (1 / (2 * C) * massRadius ν z ^ (0 : ℝ)))
    {u : ℕ → ℂ → ℂ} (hu : HasKernelEstimates φ ν u C c ε) (hC : 0 < C) (hR₁R : R ≤ R₁)
    (hR₁A : 2 * A ≤ R₁) (hR₁2 : 2 ≤ R₁) {S : Finset ℂ}
    (hS2 : (S : Set ℂ).Pairwise fun z w ↦
      R₁ * max (massRadius ν z) (massRadius ν w) ≤ dist z w) :
    ∀ z ∈ S, ∑ w ∈ S.erase z, ‖corr u z w‖ ≤ 1 / 2 := by
  set ρ := massRadius ν
  have hρ0 : ∀ z, 0 < ρ z := fun z ↦ hνd.massRadius_pos z
  intro z hz
  have hcount : HasBoundedCount ν (fun w : S ↦ (w : ℂ)) 1 := by
    intro ζ
    rw [Nat.cast_one, encard_le_one_iff]
    intro a b ha hb
    by_contra hab
    have hab' : (a : ℂ) ≠ b := fun h ↦ hab (Subtype.ext h)
    have h1 := hS2 a.property b.property hab'
    have ha' : (a : ℂ) ∈ ball ζ (1 * ρ ζ) := ha
    have hb' : (b : ℂ) ∈ ball ζ (1 * ρ ζ) := hb
    rw [one_mul, mem_ball] at ha' hb'
    -- `ρ ζ ≤ A ρ a`
    have h2 := (hcor ν hνd ζ a 1 le_rfl (by
      rw [dist_comm, one_mul]; exact ha'.le)).2
    rw [Real.one_rpow, mul_one] at h2
    change ρ ζ / ρ a ≤ A at h2
    rw [div_le_iff₀ (hρ0 a)] at h2
    have h3 := dist_triangle_right (a : ℂ) b ζ
    have h4 : 2 * A * ρ a ≤ R₁ * max (ρ a) (ρ b) :=
      mul_le_mul hR₁A (le_max_left _ _) (hρ0 a).le (by linarith)
    linarith
  have h := htail S (fun w : S ↦ (w : ℂ)) hcount z
  simp only [Real.rpow_zero, one_mul, mul_one] at h
  rw [tsum_fintype] at h
  have h1 : ∀ w ∈ S.erase z, ENNReal.ofReal ‖corr u z w‖ ≤
      ENNReal.ofReal C * (rhoBall ν z R)ᶜ.indicator
        (fun w ↦ ENNReal.ofReal (Real.exp (-(c * phiDist ν w z ^ ε)))) w := by
    intro w hw
    obtain ⟨hne, hwS⟩ := Finset.mem_erase.1 hw
    have hmem : w ∈ (rhoBall ν z R)ᶜ := by
      rw [mem_compl_iff, rhoBall, mem_ball, not_lt]
      refine le_trans ?_ (hS2 hwS hz hne)
      exact mul_le_mul hR₁R (le_max_right _ _) (hρ0 z).le (by linarith)
    rw [indicator_of_mem hmem, ← ENNReal.ofReal_mul hC.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hsym : ‖corr u z w‖ = ‖corr u w z‖ := by
      rw [corr, corr, norm_div, norm_div, ← conj_covKernel w z, Complex.norm_conj,
        mul_comm (covKernel u z z).re]
    rw [hsym]
    exact hu.norm_corr_le w z
  have h2 : ∑ w ∈ S.erase z, ENNReal.ofReal ‖corr u z w‖ ≤ ENNReal.ofReal (1 / 2) := by
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h3 : ∑ w ∈ S.erase z, (rhoBall ν z R)ᶜ.indicator
          (fun w ↦ ENNReal.ofReal (Real.exp (-(c * phiDist ν w z ^ ε)))) w ≤
        ENNReal.ofReal (1 / (2 * C)) := by
      refine le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset z S)) ?_
      rw [← Finset.sum_coe_sort S]
      exact h
    refine (mul_le_mul_right h3 _).trans_eq ?_
    rw [← ENNReal.ofReal_mul hC.le]
    congr 1
    field_simp
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _,
    ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h2
  exact h2

/-- In a fixed disc there are at least `c L` points at which the normalized functions are almost
independent.  Restated as `exists_almost_independent_points`. -/
theorem almost_independent_points {φ : ℂ → ℝ} {μ : Measure ℂ} (hφ : IsDoublingWeight φ μ)
    (C c ε : ℝ) (z₀ : ℂ) {r : ℝ} (hr : 0 < r) : ∃ c' L₀ : ℝ, 0 < c' ∧ 0 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
    ∀ u : ℕ → ℂ → ℂ, HasKernelEstimates (fun z ↦ L * φ z) (scaled L μ) u C c ε →
    ∃ S : Finset ℂ, (S : Set ℂ) ⊆ ball z₀ r ∧ c' * L ≤ S.card ∧
      ∀ z ∈ S, ∑ w ∈ S.erase z, ‖corr u z w‖ ≤ 1 / 2 := by
  by_cases hcon : 1 ≤ C ∧ 0 < c ∧ 0 < ε
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun L _ u hu ↦
      absurd ⟨hu.one_le, hu.pos_c, hu.pos_ε⟩ hcon⟩
  obtain ⟨hC1, hc, hε⟩ := hcon
  have hC : 0 < C := by linarith
  obtain ⟨Cd, hd⟩ := hφ.doubling
  have hμ : IsDoublingMeasure μ Cd := hφ.isDoublingMeasure hd
  obtain ⟨A, γc, hA, hγc, hcor⟩ := corollary3 Cd
  obtain ⟨R, hR1, htail⟩ := tsum_exp_phiDist_tail_le Cd (ε := ε) (c := c) (k := 0)
    (η := 1 / (2 * C)) hε hc le_rfl (by positivity) 1
  obtain ⟨γb, Ab, -, -, hAb, hbd⟩ := measure_rhoBall_bounds Cd
  obtain ⟨γ, γ', hγ, -, hrad⟩ := massRadius_scaled_bounds Cd
  obtain ⟨C₂, hC₂, hρup⟩ := hrad μ hμ (‖z₀‖ + r)
  set R₁ : ℝ := max R (max (2 * A) 2)
  have hR₁R : R ≤ R₁ := le_max_left _ _
  have hR₁A : 2 * A ≤ R₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hR₁2 : 2 ≤ R₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hR₁1 : 1 ≤ R₁ := by linarith
  set R₂ : ℝ := A * R₁ ^ γc * R₁ with hR₂
  have hAR : 1 ≤ A * R₁ ^ γc :=
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hR₁1 hγc.le)
  have hR₁R₂ : R₁ ≤ R₂ := le_mul_of_one_le_left (by linarith) hAR
  have hR₂0 : 0 < R₂ := by linarith
  set M : ℝ := Ab * max (R₂ ^ γb) (R₂ ^ (1 / γb))
  have hM0 : 0 < M :=
    mul_pos hAb (lt_max_of_lt_left (Real.rpow_pos_of_pos hR₂0 _))
  set m : ℝ := μ.real (ball z₀ (r / 2))
  have hm0 : 0 < m := ENNReal.toReal_pos (hμ.measure_ball_pos z₀ (by positivity)).ne'
    (hμ.measure_ball_lt_top _ _).ne
  refine ⟨m / M, max 1 ((2 * C₂ / r) ^ (1 / γ)), div_pos hm0 hM0, lt_max_of_lt_left one_pos,
    fun L hL u hu ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := by linarith
  set ν := scaled L μ with hν
  have hνd : IsDoublingMeasure ν Cd := (hφ.scaled hL0).isDoublingMeasure (hd.scaled L)
  set ρ := massRadius ν
  have hρsmall : ∀ z ∈ ball z₀ (r / 2), ρ z ≤ r / 2 :=
    massRadius_scaled_le_of_mem_ball hγ hC₂ hr hρup hL
  obtain ⟨S, hS1, hS2, hmax⟩ := exists_maximal_separated hνd (z₀ := z₀) hR₁2 hρsmall
  refine ⟨S, hS1.trans (ball_subset_ball (by linarith)), ?_, ?_⟩
  · -- the count
    have h1 := measure_le_card_mul (M := M) hνd hcor
      (fun z ↦ (hbd ν hνd z R₂ hR₂0).2) hR₁1 hR₂ hR₁R₂ hmax
    have h2 := ENNReal.toReal_le_of_le_ofReal (by positivity) h1
    have h3 : (ν (ball z₀ (r / 2))).toReal = L * m := by
      rw [← measureReal_def, hν, scaled, measureReal_ennreal_smul_apply,
        ENNReal.toReal_ofReal hL0.le]
    rw [h3] at h2
    rw [div_mul_eq_mul_div, div_le_iff₀ hM0, mul_comm m]
    exact h2
  · exact sum_norm_corr_le_of_separated hνd hcor (htail ν hνd) hu hC hR₁R hR₁A hR₁2 hS2

end RandomZeros
