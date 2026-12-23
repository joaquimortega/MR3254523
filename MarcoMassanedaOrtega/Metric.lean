/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import MarcoMassanedaOrtega.Doubling.Basic

/-!
# The metric `d_φ` and Lemma 4 (Marco, Massaneda and Ortega-Cerdà, p. 869)

The paper's distance `d_φ` is the path metric of `ρ⁻² dz ⊗ dz̄`,
`d_φ(z, ζ) = inf ∫₀¹ |γ'(t)| ρ(γ(t))⁻¹ dt` over piecewise `C¹` curves from `z` to `ζ`.  We take
the infimum over **polygonal** paths (finite lists of vertices), which gives the same value for
continuous `ρ > 0` and avoids reparametrisation and concatenation of `C¹` curves.

This file records the comparison of `d_φ` with `qdist μ z ζ = |z - ζ|/ρ(z)` (Lemma 4), with the
upper exponent of Lemma 4(b) corrected (the printed exponent `2 - δ` is false).
Adapted from MR2006561 (see `VENDORED_A.md`).
-/

open MeasureTheory Metric Set Filter Topology AnalysisToolkit
open scoped ENNReal NNReal

@[expose] public noncomputable section

namespace MMO

/-- The `ρ`-length of the segment `[a, b]`: `|b - a| ∫₀¹ ρ(a + t(b - a))⁻¹ dt`. -/
def segLength (μ : Measure ℂ) (a b : ℂ) : ℝ :=
  ‖b - a‖ * ∫ t in (0 : ℝ)..1, (massRadius μ (a + (t : ℂ) * (b - a)))⁻¹

/-- The `ρ`-length of the polygonal path through the vertices of a list. -/
def polyLength (μ : Measure ℂ) : List ℂ → ℝ
  | a :: b :: l => segLength μ a b + polyLength μ (b :: l)
  | _ => 0

/-- The distance `d_φ(z, ζ)` (with `Δφ = μ`): the infimum of the `ρ`-lengths of the polygonal
paths `z = z₀, z₁, …, z_n, z_{n+1} = ζ`. -/
def rhoDist (μ : Measure ℂ) (z ζ : ℂ) : ℝ :=
  ⨅ l : List ℂ, polyLength μ (z :: (l ++ [ζ]))

/-! ## Elementary properties of polygonal lengths -/

theorem segLength_nonneg (μ : Measure ℂ) (a b : ℂ) : 0 ≤ segLength μ a b :=
  mul_nonneg (norm_nonneg _) (intervalIntegral.integral_nonneg zero_le_one
    fun _ _ ↦ inv_nonneg.2 (massRadius_nonneg μ _))

private theorem polyLength_nonneg (μ : Measure ℂ) : ∀ L : List ℂ, 0 ≤ polyLength μ L
  | a :: b :: l => add_nonneg (segLength_nonneg μ a b) (polyLength_nonneg μ (b :: l))
  | [] => by simp [polyLength]
  | [_] => by simp [polyLength]

private theorem bddBelow_polyLength (μ : Measure ℂ) (z ζ : ℂ) :
    BddBelow (range fun l : List ℂ ↦ polyLength μ (z :: (l ++ [ζ]))) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact polyLength_nonneg μ _⟩

private theorem rhoDist_le_polyLength (μ : Measure ℂ) (z ζ : ℂ) (l : List ℂ) :
    rhoDist μ z ζ ≤ polyLength μ (z :: (l ++ [ζ])) :=
  ciInf_le (bddBelow_polyLength μ z ζ) l

theorem rhoDist_nonneg (μ : Measure ℂ) (z ζ : ℂ) : 0 ≤ rhoDist μ z ζ :=
  le_ciInf fun _ ↦ polyLength_nonneg μ _

theorem rhoDist_le_segLength (μ : Measure ℂ) (z ζ : ℂ) : rhoDist μ z ζ ≤ segLength μ z ζ := by
  simpa [polyLength] using rhoDist_le_polyLength μ z ζ []

theorem rhoDist_self (μ : Measure ℂ) (z : ℂ) : rhoDist μ z z = 0 :=
  le_antisymm ((rhoDist_le_segLength μ z z).trans_eq (by simp [segLength]))
    (rhoDist_nonneg μ z z)

/-- `segLength` is symmetric (substitution `t ↦ 1 - t`). -/
private theorem segLength_comm (μ : Measure ℂ) (a b : ℂ) :
    segLength μ a b = segLength μ b a := by
  unfold segLength
  rw [norm_sub_rev]
  congr 1
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ ↦ (massRadius μ (b + (t : ℂ) * (a - b)))⁻¹) (1 : ℝ) (a := 0) (b := 1)
  simp only [sub_self, sub_zero] at h
  rw [← h]
  congr 1
  ext t
  congr 2
  push_cast
  ring

/-- Concatenation of polygonal paths at a common vertex. -/
private theorem polyLength_append (μ : Measure ℂ) (w : ℂ) (B : List ℂ) :
    ∀ A : List ℂ, polyLength μ (A ++ [w]) + polyLength μ (w :: B) = polyLength μ (A ++ w :: B)
  | [] => by simp [polyLength]
  | [a] => by simp [polyLength]
  | a :: b :: A => by
    have h := polyLength_append μ w B (b :: A)
    simp only [List.cons_append, polyLength] at h ⊢
    linarith

private theorem polyLength_reverse (μ : Measure ℂ) :
    ∀ L : List ℂ, polyLength μ L.reverse = polyLength μ L
  | [] => rfl
  | [_] => rfl
  | a :: b :: L => by
    have h1 := polyLength_reverse μ (b :: L)
    have h2 := polyLength_append μ b [a] L.reverse
    have h3 : (a :: b :: L).reverse = L.reverse ++ b :: [a] := by simp
    rw [h3, ← h2, ← List.reverse_cons, h1]
    simp only [polyLength, segLength_comm μ b a]
    ring

theorem rhoDist_comm (μ : Measure ℂ) (z ζ : ℂ) : rhoDist μ z ζ = rhoDist μ ζ z := by
  unfold rhoDist
  rw [← List.reverse_involutive.surjective.iInf_comp]
  congr 1
  ext l
  rw [← polyLength_reverse μ (ζ :: (l ++ [z]))]
  simp

theorem rhoDist_triangle (μ : Measure ℂ) (z w ζ : ℂ) :
    rhoDist μ z ζ ≤ rhoDist μ z w + rhoDist μ w ζ := by
  refine le_ciInf_add_ciInf fun l₁ l₂ ↦ ?_
  have h := polyLength_append μ w (l₂ ++ [ζ]) (z :: l₁)
  calc rhoDist μ z ζ ≤ polyLength μ (z :: ((l₁ ++ w :: l₂) ++ [ζ])) :=
        rhoDist_le_polyLength μ z ζ _
    _ = polyLength μ (z :: (l₁ ++ [w])) + polyLength μ (w :: (l₂ ++ [ζ])) := by
        rw [show z :: ((l₁ ++ w :: l₂) ++ [ζ]) = (z :: l₁) ++ w :: (l₂ ++ [ζ]) by simp, ← h]
        simp

/-! ## The radial potential: lower bound for `d_φ` -/

/-- For a continuous `g ≥ 0` with `g(|w - z|) ≤ ρ(w)⁻¹`, the potential
`G(s) = ∫₀ˢ g` satisfies `G(|b - z|) - G(|a - z|) ≤ segLength μ a b`. -/
private theorem sub_le_segLength {μ : Measure ℂ} (hρ : ∀ w, 0 < massRadius μ w) {z : ℂ}
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u)
    (hgρ : ∀ w, g ‖w - z‖ ≤ (massRadius μ w)⁻¹) (a b : ℂ) :
    (∫ u in (0 : ℝ)..‖b - z‖, g u) - ∫ u in (0 : ℝ)..‖a - z‖, g u ≤ segLength μ a b := by
  set G : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, g u
  have hG : ∀ s, HasDerivAt G (g s) s := fun s ↦ (hg.integral_hasStrictDerivAt 0 s).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun s ↦ (hG s).continuousAt
  set γ : ℝ → ℂ := fun t ↦ a + (t : ℂ) * (b - a) with hγdef
  have hγ : ∀ t, HasDerivAt γ (b - a) t := by
    intro t
    have h := (((hasDerivAt_id t).ofReal_comp).mul_const (b - a)).const_add a
    simp only [id, Complex.ofReal_one, one_mul] at h
    exact h
  set φ : ℝ → ℝ := fun t ↦ ‖γ t - z‖ with hφdef
  have hγsub : ∀ s t : ℝ, γ s - γ t = ((s - t : ℝ) : ℂ) * (b - a) := by
    intro s t
    simp only [hγdef]
    push_cast
    ring
  have hφlip : LipschitzWith ‖b - a‖₊ φ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    simp only [hφdef, Real.dist_eq, coe_nnNorm]
    calc |‖γ s - z‖ - ‖γ t - z‖| ≤ ‖(γ s - z) - (γ t - z)‖ := abs_norm_sub_norm_le _ _
      _ = ‖b - a‖ * |s - t| := by
        rw [sub_sub_sub_cancel_right, hγsub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          mul_comm]
  set φ' : ℝ → ℝ := fun t ↦ if γ t = z then ‖b - a‖ else deriv φ t with hφ'def
  have hφ' : ∀ t, HasDerivWithinAt φ (φ' t) (Ici t) t := by
    intro t
    by_cases ht : γ t = z
    · simp only [hφ'def, ht, ↓reduceIte]
      have hlin : HasDerivAt (fun s : ℝ ↦ (s - t) * ‖b - a‖) ‖b - a‖ t := by
        simpa using ((hasDerivAt_id t).sub_const t).mul_const ‖b - a‖
      refine hlin.hasDerivWithinAt.congr_of_mem (fun s hs ↦ ?_) self_mem_Ici
      have hs' : 0 ≤ s - t := sub_nonneg.2 hs
      simp only [hφdef]
      rw [← ht, hγsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs']
    · simp only [hφ'def, ht, ↓reduceIte]
      have hd : DifferentiableAt ℝ φ t :=
        ((hγ t).differentiableAt.sub_const z).norm ℝ (sub_ne_zero.2 ht)
      exact hd.hasDerivAt.hasDerivWithinAt
  have hφ'le : ∀ t, φ' t ≤ ‖b - a‖ := by
    intro t
    simp only [hφ'def]
    split_ifs
    · exact le_rfl
    · have := norm_deriv_le_of_lipschitz (x₀ := t) hφlip
      rw [Real.norm_eq_abs, coe_nnNorm] at this
      exact (le_abs_self _).trans this
  have hρc : Continuous fun t ↦ (massRadius μ (γ t))⁻¹ :=
    ((continuous_massRadius_any μ).comp (hγdef ▸ (continuous_const.add
      (Complex.continuous_ofReal.mul continuous_const)))).inv₀ fun t ↦ (hρ _).ne'
  set B : ℝ → ℝ := fun t ↦ G ‖a - z‖ + ‖b - a‖ * ∫ u in (0 : ℝ)..t, (massRadius μ (γ u))⁻¹
    with hBdef
  have hB : ∀ t, HasDerivAt B (‖b - a‖ * (massRadius μ (γ t))⁻¹) t := fun t ↦
    ((hρc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul ‖b - a‖).const_add _
  have hBc : Continuous B := continuous_iff_continuousAt.2 fun t ↦ (hB t).continuousAt
  have key := image_le_of_deriv_right_le_deriv_boundary (f := G ∘ φ)
    (f' := fun t ↦ g (φ t) * φ' t) (a := 0) (b := 1) (B := B)
    (B' := fun t ↦ ‖b - a‖ * (massRadius μ (γ t))⁻¹)
    (hGc.comp hφlip.continuous).continuousOn
    (fun t _ ↦ (hG (φ t)).comp_hasDerivWithinAt t (hφ' t))
    (by simp [hφdef, hγdef, hBdef]) hBc.continuousOn
    (fun t _ ↦ (hB t).hasDerivWithinAt)
    (fun t _ ↦ by
      calc g (φ t) * φ' t ≤ g (φ t) * ‖b - a‖ := mul_le_mul_of_nonneg_left (hφ'le t) (hg0 _)
        _ ≤ (massRadius μ (γ t))⁻¹ * ‖b - a‖ :=
          mul_le_mul_of_nonneg_right (hgρ (γ t)) (norm_nonneg _)
        _ = ‖b - a‖ * (massRadius μ (γ t))⁻¹ := mul_comm _ _)
    (right_mem_Icc.2 zero_le_one)
  have h1 : γ 1 = b := by simp [hγdef]
  simp only [Function.comp_apply, hφdef, h1, hBdef] at key
  rw [segLength]
  linarith

/-- Telescoping the segment bound along a polygonal path. -/
private theorem sub_le_polyLength {μ : Measure ℂ} (F : ℂ → ℝ)
    (hF : ∀ a b, F b - F a ≤ segLength μ a b) :
    ∀ (l : List ℂ) (a c : ℂ), F c - F a ≤ polyLength μ (a :: (l ++ [c]))
  | [], a, c => by simpa [polyLength] using hF a c
  | b :: l, a, c => by
    have h1 := sub_le_polyLength F hF l b c
    have h2 := hF a b
    simp only [List.cons_append, polyLength] at h1 ⊢
    linarith

private theorem integral_le_rhoDist {μ : Measure ℂ} (hρ : ∀ w, 0 < massRadius μ w) {z : ℂ}
    {g : ℝ → ℝ} (hg : Continuous g) (hg0 : ∀ u, 0 ≤ g u)
    (hgρ : ∀ w, g ‖w - z‖ ≤ (massRadius μ w)⁻¹) (ζ : ℂ) :
    ∫ u in (0 : ℝ)..‖ζ - z‖, g u ≤ rhoDist μ z ζ := by
  refine le_ciInf fun l ↦ ?_
  simpa using sub_le_polyLength (μ := μ) (fun w ↦ ∫ u in (0 : ℝ)..‖w - z‖, g u)
    (sub_le_segLength hρ hg hg0 hgρ) l z ζ

/-- The lower bound (L) and the upper bound (U) for the constants of
`massRadius_comparison`: with `q = |z - ζ|/ρ(z)`,
`q / (A (1 + q)^{1-δ}) ≤ d_φ(z, ζ) ≤ A q (1 + q)^η`. -/
private theorem rhoDist_bounds {μ : Measure ℂ} {Cd : ℝ≥0} (hμ : IsDoublingMeasure μ Cd)
    {A δ η : ℝ} (hA : 1 ≤ A) (hδ1 : δ < 1) (hη : 0 < η)
    (hcomp : ∀ z ζ : ℂ, massRadius μ ζ ≤ A * massRadius μ z * (1 + qdist μ z ζ) ^ (1 - δ) ∧
      massRadius μ z ≤ A * massRadius μ ζ * (1 + qdist μ z ζ) ^ η) (z ζ : ℂ) :
    qdist μ z ζ / (A * (1 + qdist μ z ζ) ^ (1 - δ)) ≤ rhoDist μ z ζ ∧
      rhoDist μ z ζ ≤ A * qdist μ z ζ * (1 + qdist μ z ζ) ^ η := by
  have hρ : ∀ w, 0 < massRadius μ w := hμ.massRadius_pos
  set ρ₀ := massRadius μ z
  have hρ₀ : 0 < ρ₀ := hρ z
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hdist : ‖ζ - z‖ = dist z ζ := by rw [dist_comm, dist_eq_norm]
  have hq : qdist μ z ζ = ‖ζ - z‖ / ρ₀ := by rw [qdist, hdist]
  constructor
  · -- (L): the radial potential with `g = 1/U`, `U(u) = A ρ₀ (1 + |u|/ρ₀)^{1-δ}`
    set U : ℝ → ℝ := fun u ↦ A * ρ₀ * (1 + |u| / ρ₀) ^ (1 - δ) with hUdef
    have hUpos : ∀ u, 0 < U u := fun u ↦
      mul_pos (mul_pos hA0 hρ₀) (Real.rpow_pos_of_pos (by positivity) _)
    have hUmono : ∀ u v, |u| ≤ |v| → U u ≤ U v := fun u v huv ↦
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by gcongr) (by linarith)) (mul_pos hA0 hρ₀).le
    have hUc : Continuous U := continuous_const.mul
      ((continuous_const.add (continuous_abs.div_const ρ₀)).rpow_const
        fun _ ↦ Or.inr (by linarith))
    have hg : Continuous fun u ↦ (U u)⁻¹ := hUc.inv₀ fun u ↦ (hUpos u).ne'
    have hgρ : ∀ w, (U ‖w - z‖)⁻¹ ≤ (massRadius μ w)⁻¹ := by
      intro w
      refine inv_anti₀ (hρ w) ?_
      have h := (hcomp z w).1
      rwa [qdist, dist_comm, dist_eq_norm, ← abs_norm] at h
    have hL := integral_le_rhoDist hρ hg (fun u ↦ (inv_pos.2 (hUpos u)).le) hgρ ζ
    have hmono : ∫ _ in (0 : ℝ)..‖ζ - z‖, (U ‖ζ - z‖)⁻¹ ≤ ∫ u in (0 : ℝ)..‖ζ - z‖, (U u)⁻¹ :=
      intervalIntegral.integral_mono_on (norm_nonneg _) intervalIntegrable_const
        (hg.intervalIntegrable _ _) fun u hu ↦ inv_anti₀ (hUpos u)
          (hUmono u _ (by rw [abs_of_nonneg hu.1, abs_norm]; exact hu.2))
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    refine le_trans (le_of_eq ?_) (hmono.trans hL)
    rw [hq, hUdef]
    simp only [abs_norm]
    field_simp
  · -- (U): the straight segment
    set q := qdist μ z ζ with hqdef
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, (massRadius μ (z + (t : ℂ) * (ζ - z)))⁻¹ ≤
        A * (1 + q) ^ η / ρ₀ := by
      intro t ht
      have h := (hcomp z (z + (t : ℂ) * (ζ - z))).2
      have hqt : qdist μ z (z + (t : ℂ) * (ζ - z)) ≤ q := by
        rw [qdist, hqdef, qdist]
        gcongr
        rw [dist_eq_norm, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hqt0 : 0 ≤ qdist μ z (z + (t : ℂ) * (ζ - z)) := div_nonneg dist_nonneg hρ₀.le
      have h2 : (1 + qdist μ z (z + (t : ℂ) * (ζ - z))) ^ η ≤ (1 + q) ^ η :=
        Real.rpow_le_rpow (by linarith) (by linarith) hη.le
      have hρt := hρ (z + (t : ℂ) * (ζ - z))
      rw [le_div_iff₀ hρ₀, inv_mul_le_iff₀ hρt]
      calc ρ₀ ≤ A * massRadius μ (z + (t : ℂ) * (ζ - z)) *
            (1 + qdist μ z (z + (t : ℂ) * (ζ - z))) ^ η := h
        _ ≤ A * massRadius μ (z + (t : ℂ) * (ζ - z)) * (1 + q) ^ η :=
          mul_le_mul_of_nonneg_left h2 (mul_pos hA0 hρt).le
        _ = massRadius μ (z + (t : ℂ) * (ζ - z)) * (A * (1 + q) ^ η) := by ring
    have hρc : Continuous fun t : ℝ ↦ (massRadius μ (z + (t : ℂ) * (ζ - z)))⁻¹ :=
      ((continuous_massRadius_any μ).comp (continuous_const.add
        (Complex.continuous_ofReal.mul continuous_const))).inv₀ fun t ↦ (hρ _).ne'
    have hI := intervalIntegral.integral_mono_on (μ := volume) zero_le_one (hρc.intervalIntegrable _
        _)
      intervalIntegrable_const hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at hI
    calc rhoDist μ z ζ ≤ segLength μ z ζ := rhoDist_le_segLength μ z ζ
      _ ≤ ‖ζ - z‖ * (A * (1 + q) ^ η / ρ₀) := mul_le_mul_of_nonneg_left hI (norm_nonneg _)
      _ = A * q * (1 + q) ^ η := by rw [hq]; ring

/-! ## Lemma 4 -/

/-- **Lemma 4(a)** (p. 869): at bounded scale, `d_φ(z, ζ) ≃ |z - ζ|/ρ(z)`:
for every `r` there is `C` (depending on `Cd`, `r`) with
`C⁻¹ |z-ζ|/ρ(z) ≤ d_φ(z,ζ) ≤ C |z-ζ|/ρ(z)` if `|z - ζ| ≤ rρ(z)`. -/
theorem lemma4a (Cd : ℝ≥0) (r : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ,
      dist z ζ ≤ r * massRadius μ z →
        C⁻¹ * qdist μ z ζ ≤ rhoDist μ z ζ ∧ rhoDist μ z ζ ≤ C * qdist μ z ζ := by
  obtain ⟨A, δ, η, hA, -, hδ1, hη, hcomp⟩ := massRadius_comparison Cd
  set R := max r 1
  set κ := max η (1 - δ)
  have hR1 : 1 ≤ R := le_max_right _ _
  have h1R : 1 ≤ 1 + R := by linarith
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hpos : 0 < A * (1 + R) ^ κ := mul_pos hA0 (Real.rpow_pos_of_pos (by linarith) _)
  refine ⟨A * (1 + R) ^ κ, hpos, fun μ hμ z ζ hzζ ↦ ?_⟩
  obtain ⟨hL, hU⟩ := rhoDist_bounds hμ hA hδ1 hη (hcomp μ hμ) z ζ
  set q := qdist μ z ζ
  have hρ := hμ.massRadius_pos z
  have hq0 : 0 ≤ q := div_nonneg dist_nonneg hρ.le
  have hqR : q ≤ R := ((div_le_iff₀ hρ).2 hzζ).trans (le_max_left _ _)
  have hpow1 : (1 + q) ^ (1 - δ) ≤ (1 + R) ^ κ :=
    (Real.rpow_le_rpow (by linarith) (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le h1R (le_max_right _ _))
  have hpow2 : (1 + q) ^ η ≤ (1 + R) ^ κ :=
    (Real.rpow_le_rpow (by linarith) (by linarith) hη.le).trans
      (Real.rpow_le_rpow_of_exponent_le h1R (le_max_left _ _))
  constructor
  · calc (A * (1 + R) ^ κ)⁻¹ * q = q / (A * (1 + R) ^ κ) := inv_mul_eq_div _ _
      _ ≤ q / (A * (1 + q) ^ (1 - δ)) :=
        div_le_div_of_nonneg_left hq0 (mul_pos hA0 (Real.rpow_pos_of_pos (by linarith) _))
          (mul_le_mul_of_nonneg_left hpow1 hA0.le)
      _ ≤ rhoDist μ z ζ := hL
  · calc rhoDist μ z ζ ≤ A * q * (1 + q) ^ η := hU
      _ ≤ A * q * (1 + R) ^ κ := mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hA0.le hq0)
      _ = A * (1 + R) ^ κ * q := by ring

/-- **Lemma 4(b)** (p. 869), corrected: there is `δ ∈ (0, 1)` (depending on `Cd`) such that for
every `r > 0`, `C⁻¹ (|z-ζ|/ρ(z))^δ ≤ d_φ(z,ζ) ≤ C (|z-ζ|/ρ(z))^{1/δ}` if `|z - ζ| > rρ(z)`.
The paper prints the upper exponent `2 - δ`, which is false in general (for
`μ = |z|^{10} dm` and `z = 0`, `d_φ(0, ζ) ≃ |ζ|^6`). -/
theorem lemma4b (Cd : ℝ≥0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ r : ℝ, 0 < r → ∃ C : ℝ, 0 < C ∧
      ∀ μ : Measure ℂ, IsDoublingMeasure μ Cd → ∀ z ζ : ℂ, r * massRadius μ z < dist z ζ →
        C⁻¹ * qdist μ z ζ ^ δ ≤ rhoDist μ z ζ ∧ rhoDist μ z ζ ≤ C * qdist μ z ζ ^ (1 / δ) := by
  obtain ⟨A, δc, η, hA, hδc, hδc1, hη, hcomp⟩ := massRadius_comparison Cd
  set δ := min δc (1 / (1 + η)) with hδdef
  have hδ : 0 < δ := lt_min hδc (by positivity)
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hδc1
  have hδδc : δ ≤ δc := min_le_left _ _
  have hηδ : 1 + η ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]
    have h := min_le_right δc (1 / (1 + η))
    rw [← hδdef, le_div_iff₀ (by linarith)] at h
    linarith
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  refine ⟨δ, hδ, hδ1, fun r hr ↦ ?_⟩
  have hK : 1 ≤ 1 + 1 / r := by have := one_div_pos.2 hr; linarith
  have hKpos : 0 < (1 + 1 / r) ^ (1 / δ) := Real.rpow_pos_of_pos (by linarith) _
  refine ⟨A * (1 + 1 / r) ^ (1 / δ), mul_pos hA0 hKpos, fun μ hμ z ζ hzζ ↦ ?_⟩
  obtain ⟨hL, hU⟩ := rhoDist_bounds hμ hA hδc1 hη (hcomp μ hμ) z ζ
  set q := qdist μ z ζ
  have hρ := hμ.massRadius_pos z
  have hrq : r < q := (lt_div_iff₀ hρ).2 hzζ
  have hq : 0 < q := hr.trans hrq
  have h1q : 1 + q ≤ (1 + 1 / r) * q := by
    have : 1 ≤ q / r := (one_le_div hr).2 hrq.le
    calc 1 + q ≤ q / r + q := by linarith
      _ = (1 + 1 / r) * q := by ring
  constructor
  · have h1 : (1 + q) ^ (1 - δc) ≤ (1 + q) ^ (1 - δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (1 + q) ^ (1 - δ) ≤ ((1 + 1 / r) * q) ^ (1 - δ) :=
      Real.rpow_le_rpow (by linarith) h1q (by linarith)
    have h3 : ((1 + 1 / r) * q) ^ (1 - δ) = (1 + 1 / r) ^ (1 - δ) * q ^ (1 - δ) :=
      Real.mul_rpow (by linarith) hq.le
    have h4 : (1 + 1 / r) ^ (1 - δ) ≤ (1 + 1 / r) ^ (1 / δ) :=
      Real.rpow_le_rpow_of_exponent_le hK (by linarith)
    have hqpos : 0 < q ^ (1 - δ) := Real.rpow_pos_of_pos hq _
    have hE : A * (1 + q) ^ (1 - δc) ≤ A * (1 + 1 / r) ^ (1 / δ) * q ^ (1 - δ) := by
      calc A * (1 + q) ^ (1 - δc) ≤ A * ((1 + 1 / r) ^ (1 / δ) * q ^ (1 - δ)) :=
            mul_le_mul_of_nonneg_left (h1.trans (h2.trans (h3.le.trans
              (mul_le_mul_of_nonneg_right h4 hqpos.le)))) hA0.le
        _ = A * (1 + 1 / r) ^ (1 / δ) * q ^ (1 - δ) := by ring
    have hqδ : q ^ δ = q / q ^ (1 - δ) := by
      rw [eq_div_iff hqpos.ne', ← Real.rpow_add hq, show δ + (1 - δ) = 1 by ring, Real.rpow_one]
    calc (A * (1 + 1 / r) ^ (1 / δ))⁻¹ * q ^ δ
        = q / (A * (1 + 1 / r) ^ (1 / δ) * q ^ (1 - δ)) := by
          rw [hqδ]; field_simp
      _ ≤ q / (A * (1 + q) ^ (1 - δc)) :=
          div_le_div_of_nonneg_left hq.le (mul_pos hA0 (Real.rpow_pos_of_pos (by linarith) _)) hE
      _ ≤ rhoDist μ z ζ := hL
  · calc rhoDist μ z ζ ≤ A * q * (1 + q) ^ η := hU
      _ ≤ A * ((1 + q) ^ (1 : ℝ) * (1 + q) ^ η) := by
          rw [Real.rpow_one, ← mul_assoc]
          gcongr
          linarith
      _ = A * (1 + q) ^ (1 + η) := by rw [Real.rpow_add (by linarith)]
      _ ≤ A * (1 + q) ^ (1 / δ) := by
          gcongr
          · linarith
      _ ≤ A * ((1 + 1 / r) * q) ^ (1 / δ) := by
          gcongr
      _ = A * (1 + 1 / r) ^ (1 / δ) * q ^ (1 / δ) := by
          rw [Real.mul_rpow (by linarith) hq.le]; ring

end MMO
