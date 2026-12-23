/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames.Tools

/-!
# Orthonormal bases and normalized reproducing kernels of the Fock space

Lemmas used in `RandomZeros.Frames`: expansion in an orthonormal basis, the size of the
reproducing kernel on the diagonal, and the frame of the normalized kernels at the points of a
sampling sequence.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate InnerProductSpace

public section

namespace RandomZeros.FramesTools

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {K : ℂ → ℂ → ℂ}

/-- The inner product of `F²_φ` is Hermitian. -/
theorem conj_fockInner (f g : ℂ → ℂ) : conj (fockInner φ μ f g) = fockInner φ μ g f := by
  rw [fockInner, fockInner, ← integral_conj]
  congr 1
  ext z
  simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
  ring

/-- The inner product of `F²_φ` is antilinear in the second variable. -/
theorem fockInner_const_mul_right (f g : ℂ → ℂ) (a : ℂ) :
    fockInner φ μ f (fun z ↦ a * g z) = conj a * fockInner φ μ f g := by
  rw [fockInner, fockInner, ← integral_const_mul]
  congr 1
  ext z
  rw [map_mul]
  ring

/-- An orthonormal basis of `F²_φ` is a Hilbert basis of its Hilbert space model. -/
theorem exists_hilbertBasis
    [TauCeti.IsBergmanMeasure ⊤ (fockMeasure (fockWeight φ μ))] (hφ : IsDoublingWeight φ μ)
    {e : ℕ → ℂ → ℂ} (he : IsFockBasis φ μ e) :
    ∃ b : HilbertBasis ℕ ℂ (FockH φ μ), ∀ n, (fun z ↦ ev z (b n)) = e n := by
  choose E hE using fun n ↦ exists_ev_eq hφ (he.memFockSpace n)
  have hon : Orthonormal ℂ E := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [inner_eq_fockInner hφ, hE, hE, he.orthonormal]
    simp only [eq_comm]
  have hbot : (Submodule.span ℂ (range E))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have h0 : (fun z ↦ ev z x) = 0 := by
      refine he.complete _ (memFockSpace_ev hφ x) fun n ↦ ?_
      rw [← hE n, ← inner_eq_fockInner hφ]
      exact Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (mem_range_self n)) hx
    have h1 := norm_sq_eq_fockNormSq hφ x
    rw [h0] at h1
    simpa [fockNormSq] using h1
  refine ⟨HilbertBasis.mkOfOrthogonalEqBot hon hbot, fun n ↦ ?_⟩
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]
  exact hE n

/-- An orthonormal basis of `F²_φ` expands it with constant `1`. -/
theorem isFockExpansion_of_basis (hφ : IsDoublingWeight φ μ) {e : ℕ → ℂ → ℂ}
    (he : IsFockBasis φ μ e) : IsFockExpansion φ μ e 1 := by
  have := isBergman hφ
  obtain ⟨b, hb⟩ := exists_hilbertBasis hφ he
  have hev : ∀ n z, ev z (b n) = e n z := fun n z ↦ congrFun (hb n) z
  refine ⟨le_rfl, he.memFockSpace, fun s a ↦ ?_, fun f hf ↦ ?_⟩
  · have h1 : (fun z ↦ ∑ n ∈ s, a n * e n z) = fun z ↦ ev z (∑ n ∈ s, a n • b n) := by
      ext z
      simp only [map_sum, map_smul, smul_eq_mul, hev]
    rw [h1, ← norm_sq_eq_fockNormSq hφ, one_mul]
    refine le_of_eq (Complex.ofReal_injective ?_)
    have h2 := b.orthonormal.inner_sum a a s
    rw [inner_self_eq_norm_sq_to_K] at h2
    push_cast
    refine h2.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [Complex.conj_mul']
  · obtain ⟨x, hx⟩ := exists_ev_eq hφ hf
    have hs : HasSum (fun n ↦ ‖b.repr x n‖ ^ 2) (‖x‖ ^ 2) := by
      have := lp.hasSum_norm (p := 2) (by norm_num) (b.repr x)
      simpa using this
    refine ⟨fun n ↦ b.repr x n, hs.summable, ?_, fun z ↦ ?_⟩
    · rw [hs.tsum_eq, one_mul, norm_sq_eq_fockNormSq hφ, hx]
    · have := (b.hasSum_repr x).mapL (ev z)
      simpa only [map_smul, smul_eq_mul, hev, congrFun hx z] using this

/-- The covariance kernel of an orthonormal basis is the reproducing kernel. -/
theorem covKernel_eq_of_basis (hφ : IsDoublingWeight φ μ) {e : ℕ → ℂ → ℂ}
    (he : IsFockBasis φ μ e) (hK : IsFockKernel φ μ K) : covKernel e = K := by
  have := isBergman hφ
  obtain ⟨b, hb⟩ := exists_hilbertBasis hφ he
  have hev : ∀ n z, ev z (b n) = e n z := fun n z ↦ congrFun (hb n) z
  ext z w
  obtain ⟨x, hx⟩ := exists_ev_eq hφ (hK.memFockSpace w)
  have hc : ∀ n, b.repr x n = conj (e n w) := by
    intro n
    rw [b.repr_apply_apply, inner_eq_fockInner hφ, hx, hb, ← conj_fockInner,
      ← hK.reproducing _ (he.memFockSpace n)]
  have h := (b.hasSum_repr x).mapL (ev z)
  simp only [map_smul, smul_eq_mul, hev, hc, congrFun hx z] at h
  rw [covKernel, ← h.tsum_eq]
  exact tsum_congr fun n ↦ mul_comm _ _

/-- The size of the reproducing kernel on the diagonal. -/
theorem exists_diag_bounds (Cd : ℝ≥0) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ K : ℂ → ℂ → ℂ, IsFockKernel φ μ K → ∀ z, ‖K z z‖ = (K z z).re ∧
      C⁻¹ * Real.exp (2 * φ z) ≤ ‖K z z‖ ∧ ‖K z z‖ ≤ C * Real.exp (2 * φ z) := by
  obtain ⟨C, hC, H⟩ := covKernel_self_bounds Cd 1
  refine ⟨C, hC, fun φ μ hφ hd K hK z ↦ ?_⟩
  obtain ⟨e, he⟩ := exists_isFockBasis' hφ
  have h := H φ μ hφ hd e (isFockExpansion_of_basis hφ he) z
  rw [covKernel_eq_of_basis hφ he hK] at h
  have h1 : ‖K z z‖ = (K z z).re := by
    rw [hK.self_eq z, Complex.norm_real, Complex.ofReal_re,
      Real.norm_of_nonneg (fockNormSq_nonneg _ _ _)]
  rw [h1]
  exact ⟨rfl, h.2⟩

/-- The modulus of the normalized kernel. -/
theorem norm_normalizedKernel (K : ℂ → ℂ → ℂ) (ζ z : ℂ) :
    ‖normalizedKernel K ζ z‖ = ‖K z ζ‖ / √‖K ζ ζ‖ := by
  rw [normalizedKernel, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- The normalized kernel is a real multiple of the kernel. -/
theorem normalizedKernel_eq_mul (K : ℂ → ℂ → ℂ) (ζ : ℂ) :
    normalizedKernel K ζ = fun z ↦ (((√‖K ζ ζ‖)⁻¹ : ℝ) : ℂ) * K z ζ := by
  ext z
  rw [normalizedKernel, Complex.ofReal_inv, div_eq_inv_mul]

/-- The normalized kernels are in `F²_φ`. -/
theorem memFockSpace_normalizedKernel (hK : IsFockKernel φ μ K) (ζ : ℂ) :
    MemFockSpace φ μ (normalizedKernel K ζ) := by
  rw [normalizedKernel_eq_mul]
  exact (hK.memFockSpace ζ).const_mul _

/-- `⟨f, k_ζ⟩ = f(ζ) / K(ζ, ζ)^{1/2}`. -/
theorem fockInner_normalizedKernel (hK : IsFockKernel φ μ K) {f : ℂ → ℂ}
    (hf : MemFockSpace φ μ f) (ζ : ℂ) :
    fockInner φ μ f (normalizedKernel K ζ) = f ζ / (√‖K ζ ζ‖ : ℂ) := by
  rw [normalizedKernel_eq_mul, fockInner_const_mul_right, ← hK.reproducing f hf,
    Complex.conj_ofReal, Complex.ofReal_inv, div_eq_inv_mul]

/-- The normalized kernels have norm one. -/
theorem fockNormSq_normalizedKernel (hK : IsFockKernel φ μ K) {ζ : ℂ}
    (h : ‖K ζ ζ‖ = (K ζ ζ).re) (h0 : 0 < ‖K ζ ζ‖) :
    fockNormSq φ μ (normalizedKernel K ζ) = 1 := by
  apply Complex.ofReal_injective
  rw [← fockInner_self, fockInner_normalizedKernel hK (memFockSpace_normalizedKernel hK ζ),
    normalizedKernel, div_div, ← Complex.ofReal_mul, Real.mul_self_sqrt (norm_nonneg _),
    Complex.ofReal_one, div_eq_one_iff_eq (Complex.ofReal_ne_zero.2 h0.ne')]
  rw [h, hK.self_eq, Complex.ofReal_re]

/-- A bound of a sum in `[0, ∞]` gives summability and the bound in `ℝ`. -/
theorem summable_of_tsum_ofReal_le {g : ℕ → ℝ} {M : ℝ} (hg : ∀ n, 0 ≤ g n) (hM : 0 ≤ M)
    (h : ∑' n, ENNReal.ofReal (g n) ≤ ENNReal.ofReal M) : Summable g ∧ ∑' n, g n ≤ M := by
  have hs : ∀ s : Finset ℕ, ∑ n ∈ s, g n ≤ M := by
    intro s
    rw [← ENNReal.ofReal_le_ofReal_iff hM, ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hg n]
    exact (sum_le_tsum s).trans h
  have h1 := summable_of_sum_le hg hs
  exact ⟨h1, h1.tsum_le_of_sum_le hs⟩

/-- The normalized kernels at the points of a sampling sequence are a frame of the Hilbert space
model of `F²_φ`. -/
theorem exists_isFrame (Cd : ℝ≥0) (Cs : ℝ) : ∃ B : ℝ, 1 ≤ B ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ) [TauCeti.IsBergmanMeasure ⊤ (fockMeasure (fockWeight φ μ))],
    IsDoublingWeight φ μ → IsDoublingWith μ Cd → ∀ K : ℂ → ℂ → ℂ, IsFockKernel φ μ K →
    ∀ p : ℕ → ℂ, IsSamplingWith φ μ p Cs → ∀ U : ℕ → FockH φ μ,
      (∀ n, (fun z ↦ ev z (U n)) = normalizedKernel K (p n)) → IsFrame U B := by
  obtain ⟨C, hC, hdiag⟩ := exists_diag_bounds Cd
  have hC0 : 0 < C := one_pos.trans_le hC
  refine ⟨max 1 (C * Cs), le_max_left _ _, fun φ μ _ hφ hd K hK p hp U hU ↦ ?_⟩
  have hCs : 0 < Cs := hp.1
  set B := max 1 (C * Cs)
  have hB0 : 0 < B := one_pos.trans_le (le_max_left _ _)
  have main : ∀ x : FockH φ μ, Summable (fun n ↦ ‖⟪U n, x⟫_ℂ‖ ^ 2) ∧
      ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2 ≤ B * ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ B * ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2 := by
    intro x
    set f : ℂ → ℂ := fun z ↦ ev z x with hf
    have hfm : MemFockSpace φ μ f := memFockSpace_ev hφ x
    set g : ℕ → ℝ := fun n ↦ ‖f (p n)‖ ^ 2 * Real.exp (-2 * φ (p n)) with hg
    have hg0 : ∀ n, 0 ≤ g n := fun n ↦ by positivity
    have hsamp := hp.2 f hfm
    have hN : fockNormSq φ μ f = ‖x‖ ^ 2 := (norm_sq_eq_fockNormSq hφ x).symm
    rw [hN] at hsamp
    obtain ⟨hgs, hgle⟩ := summable_of_tsum_ofReal_le hg0 (by positivity) hsamp.1
    have hglow : ‖x‖ ^ 2 ≤ Cs * ∑' n, g n := by
      have h := hsamp.2
      rwa [← ENNReal.ofReal_tsum_of_nonneg hg0 hgs, ← ENNReal.ofReal_mul hCs.le,
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCs.le (tsum_nonneg hg0))] at h
    have hterm : ∀ n, ‖⟪U n, x⟫_ℂ‖ ^ 2 ≤ C * g n ∧ g n ≤ C * ‖⟪U n, x⟫_ℂ‖ ^ 2 := by
      intro n
      obtain ⟨-, hlow, hup⟩ := hdiag φ μ hφ hd K hK (p n)
      have hpos : 0 < ‖K (p n) (p n)‖ :=
        (mul_pos (inv_pos.2 hC0) (Real.exp_pos _)).trans_le hlow
      have h1 : ‖⟪U n, x⟫_ℂ‖ ^ 2 = ‖f (p n)‖ ^ 2 / ‖K (p n) (p n)‖ := by
        rw [inner_eq_fockInner hφ, hU, ← hf, fockInner_normalizedKernel hK hfm, norm_div,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt (norm_nonneg _)]
      have h2 : g n = ‖f (p n)‖ ^ 2 / Real.exp (2 * φ (p n)) := by
        simp only [hg, neg_mul, Real.exp_neg, div_eq_mul_inv]
      rw [h1, h2, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hpos (Real.exp_pos _),
        div_le_div_iff₀ (Real.exp_pos _) hpos]
      rw [inv_mul_le_iff₀ hC0] at hlow
      constructor
      · calc ‖f (p n)‖ ^ 2 * Real.exp (2 * φ (p n))
            ≤ ‖f (p n)‖ ^ 2 * (C * ‖K (p n) (p n)‖) := by gcongr
          _ = _ := by ring
      · calc ‖f (p n)‖ ^ 2 * ‖K (p n) (p n)‖
            ≤ ‖f (p n)‖ ^ 2 * (C * Real.exp (2 * φ (p n))) := by gcongr
          _ = _ := by ring
    have hs : Summable fun n ↦ ‖⟪U n, x⟫_ℂ‖ ^ 2 :=
      (hgs.mul_left C).of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun n ↦ (hterm n).1
    refine ⟨hs, ?_, ?_⟩
    · calc ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2 ≤ ∑' n, C * g n :=
            hs.tsum_le_tsum (fun n ↦ (hterm n).1) (hgs.mul_left C)
        _ = C * ∑' n, g n := tsum_mul_left
        _ ≤ C * (Cs * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hgle hC0.le
        _ = C * Cs * ‖x‖ ^ 2 := by ring
        _ ≤ B * ‖x‖ ^ 2 := by
            gcongr
            exact le_max_right _ _
    · have h1 : ∑' n, g n ≤ C * ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2 := by
        rw [← tsum_mul_left]
        exact hgs.tsum_le_tsum (fun n ↦ (hterm n).2) (hs.mul_left C)
      calc ‖x‖ ^ 2 ≤ Cs * ∑' n, g n := hglow
        _ ≤ Cs * (C * ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2) := mul_le_mul_of_nonneg_left h1 hCs.le
        _ = C * Cs * ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2 := by ring
        _ ≤ B * ∑' n, ‖⟪U n, x⟫_ℂ‖ ^ 2 := by
            gcongr
            exact le_max_right _ _
  exact ⟨hB0, fun x ↦ (main x).1, fun x ↦ (main x).2.1, fun x ↦ (main x).2.2⟩

/-- The size of `k_ζ` from the size of the kernel and the diagonal. -/
theorem norm_normalizedKernel_le_of {φ : ℂ → ℝ} {K : ℂ → ℂ → ℂ} {C C₁ : ℝ}
    {ζ z : ℂ} {E : ℝ} (hC : 0 < C) (hC₁ : 0 ≤ C₁) (hE : 0 ≤ E)
    (hlow : C⁻¹ * Real.exp (2 * φ ζ) ≤ ‖K ζ ζ‖)
    (hK : ‖K z ζ‖ ≤ C₁ * Real.exp (φ z + φ ζ) * E) :
    ‖normalizedKernel K ζ z‖ ≤ C₁ * √C * Real.exp (φ z) * E := by
  have hpos : 0 < ‖K ζ ζ‖ := (mul_pos (inv_pos.2 hC) (Real.exp_pos _)).trans_le hlow
  have h1 : Real.exp (φ ζ) ≤ √C * √‖K ζ ζ‖ := by
    rw [← Real.sqrt_mul hC.le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_natCast_mul, Nat.cast_ofNat]
    exact (inv_mul_le_iff₀ hC).1 hlow
  rw [norm_normalizedKernel, div_le_iff₀ (Real.sqrt_pos.2 hpos)]
  refine hK.trans ?_
  rw [Real.exp_add]
  calc C₁ * (Real.exp (φ z) * Real.exp (φ ζ)) * E
      ≤ C₁ * (Real.exp (φ z) * (√C * √‖K ζ ζ‖)) * E := by gcongr
    _ = _ := by ring

end RandomZeros.FramesTools
