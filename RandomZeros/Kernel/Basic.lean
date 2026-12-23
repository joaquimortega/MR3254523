/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Defs
public import WeightedFock.BergmanSpace
public import MarcoMassanedaOrtega.Local
public import MarcoMassanedaOrtega.Appendix
public import MarcoMassanedaOrtega.Integrals

/-!
# The Fock space with the measure `dm / ρ²`

The space `F²_φ` of the paper has the norm `∫ |f|² e^{-2φ} dm / ρ²`.  It is the space of
J. Marzo and J. Ortega-Cerdà (norm `∫ |f|² e^{-2φ'} dm`) for the continuous weight
`φ' = φ + log ρ`.  Membership in `F²_φ` is tested with `∫ |f|² e^{-2φ} dσ`, `dσ = dm / ρ²`
(`memFockSpace_of_lintegral_le`).

## Implementation notes

* The existence of an orthonormal basis indexed by `ℕ` is obtained from a Hilbert basis of the
  weighted Bergman space in `L²(e^{-2φ'} dm)`: it is countable because the space is separable, and
  infinite because the functions `zᵏ P`, `k ≤ n`, with a peak function `P`, are linearly
  independent for every `n`.
* SIMPLIFICATION: `IsFockKernel.conj_symm` follows from the reproducing property alone,
  `K(w, z) = ⟨K_z, K_w⟩`, without the Bergman kernel of `φ + log ρ`.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO WeightedFock
open scoped ENNReal NNReal ComplexConjugate Laplacian

public section

namespace RandomZeros

variable {φ : ℂ → ℝ} {μ : Measure ℂ} {K : ℂ → ℂ → ℂ} {f g : ℂ → ℂ}

/-- The weight `φ + log ρ`: the norm of `F²_φ` is `∫ |f|² e^{-2(φ + log ρ)} dm`. -/
@[expose] noncomputable def fockWeight (φ : ℂ → ℝ) (μ : Measure ℂ) (z : ℂ) : ℝ :=
  φ z + Real.log (massRadius μ z)

/-- The weight `L φ`, with the measure `L μ`. -/
theorem _root_.MMO.IsDoublingWeight.scaled (hφ : IsDoublingWeight φ μ) {L : ℝ} (hL : 0 < L) :
    IsDoublingWeight (fun z ↦ L * φ z) (scaled L μ) :=
  hφ.const_mul hL

/-- Scaling a measure does not change its doubling constant. -/
theorem _root_.MMO.IsDoublingWith.scaled {Cd : ℝ≥0} (h : IsDoublingWith μ Cd) (L : ℝ) :
    IsDoublingWith (scaled L μ) Cd :=
  isDoublingWith_smul h _

/-- The radius `ρ` of the measure of a doubling weight is positive. -/
theorem massRadius_pos (hφ : IsDoublingWeight φ μ) (z : ℂ) : 0 < massRadius μ z := by
  obtain ⟨_, h⟩ := hφ.exists_isDoublingMeasure
  exact h.massRadius_pos z

/-- The weight `φ + log ρ` is continuous. -/
theorem continuous_fockWeight (hφ : IsDoublingWeight φ μ) : Continuous (fockWeight φ μ) := by
  exact hφ.continuous.add
    ((continuous_massRadius_any μ).log fun z ↦ (massRadius_pos hφ z).ne')

/-- `e^{-2φ} ρ⁻² = e^{-2(φ + log ρ)}`. -/
private theorem exp_fockWeight (hφ : IsDoublingWeight φ μ) (z : ℂ) :
    (massRadius μ z ^ 2)⁻¹ * Real.exp (-2 * φ z) = Real.exp (-2 * fockWeight φ μ z) := by
  have h := massRadius_pos hφ z
  rw [fockWeight, mul_add, Real.exp_add, mul_comm, ← Real.exp_log (inv_pos.2 (pow_pos h 2)),
    Real.log_inv, Real.log_pow]
  push_cast
  ring_nf

/-- The density `ρ⁻²` of `σ` is measurable. -/
private theorem measurable_sigmaDensity (μ : Measure ℂ) :
    Measurable fun z ↦ ENNReal.ofReal ((massRadius μ z ^ 2)⁻¹) :=
  (((continuous_massRadius_any μ).measurable.pow_const 2).inv).ennreal_ofReal

/-- Integrals against `dσ = dm / ρ²`. -/
private theorem integral_sigma {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : ℂ → E) :
    ∫ z, F z ∂sigmaMeasure μ = ∫ z, (massRadius μ z ^ 2)⁻¹ • F z := by
  rw [sigmaMeasure, integral_withDensity_eq_integral_toReal_smul (measurable_sigmaDensity μ)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg (massRadius μ z)))]

/-- `F²_φ` is the Fock space, with the measure `dm`, of the weight `φ + log ρ`. -/
theorem memFockSpace_iff (hφ : IsDoublingWeight φ μ) :
    MemFockSpace φ μ f ↔ MemFock (fockWeight φ μ) 2 f := by
  refine and_congr_right fun hf ↦ ?_
  have hc := hφ.continuous
  have hχ := continuous_fockWeight hφ
  have hfc := hf.continuous
  have h1 : Continuous fun z ↦ f z * (Real.exp (-φ z) : ℂ) := by fun_prop
  have h2 : Continuous fun z ↦ f z * (Real.exp (-fockWeight φ μ z) : ℂ) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm h1.aestronglyMeasurable,
    memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable, sigmaMeasure,
    integrable_withDensity_iff_integrable_smul' (measurable_sigmaDensity μ)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integrable_congr (.of_forall fun z ↦ ?_)
  have e := exp_fockWeight hφ z
  simp only [ENNReal.toReal_ofReal (inv_nonneg.2 (sq_nonneg (massRadius μ z))),
    norm_mul_ofReal_exp_sq, smul_eq_mul, mul_neg, ← neg_mul]
  rw [← e]
  ring

/-- The inner product of `F²_φ` with the weight `φ + log ρ`. -/
theorem fockInner_eq_integral (hφ : IsDoublingWeight φ μ) (f g : ℂ → ℂ) :
    fockInner φ μ f g =
      ∫ z, f z * conj (g z) * (Real.exp (-2 * fockWeight φ μ z) : ℂ) := by
  rw [fockInner, integral_sigma]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [← exp_fockWeight hφ z, real_smul]
  push_cast
  ring

/-- The norm of `F²_φ` with the weight `φ + log ρ`. -/
theorem fockNormSq_eq_integral (hφ : IsDoublingWeight φ μ) (f : ℂ → ℂ) :
    fockNormSq φ μ f = ∫ z, ‖f z‖ ^ 2 * Real.exp (-2 * fockWeight φ μ z) := by
  rw [fockNormSq, integral_sigma]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [← exp_fockWeight hφ z, smul_eq_mul]
  ring

/-- The squared norm is nonnegative. -/
theorem fockNormSq_nonneg (φ : ℂ → ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) : 0 ≤ fockNormSq φ μ f := by
  exact integral_nonneg fun _ ↦ by positivity

/-- `⟨f, f⟩ = ‖f‖²`. -/
theorem fockInner_self (φ : ℂ → ℝ) (μ : Measure ℂ) (f : ℂ → ℂ) :
    fockInner φ μ f f = (fockNormSq φ μ f : ℂ) := by
  rw [fockInner, fockNormSq, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [Complex.mul_conj']
  push_cast
  ring

/-- The inner product of `F²_φ` is Hermitian. -/
theorem conj_fockInner (f g : ℂ → ℂ) : conj (fockInner φ μ f g) = fockInner φ μ g f := by
  rw [fockInner, fockInner, ← integral_conj]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [map_mul, conj_conj, conj_ofReal]
  ring

/-- For `f ∈ F²_φ`, the function `|f|² e^{-2φ}` is integrable with respect to `σ`. -/
theorem MemFockSpace.integrable_norm_sq (hf : MemFockSpace φ μ f) (hφ : Continuous φ) :
    Integrable (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z)) (sigmaMeasure μ) := by
  have hc : Continuous fun z ↦ f z * (Real.exp (-φ z) : ℂ) := by
    have := hf.1.continuous
    fun_prop
  simpa only [norm_mul_ofReal_exp_sq, mul_neg, neg_mul] using
    (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).1 hf.2

/-- The squared norm of `f ∈ F²_φ` as a lower integral. -/
theorem MemFockSpace.lintegral_eq (hf : MemFockSpace φ μ f) (hφ : Continuous φ) :
    ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) ∂sigmaMeasure μ =
      ENNReal.ofReal (fockNormSq φ μ f) :=
  (ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_sq hφ)
    (.of_forall fun _ ↦ by positivity)).symm

/-- An entire function with `∫ |f|² e^{-2φ} dσ ≤ I` is in `F²_φ`, with squared norm at most `I`. -/
theorem memFockSpace_of_lintegral_le {I : ℝ} (hφ : Continuous φ) (hf : Differentiable ℂ f)
    (hI : 0 ≤ I)
    (h : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) ∂sigmaMeasure μ ≤
      ENNReal.ofReal I) : MemFockSpace φ μ f ∧ fockNormSq φ μ f ≤ I := by
  have hfc := hf.continuous
  have hc : Continuous fun z ↦ f z * (Real.exp (-φ z) : ℂ) := by fun_prop
  have hc2 : Continuous fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z) := by fun_prop
  have hi : Integrable (fun z ↦ ‖f z‖ ^ 2 * Real.exp (-2 * φ z)) (sigmaMeasure μ) := by
    refine ⟨hc2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun z ↦ by positivity)]
    exact h.trans_lt ENNReal.ofReal_lt_top
  have hmem : MemFockSpace φ μ f := by
    refine ⟨hf, (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_⟩
    simpa only [norm_mul_ofReal_exp_sq, mul_neg, neg_mul] using hi
  exact ⟨hmem, (ENNReal.ofReal_le_ofReal_iff hI).1 (hmem.lintegral_eq hφ ▸ h)⟩

/-- `F²_φ` is closed under addition. -/
theorem MemFockSpace.add (hf : MemFockSpace φ μ f) (hg : MemFockSpace φ μ g) :
    MemFockSpace φ μ (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  simpa only [Pi.add_apply, add_mul, Pi.add_def] using hf.2.add hg.2

/-- `F²_φ` is closed under multiplication by constants. -/
theorem MemFockSpace.const_mul (hf : MemFockSpace φ μ f) (c : ℂ) :
    MemFockSpace φ μ fun z ↦ c * f z := by
  refine ⟨hf.1.const_mul c, ?_⟩
  simpa only [mul_assoc] using hf.2.const_mul c

/-- `F²_φ` is closed under finite sums. -/
theorem MemFockSpace.sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ}
    (hF : ∀ i ∈ s, MemFockSpace φ μ (F i)) : MemFockSpace φ μ fun z ↦ ∑ i ∈ s, F i z := by
  refine ⟨Differentiable.fun_sum fun i hi ↦ (hF i hi).1, ?_⟩
  simpa only [Finset.sum_mul] using memLp_finsetSum s fun i hi ↦ (hF i hi).2

/-- An entire function with `|f| ≤ B e^{φ(z)} (1 + |z - η| / ρ(η))^{-M}`, `M` large, is in `F²_φ`,
with norm at most `C B`.  It applies to the test functions `appendix_peak`, `appendix_claim`. -/
theorem memFockSpace_of_decay (Cd : ℝ≥0) : ∃ M C : ℝ, 0 < M ∧ 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ (f : ℂ → ℂ) (η : ℂ) (B : ℝ), Differentiable ℂ f →
      (∀ z, ‖f z‖ ≤ B * Real.exp (φ z) * (1 + qdist μ η z) ^ (-M)) →
      MemFockSpace φ μ f ∧ fockNormSq φ μ f ≤ C * B ^ 2 := by
  obtain ⟨m, hm, h⟩ := lemma5b_sigma Cd
  obtain ⟨C, hC, hI⟩ := h m le_rfl
  refine ⟨m / 2, C, by positivity, hC, fun φ μ hφ hd f η B hf hb ↦ ?_⟩
  have hμ := hφ.isDoublingMeasure hd
  have hφc := hφ.continuous
  have hq : ∀ z, 0 ≤ qdist μ η z := fun z ↦ div_nonneg dist_nonneg (hμ.massRadius_pos η).le
  have hle : ∀ z, ‖f z‖ ^ 2 * Real.exp (-2 * φ z) ≤ B ^ 2 * (1 + qdist μ η z) ^ (-m) := by
    intro z
    have h0 : 0 < 1 + qdist μ η z := by linarith [hq z]
    calc ‖f z‖ ^ 2 * Real.exp (-2 * φ z)
        ≤ (B * Real.exp (φ z) * (1 + qdist μ η z) ^ (-(m / 2))) ^ 2 * Real.exp (-2 * φ z) := by
          gcongr
          exact hb z
      _ = B ^ 2 * ((1 + qdist μ η z) ^ (-(m / 2))) ^ 2 *
            (Real.exp (φ z) ^ 2 * Real.exp (-2 * φ z)) := by ring
      _ = _ := by
          rw [← Real.rpow_mul_natCast h0.le, ← Real.exp_natCast_mul, ← Real.exp_add]
          simp
  have hl : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2 * Real.exp (-2 * φ z)) ∂sigmaMeasure μ ≤
      ENNReal.ofReal (C * B ^ 2) := by
    calc _ ≤ ∫⁻ z, ENNReal.ofReal (B ^ 2) * ENNReal.ofReal ((1 + qdist μ η z) ^ (-m))
          ∂sigmaMeasure μ := lintegral_mono fun z ↦ by
            rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (hle z)
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm C,
            ENNReal.ofReal_mul (sq_nonneg _)]
          gcongr
          exact (hI μ hμ η).1
  exact memFockSpace_of_lintegral_le hφc hf (by positivity) hl

/-- The point evaluations are bounded: `|f(z)|² e^{-2φ(z)} ≤ C ‖f‖²`. -/
theorem norm_sq_le_fockNormSq (Cd : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
    ∀ (φ : ℂ → ℝ) (μ : Measure ℂ), IsDoublingWeight φ μ → IsDoublingWith μ Cd →
    ∀ f, MemFockSpace φ μ f → ∀ z,
      ‖f z‖ ^ 2 ≤ C * Real.exp (2 * φ z) * fockNormSq φ μ f := by
  obtain ⟨C, hC, h⟩ := lemma19a_pow Cd 1 one_pos 2 one_le_two
  refine ⟨C, hC, fun φ μ hφ hd f hf z ↦ ?_⟩
  have e : ∀ w, ENNReal.ofReal (‖f w‖ * Real.exp (-φ w)) ^ (2 : ℝ) =
      ENNReal.ofReal (‖f w‖ ^ 2 * Real.exp (-2 * φ w)) := fun w ↦ by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.exp_natCast_mul]
    push_cast
    ring_nf
  have h1 := h φ μ hφ hd f z hf.1.differentiableOn
  simp only [e] at h1
  have h2 := h1.trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  rw [hf.lintegral_eq hφ.continuous, ← ENNReal.ofReal_mul hC.le] at h2
  have h3 := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC.le (fockNormSq_nonneg φ μ f))).1 h2
  change ‖f z‖ ^ 2 * Real.exp (-2 * φ z) ≤ C * fockNormSq φ μ f at h3
  have e1 : Real.exp (-2 * φ z) * Real.exp (2 * φ z) = 1 := by
    rw [← Real.exp_add]
    simp
  calc ‖f z‖ ^ 2 = ‖f z‖ ^ 2 * Real.exp (-2 * φ z) * Real.exp (2 * φ z) := by
        rw [mul_assoc, e1, mul_one]
    _ ≤ C * fockNormSq φ μ f * Real.exp (2 * φ z) := by gcongr
    _ = _ := by ring

/-- A reproducing kernel of `F²_φ` is a Bergman kernel of the weight `φ + log ρ`. -/
theorem isFockKernel_iff (hφ : IsDoublingWeight φ μ) :
    IsFockKernel φ μ K ↔ IsBergmanKernel (fockWeight φ μ) K := by
  constructor
  · intro h
    have h' : IsBergmanKernel (fockWeight φ μ) fun z ζ ↦ conj (K ζ z) := by
      refine ⟨fun z ↦ ?_, fun f hf z ↦ ?_⟩
      · simpa only [conj_conj] using (memFockSpace_iff hφ).1 (h.memFockSpace z)
      · rw [h.reproducing f ((memFockSpace_iff hφ).2 hf) z, fockInner_eq_integral hφ]
    have e : (fun z ζ ↦ conj (K ζ z)) = K := by
      funext z ζ
      simpa only [conj_conj] using (h'.conj_symm ζ z).symm
    rwa [e] at h'
  · intro h
    refine ⟨fun w ↦ (memFockSpace_iff hφ).2 ?_, fun f hf w ↦ ?_⟩
    · simpa only [h.conj_symm w] using h.memFock w
    · rw [fockInner_eq_integral hφ, h.reproducing f ((memFockSpace_iff hφ).1 hf) w]
      simp only [h.conj_symm]

/-- `F²_φ` has exactly one reproducing kernel. -/
theorem existsUnique_isFockKernel' (hφ : IsDoublingWeight φ μ) :
    ∃! K : ℂ → ℂ → ℂ, IsFockKernel φ μ K := by
  simp only [isFockKernel_iff hφ]
  exact existsUnique_isBergmanKernel (continuous_fockWeight hφ)

/-- The reproducing kernel is Hermitian. -/
theorem IsFockKernel.conj_symm (hK : IsFockKernel φ μ K) (z w : ℂ) :
    conj (K z w) = K w z := by
  rw [hK.reproducing _ (hK.memFockSpace w) z, hK.reproducing _ (hK.memFockSpace z) w,
    conj_fockInner]

/-- `K(w, w) = ‖K(·, w)‖²`. -/
theorem IsFockKernel.self_eq (hK : IsFockKernel φ μ K) (w : ℂ) :
    K w w = (fockNormSq φ μ (fun z ↦ K z w) : ℂ) := by
  rw [← fockInner_self]
  exact hK.reproducing _ (hK.memFockSpace w) w

/-- The functions `zᵏ P`, `k ≤ n`, where `P` is a peak function with fast decay, give `n + 1`
linearly independent elements of `F²_φ`. -/
private theorem exists_linearIndependent_memFockSpace (hφ : IsDoublingWeight φ μ) (n : ℕ) :
    ∃ F : Fin (n + 1) → ℂ → ℂ, (∀ k, MemFockSpace φ μ (F k)) ∧
      ∀ c : Fin (n + 1) → ℂ, (∀ z, ∑ k, c k * F k z = 0) → c = 0 := by
  obtain ⟨Cd, hμ⟩ := hφ.exists_isDoublingMeasure
  have hd := hμ.doublingWith
  obtain ⟨M, C, -, -, hdec⟩ := memFockSpace_of_decay Cd
  obtain ⟨Cp, _, hpeak⟩ := appendix_peak Cd (M + n)
  obtain ⟨P, hPd, hP0, hPb⟩ := hpeak φ μ hφ hd 0
  set ρ := massRadius μ 0 with hρdef
  have hρ : 0 < ρ := massRadius_pos hφ 0
  refine ⟨fun k z ↦ z ^ (k : ℕ) * P z, fun k ↦ ?_, fun c hc ↦ ?_⟩
  · refine (hdec φ μ hφ hd _ 0 (Cp * ρ ^ (k : ℕ) * Real.exp (-φ 0))
      ((differentiable_fun_id.fun_pow _).fun_mul hPd) fun z ↦ ?_).1
    have hq : qdist μ 0 z = dist z 0 / ρ := by rw [qdist, dist_comm z, hρdef]
    have hq0 : 0 ≤ dist z 0 / ρ := by positivity
    rw [hq]
    set t := 1 + dist z 0 / ρ with ht
    have ht1 : 1 ≤ t := by linarith
    have ht0 : 0 < t := by linarith
    have hz : ‖z‖ ≤ ρ * t := by
      rw [ht, mul_add, mul_one, mul_div_cancel₀ _ hρ.ne', dist_zero_right]
      linarith
    have hk : ‖z‖ ^ (k : ℕ) ≤ ρ ^ (k : ℕ) * t ^ (n : ℝ) := by
      refine (pow_le_pow_left₀ (norm_nonneg z) hz _).trans ?_
      rw [mul_pow, Real.rpow_natCast]
      gcongr
      · exact Nat.le_of_lt_succ k.isLt
    have hsplit : t ^ (n : ℝ) * t ^ (-(M + n)) = t ^ (-M) := by
      rw [← Real.rpow_add ht0]
      ring_nf
    rw [norm_mul, norm_pow]
    calc ‖z‖ ^ (k : ℕ) * ‖P z‖
        ≤ (ρ ^ (k : ℕ) * t ^ (n : ℝ)) *
            (Cp * Real.exp (φ z - φ 0) * t ^ (-(M + n))) := by
          gcongr
          exact hPb z
      _ = Cp * ρ ^ (k : ℕ) * Real.exp (-φ 0) * Real.exp (φ z) *
            (t ^ (n : ℝ) * t ^ (-(M + n))) := by
          rw [sub_eq_neg_add, Real.exp_add]
          ring
      _ = _ := by rw [hsplit]
  · set Q : Polynomial ℂ := ∑ k, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) with hQ
    have hev : ∀ᶠ z in 𝓝 (0 : ℂ), Q.IsRoot z := by
      have h0 : ∀ᶠ z in 𝓝 (0 : ℂ), P z ≠ 0 :=
        hPd.continuous.continuousAt.eventually_ne (by rw [hP0]; exact one_ne_zero)
      filter_upwards [h0] with z hz
      have h1 : Q.eval z * P z = 0 := by
        rw [hQ, Polynomial.eval_finsetSum, Finset.sum_mul, ← hc z]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
          mul_assoc]
      exact (mul_eq_zero.1 h1).resolve_right hz
    have hQ0 : Q = 0 :=
      Polynomial.eq_zero_of_infinite_isRoot Q (infinite_of_mem_nhds 0 hev)
    funext k
    have h := congrArg (fun R : Polynomial ℂ ↦ R.coeff k) hQ0
    rw [Pi.zero_apply]
    simpa only [hQ, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Polynomial.coeff_zero] using h

/-- `F²_φ` has an orthonormal basis indexed by `ℕ`. -/
theorem exists_isFockBasis' (hφ : IsDoublingWeight φ μ) :
    ∃ e : ℕ → ℂ → ℂ, IsFockBasis φ μ e := by
  classical
  have hχ := continuous_fockWeight hφ
  set χ := fockWeight φ μ with hχdef
  have := isBergmanMeasure_fockMeasure hχ
  set H := TauCeti.weightedBergmanSpace ℂ ⊤ (fockMeasure χ)
  -- the functions of `F²_φ` as elements of `H`
  have hmem : ∀ f, MemFockSpace φ μ f →
      Differentiable ℂ f ∧ MemLp f 2 (fockMeasure χ) := fun f hf ↦
    (memFock_two_iff hχ).1 ((memFockSpace_iff hφ).1 hf)
  have hinH : ∀ f (hf : MemFockSpace φ μ f), (hmem f hf).2.toLp f ∈ H := fun f hf ↦
    MemFock.toLp_mem_weightedBergmanSpace ((memFockSpace_iff hφ).1 hf) (hmem f hf).2
  have hzero : ∀ g : ℂ → ℂ, Continuous g → g =ᵐ[fockMeasure χ] 0 → g = 0 := fun g hg h ↦
    (Continuous.ae_eq_iff_eq volume hg continuous_const).1
      ((volume_absolutelyContinuous_fockMeasure hχ).ae_eq h)
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩
  have : SFinite (fockMeasure χ) := by
    rw [fockMeasure]
    infer_instance
  have : SecondCountableTopology H := inferInstance
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ H
  have hon : Orthonormal ℂ ((↑) : w → H) := hb ▸ b.orthonormal
  have hcount : Countable w := by
    have hdist : Pairwise fun i j : w ↦ Disjoint (ball (i : H) (1 / 2)) (ball (j : H) (1 / 2)) := by
      intro i j hij
      refine ball_disjoint_ball ?_
      have h1 : ‖(i : H) - (j : H)‖ ^ 2 = 2 := by
        rw [@norm_sub_sq ℂ, hon.1 i, hon.1 j, hon.2 hij, map_zero]
        norm_num
      rw [dist_eq_norm]
      nlinarith [norm_nonneg ((i : H) - (j : H))]
    exact hdist.countable_of_isOpen_disjoint (fun _ ↦ isOpen_ball)
      fun _ ↦ nonempty_ball.2 (by norm_num)
  have hinf : Infinite w := by
    refine not_finite_iff_infinite.1 fun hfin ↦ ?_
    have := Fintype.ofFinite w
    have hfd : FiniteDimensional ℂ H := b.toOrthonormalBasis.toBasis.finiteDimensional_of_finite
    obtain ⟨F, hF, hFc⟩ := exists_linearIndependent_memFockSpace hφ (Module.finrank ℂ H)
    set v : Fin (Module.finrank ℂ H + 1) → H := fun k ↦ ⟨_, hinH _ (hF k)⟩ with hv
    have hli : LinearIndependent ℂ v := by
      refine Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_
      have h1 : ∑ k, c k • (hmem _ (hF k)).2.toLp (F k) = 0 := by
        have h := congrArg H.subtype hc
        simpa only [map_sum, map_smul, map_zero, hv, Submodule.subtype_apply] using h
      have h2 : (fun z ↦ ∑ k, c k * F k z) = 0 := by
        refine hzero _ (continuous_finsetSum _ fun k _ ↦
          continuous_const.mul (hF k).1.continuous) ?_
        have h3 : ∀ᵐ z ∂fockMeasure χ, ∀ k,
            (c k • (hmem _ (hF k)).2.toLp (F k) : Lp ℂ 2 (fockMeasure χ)) z = c k * F k z := by
          refine ae_all_iff.2 fun k ↦ ?_
          filter_upwards [Lp.coeFn_smul (c k) ((hmem _ (hF k)).2.toLp (F k)),
            (hmem _ (hF k)).2.coeFn_toLp] with z h4 h5
          rw [h4, Pi.smul_apply, h5, smul_eq_mul]
        have h6 := Lp.coeFn_finsetSum Finset.univ
          fun k ↦ (c k • (hmem _ (hF k)).2.toLp (F k) : Lp ℂ 2 (fockMeasure χ))
        rw [h1] at h6
        filter_upwards [h3, h6, Lp.coeFn_zero ℂ 2 (fockMeasure χ)] with z h3 h6 h7
        rw [h7, Finset.sum_apply] at h6
        simp only [h3] at h6
        exact h6.symm
      exact congrFun (hFc c fun z ↦ congrFun h2 z) i
    have := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    exact Nat.not_succ_le_self _ this
  obtain ⟨g⟩ : Nonempty (ℕ ≃ w) := nonempty_equiv_of_countable
  set e : ℕ → ℂ → ℂ := fun n ↦ TauCeti.WeightedBergmanSpace.representative (b (g n))
  have hed : ∀ n, Differentiable ℂ (e n) := fun n ↦
    differentiableOn_univ.1 (TauCeti.WeightedBergmanSpace.differentiableOn_representative _)
  have hae : ∀ n, ((b (g n) : H) : Lp ℂ 2 (fockMeasure χ)) =ᵐ[fockMeasure χ] e n := fun n ↦
    TauCeti.WeightedBergmanSpace.coeFn_ae_eq_representative _
  have heL : ∀ n, MemLp (e n) 2 (fockMeasure χ) := fun n ↦ (Lp.memLp _).ae_eq (hae n)
  have heF : ∀ n, MemFockSpace φ μ (e n) := fun n ↦
    (memFockSpace_iff hφ).2 ((memFock_two_iff hχ).2 ⟨hed n, heL n⟩)
  refine ⟨e, heF, fun n m ↦ ?_, fun f hf h0 ↦ ?_⟩
  · have h1 : ∀ k, (heL k).toLp (e k) = ((b (g k) : H) : Lp ℂ 2 (fockMeasure χ)) := fun k ↦
      Lp.ext ((heL k).coeFn_toLp.trans (hae k).symm)
    rw [fockInner_eq_integral hφ, ← hχdef, ← inner_toLp_fockMeasure hχ (heL m) (heL n), h1, h1,
      ← Submodule.coe_inner, orthonormal_iff_ite.1 b.orthonormal]
    simp only [g.injective.eq_iff, eq_comm]
  · have hfL := (hmem f hf).2
    set F : H := ⟨_, hinH f hf⟩ with hF
    have hperp : ∀ i, inner ℂ (b i) F = 0 := by
      intro i
      obtain ⟨n, rfl⟩ := g.surjective i
      have h1 : (heL n).toLp (e n) = ((b (g n) : H) : Lp ℂ 2 (fockMeasure χ)) :=
        Lp.ext ((heL n).coeFn_toLp.trans (hae n).symm)
      rw [Submodule.coe_inner, ← h1, hF, inner_toLp_fockMeasure hχ (heL n) hfL, hχdef,
        ← fockInner_eq_integral hφ]
      exact h0 n
    have hF0 : F = 0 := by
      refine b.repr.injective (lp.ext (funext fun i ↦ ?_))
      rw [b.repr_apply_apply, hperp, map_zero, lp.coeFn_zero, Pi.zero_apply]
    have h2 : hfL.toLp f = 0 := congrArg Subtype.val hF0
    exact hzero f hf.1.continuous
      ((MemLp.toLp_eq_toLp_iff hfL MemLp.zero).1 (h2.trans (MemLp.toLp_zero _).symm))

end RandomZeros
