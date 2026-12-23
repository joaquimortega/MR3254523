/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.Frames
public import RandomZeros.PowerWeights.Basis

/-!
# The weights `|z|^α / 2`

Appendix A of the paper, for `φ = |z|^α / 2`, `α > 0`. The parts are:

* `PowerWeights.Gamma`: inequalities for the Gamma and Mittag-Leffler functions
  (`integral_Ioi_rpow_mul_exp_neg_le`, `rpow_div_Gamma_le`, `tsum_rpow_div_Gamma_le`);
* `PowerWeights.Scaling`: the measure `Δφ`, dilations, and the radius
  (`massRadius_scaled_rpow`);
* `PowerWeights.Norms`: the norms of the monomials (`fockNormSq_pow_bounds`);
* `PowerWeights.Basis`: the monomial orthonormal basis (`isFockBasis_rpow'`);
* this file: the fast `L²` off-diagonal decay of the kernels (`hasFastDecay_rpow'`).

For the decay, the kernel is `K_L(z, w) = ∑ (L^{2/α} z w̄)ⁿ / ‖zⁿ‖²`, and its square integral far
from `z` is a series in the parts of the `‖zⁿ‖²` outside a large disc.

## Implementation notes

SIMPLIFICATION: `|K_L|²` is bounded by Fatou's lemma and orthogonality of the partial sums, so only
an inequality is needed. Each term of the series is at most
`2 D³ e^{-X/4} (e x)^{βn} / Γ(βn + 1)`, `β = 2/α`, `x = L |z|^α`, in both ranges of `n`.
Deviation from the paper: the bound `∑ x^{βn} / Γ(βn + 1) ≤ C e^{2x}` is used instead of the sharper
`C e^x`; the factor `2` is harmless.
-/

open MeasureTheory Metric Set Complex Filter Topology AnalysisToolkit MMO
open WeightedFock
open scoped ENNReal NNReal ComplexConjugate

public section

namespace RandomZeros

variable {α : ℝ} {μ : Measure ℂ}

/-- The bound for one term of the series in the proof of the fast decay: if `D⁻¹ G ≤ N`, `T ≤ N` and
`T ≤ D 2^{b+1} e^{-X/2} G`, then `x^b T / N² ≤ 2 D³ e^{-X/4} (e x)^b / G`. -/
private theorem term_bound {D x X b G N T : ℝ} (hD1 : 1 ≤ D) (hx0 : 0 ≤ x) (hb : 0 ≤ b)
    (hG : 0 < G) (hNl : D⁻¹ * G ≤ N) (hTN : T ≤ N)
    (hTX : T ≤ D * (2 ^ (b + 1) * Real.exp (-X / 2) * G)) :
    x ^ b * (T / N ^ 2) ≤ 2 * D ^ 3 * Real.exp (-X / 4) * ((Real.exp 1 * x) ^ b / G) := by
  have hD0 : 0 < D := one_pos.trans_le hD1
  have hex : (Real.exp 1 * x) ^ (b) = Real.exp (b) * x ^ (b) := by
    rw [Real.mul_rpow (Real.exp_pos _).le hx0, Real.exp_one_rpow]
  have hxp : 0 ≤ x ^ (b) := Real.rpow_nonneg hx0 _
  have hN : 0 < N := lt_of_lt_of_le (mul_pos (inv_pos.2 hD0) hG) hNl
  rw [hex]
  rcases le_or_gt (b) (X / 4) with h | h
  · have h2 : (2 : ℝ) ^ (b + 1) * Real.exp (-X / 2) ≤ 2 * Real.exp (-X / 4) := by
      have h3 : (2 : ℝ) ^ (b) ≤ Real.exp (X / 4) := by
        refine le_trans ?_ (Real.exp_le_exp.2 h)
        rw [← Real.exp_one_rpow]
        exact Real.rpow_le_rpow two_pos.le
          (by linarith [Real.add_one_le_exp (1 : ℝ)]) (by positivity)
      rw [Real.rpow_add two_pos, Real.rpow_one, mul_comm _ (2 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_add]
      ring_nf
    have h4 : T / N ^ 2 ≤ 2 * D ^ 3 * Real.exp (-X / 4) / G := by
      calc T / N ^ 2 ≤ D * (2 * Real.exp (-X / 4) * G) / (D⁻¹ * G) ^ 2 := by
            refine div_le_div₀ (by positivity) (hTX.trans ?_) (by positivity)
              (pow_le_pow_left₀ (by positivity) hNl 2)
            gcongr
        _ = 2 * D ^ 3 * Real.exp (-X / 4) / G := by
            field_simp
    calc x ^ (b) * (T / N ^ 2)
        ≤ x ^ (b) * (2 * D ^ 3 * Real.exp (-X / 4) / G) :=
          mul_le_mul_of_nonneg_left h4 hxp
      _ = 2 * D ^ 3 * Real.exp (-X / 4) * (1 * x ^ (b) / G) := by ring
      _ ≤ 2 * D ^ 3 * Real.exp (-X / 4) * (Real.exp (b) * x ^ (b) / G) := by
          gcongr
          exact Real.one_le_exp (by positivity)
  · have h4 : T / N ^ 2 ≤ D / G := by
      calc T / N ^ 2 ≤ N / N ^ 2 := by gcongr
        _ = 1 / N := by field_simp
        _ ≤ 1 / (D⁻¹ * G) :=
            one_div_le_one_div_of_le (mul_pos (inv_pos.2 hD0) (hG)) hNl
        _ = D / G := by rw [one_div, mul_inv, inv_inv, div_eq_mul_inv]
    have h5 : D ≤ 2 * D ^ 3 := by
      have : D ≤ D ^ 3 := le_self_pow₀ hD1 (by norm_num)
      linarith [pow_pos hD0 3]
    have h6 : 1 ≤ Real.exp (-X / 4) * Real.exp (b) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc x ^ (b) * (T / N ^ 2) ≤ x ^ (b) * (D / G) :=
          mul_le_mul_of_nonneg_left h4 hxp
      _ = D * 1 * (x ^ (b) / G) := by ring
      _ ≤ 2 * D ^ 3 * (Real.exp (-X / 4) * Real.exp (b)) * (x ^ (b) / G) := by
          gcongr
      _ = _ := by ring

/-- `|∑_{n<N} aₙ w̄ⁿ|² v` as a double sum of the functions `wᵐ w̄ⁿ v`. -/
private theorem ofReal_norm_sq_sum_mul_conj_pow (a : ℕ → ℂ) (N : ℕ) (w : ℂ) (v : ℝ) :
    ((‖∑ n ∈ Finset.range N, a n * conj w ^ n‖ ^ 2 * v : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (a n * conj (a m)) * (w ^ m * conj (w ^ n) * (v : ℂ)) := by
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_mul, map_pow, Complex.conj_conj]
  ring

/-- The norm of a power series outside a disc is bounded by the sum of the norms of its terms. -/
private theorem lintegral_norm_tsum_sq_le (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    (hmon : ∀ n : ℕ, MemFockSpace (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n))
    (a : ℕ → ℂ) (ha : ∀ w : ℂ, Summable fun n ↦ a n * conj w ^ n) (Y : ℝ)
    (T : ℕ → ℝ)
    (hT : ∀ n, T n = ∫ z in (ball (0 : ℂ) Y)ᶜ, ‖z‖ ^ (2 * n) * Real.exp (-‖z‖ ^ α)
      ∂sigmaMeasure μ)
    (hsum : Summable fun n ↦ ‖a n‖ ^ 2 * T n) :
    ∫⁻ w in (ball (0 : ℂ) Y)ᶜ,
        ENNReal.ofReal (‖∑' n, a n * conj w ^ n‖ ^ 2 * Real.exp (-‖w‖ ^ α)) ∂sigmaMeasure μ ≤
      ENNReal.ofReal (∑' n, ‖a n‖ ^ 2 * T n) := by
  set S : Set ℂ := (ball (0 : ℂ) Y)ᶜ with hS
  have hSm : MeasurableSet S := measurableSet_ball.compl
  set v : ℂ → ℝ := fun z ↦ Real.exp (-‖z‖ ^ α) with hv
  have hvc : Continuous v := Real.continuous_exp.comp
    (continuous_norm.rpow_const fun _ ↦ Or.inr hα.le).neg
  set G : ℕ → ℂ → ℝ := fun N w ↦ ‖∑ n ∈ Finset.range N, a n * conj w ^ n‖ ^ 2 * v w
  have hGc : ∀ N, Continuous (G N) := fun N ↦ by
    have := hvc
    fun_prop
  have hGlim : ∀ w, Tendsto (fun N ↦ ENNReal.ofReal (G N w)) atTop
      (𝓝 (ENNReal.ofReal (‖∑' n, a n * conj w ^ n‖ ^ 2 * v w))) := fun w ↦
    ENNReal.tendsto_ofReal ((((ha w).hasSum.tendsto_sum_nat).norm.pow 2).mul_const _)
  have hint : ∀ m n : ℕ, Integrable
      (fun z ↦ z ^ m * conj (z ^ n) * (v z : ℂ)) (sigmaMeasure μ) := by
    intro m n
    refine (integrable_fockInner (hmon m) (hmon n)).congr (Eventually.of_forall fun z ↦ ?_)
    simp only [hv]
    congr 3
    ring
  have hGint : ∀ N, ∫ w in S, (G N w : ℂ) ∂sigmaMeasure μ =
      ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2 * T n : ℝ) : ℂ) := by
    intro N
    have e : ∀ w, (G N w : ℂ) = ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
        (a n * conj (a m)) * (w ^ m * conj (w ^ n) * (v w : ℂ)) := fun w ↦
      ofReal_norm_sq_sum_mul_conj_pow a N w (v w)
    simp_rw [e]
    have hi : ∀ n m : ℕ, Integrable (fun w ↦ (a n * conj (a m)) *
        (w ^ m * conj (w ^ n) * (v w : ℂ))) ((sigmaMeasure μ).restrict S) := fun n m ↦
      ((hint m n).const_mul _).restrict
    rw [integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hi n m,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ hi n m, Finset.sum_eq_single n]
    · rw [integral_const_mul, Complex.mul_conj', hT, Complex.ofReal_mul, Complex.ofReal_pow,
        ← integral_complex_ofReal]
      congr 2
      funext w
      rw [Complex.mul_conj', norm_pow]
      simp only [hv, Complex.ofReal_mul, Complex.ofReal_pow]
      rw [← pow_mul, mul_comm n 2]
    · intro m _ hmn
      rw [integral_const_mul, setIntegral_monomial_eq_zero hα hφ hSm
        (fun u z hu ↦ by simp only [hS, mem_compl_iff, mem_ball_zero_iff, norm_mul, hu, one_mul])
        hmn, mul_zero]
    · exact fun h ↦ absurd hn h
  have hGi : ∀ N, IntegrableOn (G N) S (sigmaMeasure μ) := by
    intro N
    have hi : Integrable (fun w ↦ (G N w : ℂ)) (sigmaMeasure μ) := by
      have e : (fun w ↦ (G N w : ℂ)) = fun w ↦ ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (a n * conj (a m)) * (w ^ m * conj (w ^ n) * (v w : ℂ)) :=
        funext fun w ↦ ofReal_norm_sq_sum_mul_conj_pow a N w (v w)
      rw [e]
      exact integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
        (hint m n).const_mul _
    exact hi.re.integrableOn
  have hT0 : ∀ n, 0 ≤ ‖a n‖ ^ 2 * T n := fun n ↦ by
    rw [hT]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ by positivity)
  have hG0 : ∀ N w, 0 ≤ G N w := fun N w ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  have hGle : ∀ N, ∫⁻ w in S, ENNReal.ofReal (G N w) ∂sigmaMeasure μ ≤
      ENNReal.ofReal (∑' n, ‖a n‖ ^ 2 * T n) := by
    intro N
    rw [← ofReal_integral_eq_lintegral_ofReal (hGi N) (Eventually.of_forall (hG0 N))]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hGint N
    rw [integral_complex_ofReal, Complex.ofReal_inj] at h
    rw [h]
    exact hsum.sum_le_tsum _ fun n _ ↦ hT0 n
  calc ∫⁻ w in S, ENNReal.ofReal (‖∑' n, a n * conj w ^ n‖ ^ 2 * v w) ∂sigmaMeasure μ
      = ∫⁻ w in S, liminf (fun N ↦ ENNReal.ofReal (G N w)) atTop ∂sigmaMeasure μ :=
        lintegral_congr fun w ↦ (hGlim w).liminf_eq.symm
    _ ≤ liminf (fun N ↦ ∫⁻ w in S, ENNReal.ofReal (G N w) ∂sigmaMeasure μ) atTop :=
        lintegral_liminf_le fun N ↦ (hGc N).measurable.ennreal_ofReal
    _ ≤ ENNReal.ofReal (∑' n, ‖a n‖ ^ 2 * T n) :=
        liminf_le_of_frequently_le' (Frequently.of_forall hGle)

/-- The series `∑ (t w̄)ⁿ / Nₙ` converges if `Nₙ ≥ D⁻¹ Γ(βn + 1)`. -/
private theorem summable_pow_div_mul_conj_pow {β D : ℝ} (hβ : 0 < β) (hD : 0 < D) {N : ℕ → ℝ}
    (hN : ∀ n : ℕ, D⁻¹ * Real.Gamma (β * n + 1) ≤ N n) (t w : ℂ) :
    Summable fun n ↦ t ^ n / (N n : ℂ) * conj w ^ n := by
  obtain ⟨M, _, hM⟩ := tsum_rpow_div_Gamma_le hβ
  have hΓ : ∀ n : ℕ, 0 < Real.Gamma (β * n + 1) := fun n ↦
    Real.Gamma_pos_of_pos (by positivity)
  set q : ℝ := ‖t‖ * ‖w‖ with hq
  have hq0 : 0 ≤ q := by positivity
  refine Summable.of_norm_bounded
    ((hM _ (Real.rpow_nonneg hq0 β⁻¹)).1.mul_left D) fun n ↦ ?_
  have hNn : 0 < N n := lt_of_lt_of_le (mul_pos (inv_pos.2 hD) (hΓ n)) (hN n)
  rw [← Real.rpow_mul hq0, inv_mul_cancel_left₀ hβ.ne', Real.rpow_natCast, norm_mul, norm_div,
    norm_pow, norm_pow, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hNn.le,
    div_mul_eq_mul_div, ← mul_pow, ← hq]
  calc q ^ n / N n ≤ q ^ n / (D⁻¹ * Real.Gamma (β * n + 1)) :=
        div_le_div_of_nonneg_left (pow_nonneg hq0 _) (mul_pos (inv_pos.2 hD) (hΓ n)) (hN n)
    _ = D * (q ^ n / Real.Gamma (β * n + 1)) := by rw [div_mul_eq_div_div, div_inv_eq_mul]; ring

/-- The series of the fast decay: for `X = L R^α` large with respect to `x = ‖t‖^α`, the sum of
`|tⁿ / ‖zⁿ‖²|²` times the part of `‖zⁿ‖²` outside the disc of radius `Y`, `Y^α = X`, is at most
a constant times `e^{-X/4 + 2 e x}`. -/
private theorem exists_tsum_tail_le (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) :
    ∃ E : ℝ, 0 < E ∧ ∀ (t : ℂ) (Y : ℝ), 1 ≤ Y →
      let a : ℕ → ℂ := fun n ↦ t ^ n / (fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) : ℂ)
      let T : ℕ → ℝ := fun n ↦ ∫ w in (ball (0 : ℂ) Y)ᶜ, ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α)
        ∂sigmaMeasure μ
      (∀ w : ℂ, Summable fun n ↦ a n * conj w ^ n) ∧ (Summable fun n ↦ ‖a n‖ ^ 2 * T n) ∧
        ∑' n, ‖a n‖ ^ 2 * T n ≤ E * Real.exp (-(Y ^ α) / 4 + 2 * (Real.exp 1 * ‖t‖ ^ α)) := by
  obtain ⟨D, hD1, hD⟩ := fockNormSq_pow_bounds hα hφ
  set β : ℝ := 2 / α with hβdef
  have hβ : 0 < β := by positivity
  obtain ⟨M, hM0, hM⟩ := tsum_rpow_div_Gamma_le hβ
  have hD0 : 0 < D := one_pos.trans_le hD1
  refine ⟨2 * D ^ 3 * M, by positivity, fun t Y hY1 ↦ ?_⟩
  intro a T
  set N : ℕ → ℝ := fun n ↦ fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)
  have eβ : ∀ n : ℕ, 2 * (n : ℝ) / α = β * n := fun n ↦ by ring
  set Γ : ℕ → ℝ := fun n ↦ Real.Gamma (β * n + 1)
  have hΓ : ∀ n : ℕ, 0 < Γ n := fun n ↦ Real.Gamma_pos_of_pos (by positivity)
  have hNl : ∀ n, D⁻¹ * Γ n ≤ N n := fun n ↦ by
    have := (hD n).2.1
    rwa [eβ] at this
  have hN : ∀ n, 0 < N n := fun n ↦ lt_of_lt_of_le (mul_pos (inv_pos.2 hD0) (hΓ n)) (hNl n)
  set x : ℝ := ‖t‖ ^ α with hx
  have hx0 : 0 ≤ x := by positivity
  set X : ℝ := Y ^ α
  have hT0 : ∀ n, 0 ≤ T n := fun n ↦ integral_nonneg fun _ ↦ by positivity
  have hTN : ∀ n, T n ≤ N n := fun n ↦ setIntegral_norm_pow_le_fockNormSq (hD n).1 _
  have hTX : ∀ n, T n ≤ D * (2 ^ (β * n + 1) * Real.exp (-X / 2) * Γ n) := by
    intro n
    have h1 := (hD n).2.2.2 Y hY1
    simp_rw [norm_pow_sq_mul_exp_rpow, eβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left
      (integral_Ioi_rpow_mul_exp_neg_le (by positivity) (by positivity)) hD0.le)
  have hterm : ∀ n, ‖a n‖ ^ 2 * T n ≤
      2 * D ^ 3 * Real.exp (-X / 4) * ((Real.exp 1 * x) ^ (β * n) / Γ n) := by
    intro n
    have htn : (‖t‖ ^ n) ^ 2 = x ^ (β * n) := by
      have e1 : α * (β * n) = ((n * 2 : ℕ) : ℝ) := by
        rw [hβdef, ← mul_assoc, mul_div_cancel₀ _ hα.ne']
        push_cast
        ring
      rw [hx, ← Real.rpow_mul (norm_nonneg _), e1, Real.rpow_natCast, pow_mul]
    have han : ‖a n‖ ^ 2 * T n = x ^ (β * n) * (T n / N n ^ 2) := by
      have : ‖a n‖ = ‖t‖ ^ n / N n := by
        simp only [a, norm_div, norm_pow, Complex.norm_real]
        rw [Real.norm_of_nonneg (hN n).le]
      rw [this, div_pow, htn]
      ring
    rw [han]
    exact term_bound hD1 hx0 (by positivity) (hΓ n) (hNl n) (hTN n) (hTX n)
  obtain ⟨hs, hsle⟩ := hM (Real.exp 1 * x) (by positivity)
  have hmaj := hs.mul_left (2 * D ^ 3 * Real.exp (-X / 4))
  have hsum : Summable fun n ↦ ‖a n‖ ^ 2 * T n :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (sq_nonneg _) (hT0 n)) hterm hmaj
  refine ⟨summable_pow_div_mul_conj_pow hβ hD0 hNl t, hsum, ?_⟩
  refine (hsum.tsum_le_tsum hterm hmaj).trans ?_
  rw [tsum_mul_left, Real.exp_add]
  refine (mul_le_mul_of_nonneg_left hsle (by positivity)).trans_eq ?_
  ring

/-- The kernel of `F²_{Lφ}` is `K_L(z, w) = ∑ (L^{1/α} z · \overline{L^{1/α} w})ⁿ / ‖zⁿ‖²`, with
the norms of the monomials taken for `L = 1`. -/
private theorem kernel_eq_tsum_rpow (hα : 0 < α)
    (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ) {L : ℝ} (hL : 0 < L) {K : ℂ → ℂ → ℂ}
    (hK : IsFockKernel (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ) K) (z ζ : ℂ) :
    K z ζ = ∑' n, (((L ^ α⁻¹ : ℝ) : ℂ) * z) ^ n /
      (fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) : ℂ) *
        conj (((L ^ α⁻¹ : ℝ) : ℂ) * ζ) ^ n := by
  rw [← IsFockBasis.covKernel_eq (hφ.const_mul hL) (isFockBasis_rpow_sqrt_fockNormSq hα hφ hL) hK,
    covKernel]
  refine tsum_congr fun n ↦ ?_
  have hN : ((√(fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)) : ℝ) : ℂ) *
      ((√(fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n)) : ℝ) : ℂ) =
      (fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (fockNormSq_nonneg _ _ _)]
  simp only [map_div₀, map_pow, Complex.conj_ofReal]
  rw [← hN]
  ring

/-- The kernels of the weights `L |z|^α / 2` have fast `L²` off-diagonal decay. -/
theorem hasFastDecay_rpow' (hα : 0 < α) (hφ : IsDoublingWeight (fun z ↦ ‖z‖ ^ α / 2) μ)
    {K : ℝ → ℂ → ℂ → ℂ}
    (hK : ∀ L, 0 < L → IsFockKernel (fun z ↦ L * (‖z‖ ^ α / 2)) (scaled L μ) (K L)) :
    HasFastDecay (fun z ↦ ‖z‖ ^ α / 2) μ K := by
  intro C r hC hr z₀
  obtain ⟨Cd, _, hd, _, _⟩ := exists_massRadius_bounds_rpow hα hφ
  obtain ⟨E, hE0, hE⟩ := exists_tsum_tail_le hα hφ
  obtain ⟨_, _, hD⟩ := fockNormSq_pow_bounds hα hφ
  have hmon := fun n ↦ (hD n).1
  set r₀ : ℝ := ‖z₀‖ + r * massRadius μ z₀
  have hρ0 : 0 < massRadius μ z₀ := hd.massRadius_pos z₀
  have : 0 ≤ r₀ := by positivity
  set A : ℝ := 4 * (C + 1 + 2 * Real.exp 1 * r₀ ^ α) with hA
  have hA0 : 0 ≤ A := by positivity
  set R' : ℝ := max 1 (A ^ α⁻¹)
  have hR'1 : 1 ≤ R' := le_max_left _ _
  have hR'0 : 0 < R' := one_pos.trans_le hR'1
  have hR'α : A ≤ R' ^ α := by
    calc A = (A ^ α⁻¹) ^ α := by
          rw [← Real.rpow_mul hA0, inv_mul_cancel₀ hα.ne', Real.rpow_one]
      _ ≤ R' ^ α := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) (le_max_right _ _) hα.le
  refine ⟨(‖z₀‖ + R') / massRadius μ z₀, max 1 (Real.log E), by positivity,
    lt_of_lt_of_le one_pos (le_max_left _ _), fun L hL z hz ↦ ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  set l : ℝ := L ^ α⁻¹ with hl
  have hl0 : 0 < l := Real.rpow_pos_of_pos hL0 _
  have hlc : ‖(l : ℂ)‖ = L ^ α⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg hl0.le]
  have hpow : ∀ q : ℝ, 0 ≤ q → (l * q) ^ α = L * q ^ α := fun q hq ↦ by
    rw [Real.mul_rpow hl0.le hq, hl, ← Real.rpow_mul hL0.le, inv_mul_cancel₀ hα.ne',
      Real.rpow_one]
  set Y : ℝ := l * R' with hY
  have hY1 : 1 ≤ Y := one_le_mul_of_one_le_of_one_le
    (Real.one_le_rpow hL1 (inv_nonneg.2 hα.le)) hR'1
  set t : ℂ := (l : ℂ) * z with ht
  obtain ⟨hasum, hsum, htsum⟩ := hE t Y hY1
  set a : ℕ → ℂ := fun n ↦ t ^ n / (fockNormSq (fun z ↦ ‖z‖ ^ α / 2) μ (fun z ↦ z ^ n) : ℂ)
  set T : ℕ → ℝ := fun n ↦ ∫ w in (ball (0 : ℂ) Y)ᶜ, ‖w‖ ^ (2 * n) * Real.exp (-‖w‖ ^ α)
    ∂sigmaMeasure μ
  have htot : ∑' n, ‖a n‖ ^ 2 * T n ≤ Real.exp (-(C * L)) := by
    have hzr : ‖z‖ ≤ r₀ := by
      have h2 : ‖z - z₀‖ < r * massRadius μ z₀ := by
        rw [← dist_eq_norm]; exact hz
      have := norm_le_norm_add_norm_sub' z z₀
      linarith
    have htα : ‖t‖ ^ α ≤ L * r₀ ^ α := by
      rw [ht, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl0.le, hpow _ (norm_nonneg _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hzr hα.le) hL0.le
    have hYA : L * A ≤ Y ^ α := by
      rw [hY, hpow _ hR'0.le]
      exact mul_le_mul_of_nonneg_left hR'α hL0.le
    have hexpo : -(Y ^ α) / 4 + 2 * (Real.exp 1 * ‖t‖ ^ α) ≤ -(C * L) - L := by
      have := mul_le_mul_of_nonneg_left htα (Real.exp_pos 1).le
      rw [hA] at hYA
      nlinarith
    have hEL : E ≤ Real.exp L := by
      rw [← Real.log_le_iff_le_exp hE0]
      exact (le_max_right _ _).trans hL
    refine htsum.trans ?_
    calc E * Real.exp (-(Y ^ α) / 4 + 2 * (Real.exp 1 * ‖t‖ ^ α))
        ≤ Real.exp L * Real.exp (-(C * L) - L) :=
          mul_le_mul hEL (Real.exp_le_exp.2 hexpo) (Real.exp_pos _).le (Real.exp_pos _).le
      _ = Real.exp (-(C * L)) := by rw [← Real.exp_add]; ring_nf
  have hker : ∀ ζ : ℂ, K L z ζ = ∑' n, a n * conj ((l : ℂ) * ζ) ^ n :=
    kernel_eq_tsum_rpow hα hφ hL0 (hK L hL0) z
  set G : ℂ → ℝ≥0∞ := fun w ↦
    ENNReal.ofReal (‖∑' n, a n * conj w ^ n‖ ^ 2 * Real.exp (-‖w‖ ^ α)) with hG
  have hsub : ∀ ζ ∈ (rhoBall μ z₀ ((‖z₀‖ + R') / massRadius μ z₀))ᶜ,
      (l : ℂ) * ζ ∈ (ball (0 : ℂ) Y)ᶜ := by
    intro ζ hζ
    rw [mem_compl_iff, rhoBall, div_mul_cancel₀ _ hρ0.ne', mem_ball, not_lt,
      dist_eq_norm] at hζ
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_mul, hlc, ← hl, hY]
    refine mul_le_mul_of_nonneg_left ?_ hl0.le
    have := norm_sub_le ζ z₀
    linarith
  have hwt := mul_rpow_weight_eq hα hL0 hlc
  have hmp := measurePreserving_mul hα hφ hL0 hlc
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl0.ne'
  have hemb : MeasurableEmbedding fun ζ : ℂ ↦ (l : ℂ) * ζ :=
    (Homeomorph.mulLeft₀ (l : ℂ) hlC).measurableEmbedding
  have hint : ∫⁻ ζ in (rhoBall μ z₀ ((‖z₀‖ + R') / massRadius μ z₀))ᶜ,
      ENNReal.ofReal (‖K L z ζ‖ ^ 2 * Real.exp (-2 * (L * (‖ζ‖ ^ α / 2))))
        ∂sigmaMeasure (scaled L μ) ≤ ENNReal.ofReal (Real.exp (-(C * L))) := by
    have e : ∀ ζ, ENNReal.ofReal (‖K L z ζ‖ ^ 2 * Real.exp (-2 * (L * (‖ζ‖ ^ α / 2)))) =
        G ((l : ℂ) * ζ) := by
      intro ζ
      rw [hker, hG, hwt ζ]
      congr 3
      ring
    simp_rw [e]
    refine (lintegral_mono_set (show (rhoBall μ z₀ ((‖z₀‖ + R') / massRadius μ z₀))ᶜ ⊆
      (fun ζ : ℂ ↦ (l : ℂ) * ζ) ⁻¹' (ball (0 : ℂ) Y)ᶜ from hsub)).trans ?_
    rw [hmp.setLIntegral_comp_preimage_emb hemb]
    exact (lintegral_norm_tsum_sq_le hα hφ hmon a hasum Y T (fun _ ↦ rfl) hsum).trans
      (ENNReal.ofReal_le_ofReal htot)
  have hpre : ENNReal.ofReal (Real.exp (-2 * (L * (‖z‖ ^ α / 2)))) ≤ 1 := by
    rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff, neg_mul, neg_nonpos]
    positivity
  exact (mul_le_mul' hpre hint).trans_eq (one_mul _)

end RandomZeros
