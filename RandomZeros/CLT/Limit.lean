/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT.CharFun
public import RandomZeros.CLT.Positivity

/-!
# Lemmas for the limit theorem

The variance of a linear statistic of a Gaussian family, the lower bound of the variance of
`∫ log |F| Θ dν`, and the integration of the differential equation of the characteristic function.
-/

open MeasureTheory ProbabilityTheory Complex Filter Topology
open TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

public section

namespace RandomZeros

/-- Cauchy–Schwarz for two square integrable functions. -/
theorem abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have i1 : Integrable (fun x ↦ f x * g x) μ := hf.integrable_mul hg
  have h : ∀ t : ℝ, 0 ≤ (∫ x, f x ^ 2 ∂μ) * (t * t) +
      2 * (∫ x, f x * g x ∂μ) * t + ∫ x, g x ^ 2 ∂μ := by
    intro t
    have h0 : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have e : ∀ x, (t * f x + g x) ^ 2 = t * t * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 :=
      fun x ↦ by ring
    have i2 : Integrable (fun x ↦ t * t * f x ^ 2 + 2 * t * (f x * g x)) μ :=
      (hf.integrable_sq.const_mul _).add (i1.const_mul _)
    simp_rw [e] at h0
    rw [integral_add i2 hg.integrable_sq,
      integral_add (hf.integrable_sq.const_mul _) (i1.const_mul _), integral_const_mul,
      integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero h
  rw [discrim] at hd
  have hA : 0 ≤ ∫ x, f x ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [← Real.sqrt_mul hA]
  exact Real.abs_le_sqrt (by nlinarith)

/-- Integration of the differential inequality `ψ' + x ψ = O(a |x| + b x²)`, `ψ 0 = 1`. -/
theorem norm_sub_exp_neg_sq_le {ψ : ℝ → ℂ} (hψ : Differentiable ℝ ψ) (h0 : ψ 0 = 1)
    {C a b : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : ∀ x : ℝ, ‖deriv ψ x + x * ψ x‖ ≤ C * (|x| * a + x ^ 2 * b)) (x : ℝ) :
    ‖ψ x - Complex.exp (-(x : ℂ) ^ 2 / 2)‖ ≤ C * (|x| * a + x ^ 2 * b) * |x| := by
  set f : ℝ → ℂ := fun y ↦ ψ y * Complex.exp ((y : ℂ) ^ 2 / 2) with hf
  have hfd : ∀ y : ℝ, HasDerivAt f
      ((deriv ψ y + y * ψ y) * Complex.exp ((y : ℂ) ^ 2 / 2)) y := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ 2 / 2) (y : ℂ) y := by
      refine (((hasDerivAt_id y).ofReal_comp.pow 2).div_const 2).congr_deriv ?_
      simp
    refine ((hψ y).hasDerivAt.mul h1.cexp).congr_deriv ?_
    ring
  have hexp : ∀ y : ℝ, ‖Complex.exp ((y : ℂ) ^ 2 / 2)‖ = Real.exp (y ^ 2 / 2) := fun y ↦ by
    rw [show (y : ℂ) ^ 2 / 2 = ((y ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_exp_ofReal]
  have hmv := (convex_closedBall (0 : ℝ) |x|).norm_image_sub_le_of_norm_deriv_le (f := f)
    (C := C * (|x| * a + x ^ 2 * b) * Real.exp (x ^ 2 / 2))
    (fun y _ ↦ (hfd y).differentiableAt) (fun y hy ↦ ?_) (x := 0) (y := x)
    (by simp) (by simp [Real.norm_eq_abs])
  swap
  · have hy' : |y| ≤ |x| := by simpa using hy
    have hy2 : y ^ 2 ≤ x ^ 2 := sq_le_sq.2 hy'
    rw [(hfd y).deriv, norm_mul, hexp]
    refine mul_le_mul ((hd y).trans ?_) (Real.exp_le_exp.2 (by linarith))
      (Real.exp_pos _).le (by positivity)
    gcongr
  have e : ψ x - Complex.exp (-(x : ℂ) ^ 2 / 2) =
      (f x - f 0) * Complex.exp (-(x : ℂ) ^ 2 / 2) := by
    have h1 : Complex.exp ((x : ℂ) ^ 2 / 2) * Complex.exp (-(x : ℂ) ^ 2 / 2) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]
      congr 1
      ring
    have h2 : f 0 = 1 := by simp [hf, h0]
    rw [h2, sub_mul, one_mul]
    simp only [hf]
    rw [mul_assoc, h1, mul_one]
  have hexp' : ‖Complex.exp (-(x : ℂ) ^ 2 / 2)‖ = Real.exp (-(x ^ 2 / 2)) := by
    rw [show -(x : ℂ) ^ 2 / 2 = ((-(x ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring]
    rw [Complex.norm_exp_ofReal]
  rw [e, norm_mul, hexp']
  rw [sub_zero, Real.norm_eq_abs] at hmv
  refine (mul_le_mul_of_nonneg_right hmv (Real.exp_pos _).le).trans_eq ?_
  have h1 : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination (C * (|x| * a + x ^ 2 * b) * |x|) * h1

/-- The characteristic functions of two close variables are close. -/
theorem norm_charFun_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXY : Integrable (fun ω ↦ X ω - Y ω) P) (x : ℝ) :
    ‖charFun (P.map X) x - charFun (P.map Y) x‖ ≤ |x| * ∫ ω, |X ω - Y ω| ∂P := by
  have h : ∀ Z : Ω → ℝ, Measurable Z →
      charFun (P.map Z) x = ∫ ω, Complex.exp ((x * Z ω : ℝ) * I) ∂P := fun Z hZ ↦ by
    rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]
    simp
  have hi : ∀ Z : Ω → ℝ, Measurable Z →
      Integrable (fun ω ↦ Complex.exp ((x * Z ω : ℝ) * I)) P := fun Z hZ ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun ω ↦ (norm_exp_ofReal_mul_I _).le)
  rw [h X hX, h Y hY, ← integral_sub (hi X hX) (hi Y hY), ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hXY.abs.const_mul _) (ae_of_all _ fun ω ↦ ?_)
  have e : Complex.exp ((x * X ω : ℝ) * I) - Complex.exp ((x * Y ω : ℝ) * I) =
      Complex.exp ((x * Y ω : ℝ) * I) *
        (Complex.exp (I * ((x * (X ω - Y ω) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x * (X ω - Y ω))).trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul]

/-- The quantitative comparison of two centred variables close in `L²`. -/
theorem norm_charFun_normalized_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y W : Ω → ℝ} (hY : Measurable Y) (hW : Measurable W)
    (hY2 : MemLp Y 2 P) (hW2 : MemLp W 2 P) {σ τ β : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hσ2 : ∫ ω, Y ω ^ 2 ∂P = σ ^ 2) (hτ2 : ∫ ω, W ω ^ 2 ∂P = τ ^ 2)
    (hd : ∫ ω, (Y ω - W ω) ^ 2 ∂P ≤ (β * σ) ^ 2) (hβ : 0 ≤ β) (x : ℝ) :
    ‖charFun (P.map fun ω ↦ Y ω / σ) x - charFun (P.map fun ω ↦ W ω / τ) x‖ ≤
      |x| * (2 * β) := by
  set D : Ω → ℝ := fun ω ↦ Y ω - W ω with hD
  have hD2 : MemLp D 2 P := hY2.sub hW2
  set d := √(∫ ω, D ω ^ 2 ∂P) with hd'
  have hd0 : 0 ≤ d := Real.sqrt_nonneg _
  have hdsq : d ^ 2 = ∫ ω, D ω ^ 2 ∂P := Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hdβ : d ≤ β * σ := (sq_le_sq₀ hd0 (by positivity)).1 (hdsq ▸ hd)
  -- the two standard deviations are close
  have hcs := abs_integral_mul_le_sqrt hW2 hD2
  rw [hτ2, Real.sqrt_sq hτ.le, ← hd'] at hcs
  have hexp : σ ^ 2 = τ ^ 2 + 2 * (∫ ω, W ω * D ω ∂P) + d ^ 2 := by
    have i1 : Integrable (fun ω ↦ W ω * D ω) P := hW2.integrable_mul hD2
    have i2 : Integrable (fun ω ↦ W ω ^ 2 + 2 * (W ω * D ω)) P :=
      hW2.integrable_sq.add (i1.const_mul 2)
    have e : ∀ ω, Y ω ^ 2 = W ω ^ 2 + 2 * (W ω * D ω) + D ω ^ 2 := fun ω ↦ by
      simp only [hD]
      ring
    rw [← hσ2, ← hτ2, hdsq]
    simp_rw [e]
    rw [integral_add i2 hD2.integrable_sq, integral_add hW2.integrable_sq (i1.const_mul 2),
      integral_const_mul]
  have hst : |τ - σ| ≤ d := by
    rw [abs_le] at hcs ⊢
    have h1 : σ ^ 2 ≤ (τ + d) ^ 2 := by nlinarith [hcs.2]
    have h2 : (τ - d) ^ 2 ≤ σ ^ 2 := by nlinarith [hcs.1]
    have h3 := (sq_le_sq₀ hσ.le (by positivity)).1 h1
    have h4 := abs_le_of_sq_le_sq h2 hσ.le
    rw [abs_le] at h4
    constructor <;> linarith [h4.2]
  have habs : ∀ (V : Ω → ℝ), MemLp V 2 P → ∫ ω, |V ω| ∂P ≤ √(∫ ω, V ω ^ 2 ∂P) := by
    intro V hV
    have h := abs_integral_mul_le_sqrt hV.abs (memLp_const (μ := P) (p := 2) (1 : ℝ))
    simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul,
      Real.sqrt_one, Pi.abs_apply, sq_abs] at h
    exact (le_abs_self _).trans h
  have hED : ∫ ω, |D ω| ∂P ≤ d := habs D hD2
  have hEW : ∫ ω, |W ω| ∂P ≤ τ := by
    have := habs W hW2
    rwa [hτ2, Real.sqrt_sq hτ.le] at this
  have iY : Integrable (fun ω ↦ Y ω / σ) P := (hY2.integrable one_le_two).div_const _
  have iW : Integrable (fun ω ↦ W ω / τ) P := (hW2.integrable one_le_two).div_const _
  have iD : Integrable D P := hD2.integrable one_le_two
  have iYW : Integrable (fun ω ↦ Y ω / σ - W ω / τ) P := iY.sub iW
  refine (norm_charFun_sub_le (hY.div_const σ) (hW.div_const τ) iYW x).trans
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  have hpt : ∀ ω, |Y ω / σ - W ω / τ| ≤ |D ω| / σ + |W ω| * (d / (σ * τ)) := by
    intro ω
    have e : Y ω / σ - W ω / τ = D ω / σ + W ω * ((τ - σ) / (σ * τ)) := by
      simp only [hD]
      field_simp
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_mul, abs_div (τ - σ), abs_of_pos hσ, abs_of_pos (mul_pos hσ hτ)]
    gcongr
  have i1 : Integrable (fun ω ↦ |D ω| / σ) P := iD.abs.div_const _
  have i2 : Integrable (fun ω ↦ |W ω| * (d / (σ * τ))) P :=
    (hW2.integrable one_le_two).abs.mul_const _
  have i12 : Integrable (fun ω ↦ |D ω| / σ + |W ω| * (d / (σ * τ))) P := i1.add i2
  refine (integral_mono iYW.abs i12 hpt).trans ?_
  rw [integral_add i1 i2, integral_div, integral_mul_const]
  have h1 : (∫ ω, |D ω| ∂P) / σ ≤ β :=
    (div_le_iff₀ hσ).2 (hED.trans hdβ)
  have h2 : (∫ ω, |W ω| ∂P) * (d / (σ * τ)) ≤ β := by
    refine (mul_le_mul_of_nonneg_right hEW (by positivity)).trans ?_
    have : τ * (d / (σ * τ)) = d / σ := by
      field_simp
    rw [this]
    exact (div_le_iff₀ hσ).2 hdβ
  linarith

/-- If `Y` and `W` are close in `L²`, the standard deviation of `W` is at least half that of
`Y`. -/
theorem half_le_of_integral_sq_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y W : Ω → ℝ} (hY : MemLp Y 2 P) (hW : MemLp W 2 P) {σ τ β : ℝ} (hσ : 0 < σ)
    (hτ : 0 ≤ τ) (hσ2 : ∫ ω, Y ω ^ 2 ∂P = σ ^ 2) (hτ2 : ∫ ω, W ω ^ 2 ∂P = τ ^ 2)
    (hd : ∫ ω, (Y ω - W ω) ^ 2 ∂P ≤ (β * σ) ^ 2) (hβ : 0 ≤ β) (hβ2 : β ≤ 1 / 2) :
    σ / 2 ≤ τ := by
  have hDY : MemLp (fun ω ↦ Y ω - W ω) 2 P := hY.sub hW
  have hcs := abs_integral_mul_le_sqrt hY hDY
  rw [hσ2, Real.sqrt_sq hσ.le] at hcs
  have h1 : √(∫ ω, (Y ω - W ω) ^ 2 ∂P) ≤ β * σ :=
    (Real.sqrt_le_left (by positivity)).2 hd
  have h2 : |∫ ω, Y ω * (Y ω - W ω) ∂P| ≤ σ * (σ / 2) := by
    refine hcs.trans (mul_le_mul_of_nonneg_left (h1.trans ?_) hσ.le)
    have := mul_le_mul_of_nonneg_right hβ2 hσ.le
    linarith
  have h3 := abs_integral_mul_le_sqrt hY hW
  rw [hσ2, hτ2, Real.sqrt_sq hσ.le, Real.sqrt_sq hτ] at h3
  have h4 : ∫ ω, Y ω * W ω ∂P = σ ^ 2 - ∫ ω, Y ω * (Y ω - W ω) ∂P := by
    have i1 : Integrable (fun ω ↦ Y ω * (Y ω - W ω)) P := hY.integrable_mul hDY
    rw [← hσ2, ← integral_sub hY.integrable_sq i1]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    ring
  have h5 : σ * (σ / 2) ≤ σ * τ := by
    have := (le_abs_self _).trans h3
    have := (le_abs_self _).trans h2
    nlinarith
  exact le_of_mul_le_mul_left h5 hσ

section Statistic

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν] {Θ : T → ℝ}
  (hΘ : Measurable Θ) {M : ℝ} (hΘM : ∀ t, |Θ t| ≤ M)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → T → ℂ}
  (hF : Measurable (Function.uncurry F)) {Ξ : T → T → ℂ} (hΞ : ∀ t, Ξ t t = 1)
  (hlaw : ∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
    (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P)

include hΘ hΘM hF hΞ hlaw in
/-- The variance of a linear statistic `∫ r(F t) Θ(t) dν(t)`. -/
theorem variance_statistic {r : ℂ → ℝ} (hrm : Measurable r)
    (hr : MemLp r 2 stdComplexGaussian) :
    MemLp (fun ω ↦ ∫ t, r (F ω t) * Θ t ∂ν) 2 P ∧
      Integrable (fun z : T × T ↦
        Θ z.1 * Θ z.2 * covariance (fun ω ↦ r (F ω z.1)) (fun ω ↦ r (F ω z.2)) P) (ν.prod ν) ∧
      variance (fun ω ↦ ∫ t, r (F ω t) * Θ t ∂ν) P = ∫ z : T × T,
        Θ z.1 * Θ z.2 * covariance (fun ω ↦ r (F ω z.1)) (fun ω ↦ r (F ω z.2)) P
          ∂(ν.prod ν) := by
  set G : Ω → T → ℝ := fun ω t ↦ r (F ω t) * Θ t
  have hGm : Measurable (Function.uncurry G) := (hrm.comp hF).mul (hΘ.comp measurable_snd)
  set D : T → Ω → ℝ := fun t ω ↦ M ^ 2 * r (F ω t) ^ 2
  have hlaw1 := hasLaw_apply_stdComplexGaussian hΞ hlaw
  have hrF : ∀ t, MemLp (fun ω ↦ r (F ω t)) 2 P := fun t ↦
    hr.comp_measurePreserving ⟨(hF.comp (measurable_id.prodMk measurable_const)),
      (hlaw1 t).map_eq⟩
  have hDi : ∀ t, Integrable (D t) P := fun t ↦ (hrF t).integrable_sq.const_mul _
  set m := ∫ w, r w ^ 2 ∂stdComplexGaussian
  have hDv : ∀ t, ∫ ω, D t ω ∂P = M ^ 2 * m := fun t ↦ by
    simp only [D]
    rw [integral_const_mul]
    congr 1
    exact (hlaw1 t).integral_comp (f := fun w ↦ r w ^ 2)
      (hrm.pow_const 2).aestronglyMeasurable
  have hGsq : ∀ ω t, G ω t ^ 2 ≤ D t ω := by
    intro ω t
    have h1 : Θ t ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.1 (hΘM t)).1 (abs_le.1 (hΘM t)).2
    simp only [G, D, mul_pow]
    rw [mul_comm (M ^ 2)]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have hGp : ∀ t, MemLp (fun ω ↦ G ω t) 2 P := fun t ↦ (hrF t).mul_const (Θ t)
  have hGi : Integrable (Function.uncurry G) (P.prod ν) := by
    refine integrable_prod_of_uniform hGm.aestronglyMeasurable
      (g := fun t ω ↦ 1 + D t ω) (fun t ↦ (integrable_const 1).add (hDi t))
      (B := 1 + M ^ 2 * m) (fun t ↦ ?_) fun t ↦ ae_of_all _ fun ω ↦ ?_
    · rw [integral_add (integrable_const 1) (hDi t), hDv]
      simp
    · have h1 := hGsq ω t
      change |G ω t| ≤ 1 + D t ω
      nlinarith [sq_abs (G ω t), sq_nonneg (|G ω t| - 1), abs_nonneg (G ω t)]
  set H : Ω → T × T → ℝ := fun ω z ↦ G ω z.1 * G ω z.2
  have hHm : Measurable (Function.uncurry H) := by
    have h1 : Measurable fun q : Ω × (T × T) ↦ (q.1, q.2.1) := by fun_prop
    have h2 : Measurable fun q : Ω × (T × T) ↦ (q.1, q.2.2) := by fun_prop
    exact (hGm.comp h1).mul (hGm.comp h2)
  have hHi : Integrable (Function.uncurry H) (P.prod (ν.prod ν)) := by
    refine integrable_prod_of_uniform hHm.aestronglyMeasurable
      (g := fun z ω ↦ D z.1 ω + D z.2 ω) (fun z ↦ (hDi _).add (hDi _))
      (B := M ^ 2 * m + M ^ 2 * m) (fun z ↦ ?_) fun z ↦ ae_of_all _ fun ω ↦ ?_
    · rw [integral_add (hDi _) (hDi _), hDv, hDv]
    · change ‖G ω z.1 * G ω z.2‖ ≤ D z.1 ω + D z.2 ω
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [hGsq ω z.1, hGsq ω z.2, sq_abs (G ω z.1), sq_abs (G ω z.2),
        sq_nonneg (|G ω z.1| - |G ω z.2|)]
  set Q : Ω → ℝ := fun ω ↦ ∫ t, G ω t ∂ν
  change MemLp Q 2 P ∧ _ ∧ variance Q P = _
  have hQm : AEStronglyMeasurable Q P := hGi.integral_prod_left.aestronglyMeasurable
  have hQsq : ∀ ω, Q ω ^ 2 = ∫ z, H ω z ∂(ν.prod ν) := fun ω ↦ by
    rw [sq]
    exact (integral_prod_mul (μ := ν) (ν := ν) (G ω) (G ω)).symm
  have hQ2 : MemLp Q 2 P := by
    refine (memLp_two_iff_integrable_sq hQm).2 ?_
    simp_rw [hQsq]
    exact hHi.integral_prod_left
  set e : T → ℝ := fun t ↦ ∫ ω, G ω t ∂P
  have hei : Integrable e ν := hGi.integral_prod_right
  have hEQ : ∫ ω, Q ω ∂P = ∫ t, e t ∂ν := integral_integral_swap hGi
  have hEQ2 : ∫ ω, Q ω ^ 2 ∂P = ∫ z, ∫ ω, H ω z ∂P ∂(ν.prod ν) := by
    simp_rw [hQsq]
    exact integral_integral_swap hHi
  have hee : Integrable (fun z : T × T ↦ e z.1 * e z.2) (ν.prod ν) := hei.mul_prod hei
  have hEHi : Integrable (fun z ↦ ∫ ω, H ω z ∂P) (ν.prod ν) := hHi.integral_prod_right
  have hcov : ∀ z : T × T, Θ z.1 * Θ z.2 *
      covariance (fun ω ↦ r (F ω z.1)) (fun ω ↦ r (F ω z.2)) P =
        (∫ ω, H ω z ∂P) - e z.1 * e z.2 := fun z ↦ by
    have h1 : covariance (fun ω ↦ G ω z.1) (fun ω ↦ G ω z.2) P =
        (∫ ω, H ω z ∂P) - e z.1 * e z.2 := by
      rw [covariance_eq_sub (hGp _) (hGp _)]
      rfl
    rw [← h1]
    change _ = covariance (fun ω ↦ r (F ω z.1) * Θ z.1) (fun ω ↦ r (F ω z.2) * Θ z.2) P
    rw [covariance_mul_const_left, covariance_mul_const_right]
    ring
  refine ⟨hQ2, ?_, ?_⟩
  · simp_rw [hcov]
    exact hEHi.sub hee
  simp_rw [hcov]
  rw [variance_eq_sub hQ2, integral_sub hEHi hee, integral_prod_mul, ← hEQ2, ← hEQ,
    sq (∫ ω, _ ∂P)]
  rfl

include hΘ hΘM hF hΞ hlaw in
/-- A linear statistic of a square integrable function is defined almost surely. -/
theorem ae_integrable_statistic {q : ℂ → ℝ} (hqm : Measurable q)
    (hq : MemLp q 2 stdComplexGaussian) :
    ∀ᵐ ω ∂P, Integrable (fun t ↦ q (F ω t) * Θ t) ν := by
  have hm : Measurable (Function.uncurry fun ω t ↦ q (F ω t) * Θ t) :=
    (hqm.comp hF).mul (hΘ.comp measurable_snd)
  have hlaw1 := hasLaw_apply_stdComplexGaussian hΞ hlaw
  have hqF : ∀ t, MemLp (fun ω ↦ q (F ω t)) 2 P := fun t ↦
    hq.comp_measurePreserving ⟨hF.comp (measurable_id.prodMk measurable_const),
      (hlaw1 t).map_eq⟩
  have : Integrable (Function.uncurry fun ω t ↦ q (F ω t) * Θ t) (P.prod ν) := by
    refine integrable_prod_of_uniform hm.aestronglyMeasurable
      (g := fun t ω ↦ M * (1 + q (F ω t) ^ 2))
      (fun t ↦ ((integrable_const 1).add (hqF t).integrable_sq).const_mul _)
      (B := M * (1 + ∫ w, q w ^ 2 ∂stdComplexGaussian)) (fun t ↦ ?_)
      fun t ↦ ae_of_all _ fun ω ↦ ?_
    · have e : ∫ ω, q (F ω t) ^ 2 ∂P = ∫ w, q w ^ 2 ∂stdComplexGaussian :=
        (hlaw1 t).integral_comp (f := fun w ↦ q w ^ 2)
          (hqm.pow_const 2).aestronglyMeasurable
      rw [integral_const_mul, integral_add (integrable_const 1) (hqF t).integrable_sq, e]
      simp
    · change |q (F ω t) * Θ t| ≤ M * (1 + q (F ω t) ^ 2)
      rw [abs_mul, mul_comm]
      refine mul_le_mul (hΘM t) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hΘM t))
      nlinarith [sq_abs (q (F ω t)), sq_nonneg (|q (F ω t)| - 1),
        abs_nonneg (q (F ω t))]
  exact this.prod_right_ae

include hΘ hΘM hF hΞ hlaw in
/-- If `q(w) = h(w) + r(w) + c`, the centred statistic of `q` is that of `h`, plus the centred
statistic of `r`. -/
theorem ae_statistic_sub {q h r : ℂ → ℝ} {c : ℝ} (hqhr : ∀ w, q w = h w + r w + c)
    (hhm : Measurable h) (hhL : MemLp h 2 stdComplexGaussian) (hrm : Measurable r)
    (hrL : MemLp r 2 stdComplexGaussian)
    (hEh : ∫ ω, (∫ t, h (F ω t) * Θ t ∂ν) ∂P = 0) :
    ∀ᵐ ω ∂P, ((∫ t, q (F ω t) * Θ t ∂ν) - ∫ ω', (∫ t, q (F ω' t) * Θ t ∂ν) ∂P) -
        (∫ t, h (F ω t) * Θ t ∂ν) =
      (∫ t, r (F ω t) * Θ t ∂ν) - ∫ ω', (∫ t, r (F ω' t) * Θ t ∂ν) ∂P := by
  have hsplit : ∀ᵐ ω ∂P, (∫ t, q (F ω t) * Θ t ∂ν) = (∫ t, h (F ω t) * Θ t ∂ν) +
      (∫ t, r (F ω t) * Θ t ∂ν) + c * ∫ t, Θ t ∂ν := by
    have hΘi : Integrable Θ ν :=
      Integrable.of_bound hΘ.aestronglyMeasurable M (ae_of_all _ fun t ↦ hΘM t)
    filter_upwards [ae_integrable_statistic (ν := ν) hΘ hΘM hF hΞ hlaw hhm hhL,
      ae_integrable_statistic (ν := ν) hΘ hΘM hF hΞ hlaw hrm hrL] with ω h1 h2
    have i12 : Integrable (fun t ↦ h (F ω t) * Θ t + r (F ω t) * Θ t) ν := h1.add h2
    rw [← integral_const_mul, ← integral_add h1 h2, ← integral_add i12 (hΘi.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [hqhr]
    ring
  have iZh := (variance_statistic (ν := ν) hΘ hΘM hF hΞ hlaw hhm hhL).1.integrable one_le_two
  have iR := (variance_statistic (ν := ν) hΘ hΘM hF hΞ hlaw hrm hrL).1.integrable one_le_two
  have hEZ : ∫ ω, (∫ t, q (F ω t) * Θ t ∂ν) ∂P =
      (∫ ω, (∫ t, r (F ω t) * Θ t ∂ν) ∂P) + c * ∫ t, Θ t ∂ν := by
    have iZR : Integrable (fun ω ↦ (∫ t, h (F ω t) * Θ t ∂ν) + ∫ t, r (F ω t) * Θ t ∂ν) P :=
      iZh.add iR
    rw [integral_congr_ae hsplit, integral_add iZR (integrable_const _),
      integral_add iZh iR, hEh, zero_add, integral_const, probReal_univ, one_smul]
  filter_upwards [hsplit] with ω hω
  rw [hω, hEZ]
  ring

include hΘ hΘM hF hΞ hlaw in
/-- The variance of a linear statistic whose pairwise covariances are linearly small in the
correlation. -/
theorem variance_statistic_le {r : ℂ → ℝ} (hrm : Measurable r)
    (hrL : MemLp r 2 stdComplexGaussian) {η : ℝ} (hη : 0 ≤ η)
    (hpair : ∀ (X : Ω → Fin 2 → ℂ) (θ : ℂ), ‖θ‖ ≤ 1 →
      HasLaw X (properComplexGaussianMeasure 0 !![1, θ; conj θ, 1]) P →
      |covariance (fun ω ↦ r (X ω 0)) (fun ω ↦ r (X ω 1)) P| ≤ η * ‖θ‖)
    {ε : ℝ} (hε : 0 ≤ ε) (hsup : ∀ t, ∫⁻ s, ENNReal.ofReal ‖Ξ t s‖ ∂ν ≤ ENNReal.ofReal ε) :
    variance (fun ω ↦ ∫ t, r (F ω t) * Θ t ∂ν) P ≤ M ^ 2 * ν.real Set.univ * η * ε := by
  have hΞm : Measurable (Function.uncurry Ξ) := measurable_of_hasLaw_gaussian hF hΞ hlaw
  have hp := posSemidef_of_hasLaw hΞ hlaw
  obtain ⟨-, -, hvar⟩ := variance_statistic (ν := ν) hΘ hΘM hF hΞ hlaw hrm hrL
  have hk1 := norm_le_one_of_posSemidef hΞ hp
  have hnorm : Integrable (fun z : T × T ↦ ‖Ξ z.1 z.2‖) (ν.prod ν) :=
    Integrable.of_bound hΞm.norm.aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by simpa using hk1 z.1 z.2)
  have htot : ∫ z : T × T, ‖Ξ z.1 z.2‖ ∂(ν.prod ν) ≤ ν.real Set.univ * ε := by
    rw [integral_prod _ hnorm]
    refine (integral_mono hnorm.integral_prod_left (integrable_const ε) fun t ↦ ?_).trans_eq
      (by rw [integral_const, smul_eq_mul])
    have hi : Integrable (fun s ↦ ‖Ξ t s‖) ν :=
      Integrable.of_bound
        (hΞm.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable 1
        (ae_of_all _ fun s ↦ by simpa using hk1 t s)
    rw [← ENNReal.ofReal_le_ofReal_iff hε, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun _ ↦ norm_nonneg _)]
    exact hsup t
  have hcov : ∀ z : T × T, |covariance (fun ω ↦ r (F ω z.1)) (fun ω ↦ r (F ω z.2)) P|
      ≤ η * ‖Ξ z.1 z.2‖ := by
    intro z
    have h2 := hlaw 2 ![z.1, z.2]
    have e : (Matrix.of fun j k ↦ Ξ (![z.1, z.2] j) (![z.1, z.2] k)) =
        !![1, Ξ z.1 z.2; conj (Ξ z.1 z.2), 1] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [hΞ, conj_of_posSemidef hp z.1 z.2]
    rw [e] at h2
    exact hpair _ _ (hk1 _ _) h2
  have hb : ∀ z : T × T, ‖Θ z.1 * Θ z.2 *
      covariance (fun ω ↦ r (F ω z.1)) (fun ω ↦ r (F ω z.2)) P‖ ≤
      M ^ 2 * η * ‖Ξ z.1 z.2‖ := by
    intro z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, sq]
    have hM : 0 ≤ M := (abs_nonneg _).trans (hΘM z.1)
    refine (mul_le_mul (mul_le_mul (hΘM _) (hΘM _) (abs_nonneg _) hM)
      (hcov z) (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  rw [hvar]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hnorm.const_mul _) (ae_of_all _ hb)).trans ?_
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left htot (by positivity)).trans_eq ?_
  ring

include hΘ hΘM hF hΞ hlaw in
/-- `Var ∫ log |F| Θ ≥ ¼ ∬ |Ξ|² Θ Θ`. -/
theorem le_variance_log :
    (∫ t, ∫ s, ‖Ξ t s‖ ^ 2 * Θ t * Θ s ∂ν ∂ν) / 4 ≤
      variance (fun ω ↦ ∫ t, Real.log ‖F ω t‖ * Θ t ∂ν) P := by
  have hΞm : Measurable (Function.uncurry Ξ) := measurable_of_hasLaw_gaussian hF hΞ hlaw
  have hp := posSemidef_of_hasLaw hΞ hlaw
  have hk1 := norm_le_one_of_posSemidef hΞ hp
  obtain ⟨-, -, hvar⟩ := variance_statistic (ν := ν) hΘ hΘM hF hΞ hlaw
    (r := fun w ↦ Real.log ‖w‖) (Real.measurable_log.comp measurable_norm)
    (memLp_log_norm_stdComplexGaussian 2 (by simp))
  have hcov : ∀ z : T × T, covariance (fun ω ↦ Real.log ‖F ω z.1‖)
      (fun ω ↦ Real.log ‖F ω z.2‖) P = dilog (‖Ξ z.1 z.2‖ ^ 2) / 4 := by
    intro z
    have h := hlaw 2 ![z.1, z.2]
    have e : (Matrix.of fun j k ↦ Ξ (![z.1, z.2] j) (![z.1, z.2] k)) =
        !![1, Ξ z.1 z.2; conj (Ξ z.1 z.2), 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hΞ, conj_of_posSemidef hp z.1 z.2]
    rw [e] at h
    exact covariance_log_norm (hk1 _ _) h
  set f : ℕ → T × T → ℝ := fun n z ↦
    ‖Ξ z.1 z.2‖ ^ (2 * (n + 1)) * Θ z.1 * Θ z.2 / ((n : ℝ) + 1) ^ 2 with hf
  have hfm : ∀ n, Measurable (f n) := fun n ↦
    (((hΞm.norm.pow_const _).mul (hΘ.comp measurable_fst)).mul
      (hΘ.comp measurable_snd)).div_const _
  have hfb : ∀ n z, ‖f n z‖ ≤ M * M / ((n : ℝ) + 1) ^ 2 := by
    intro n z
    have hM : 0 ≤ M := (abs_nonneg _).trans (hΘM z.1)
    simp only [hf, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_norm]
    rw [abs_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : ‖Ξ z.1 z.2‖ ^ (2 * (n + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) (hk1 _ _)
    have h2 := mul_le_mul (mul_le_mul h1 (hΘM z.1) (abs_nonneg _) zero_le_one) (hΘM z.2)
      (abs_nonneg _) (by positivity)
    rwa [one_mul] at h2
  have hfi : ∀ n, Integrable (f n) (ν.prod ν) := fun n ↦
    Integrable.of_bound (hfm n).aestronglyMeasurable _ (ae_of_all _ (hfb n))
  have hs : Summable fun n : ℕ ↦ ∫ z, ‖f n z‖ ∂(ν.prod ν) := by
    have h1 : Summable fun n : ℕ ↦ M * M * (ν.prod ν).real Set.univ * (1 / ((n : ℝ) + 1) ^ 2) := by
      refine Summable.mul_left _ ?_
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) h1
    refine (integral_mono (hfi n).norm (integrable_const _) (hfb n)).trans_eq ?_
    rw [integral_const, smul_eq_mul]
    ring
  have hsum := hasSum_integral_of_summable_integral_norm hfi hs
  have hnn : ∀ n, 0 ≤ ∫ z, f n z ∂(ν.prod ν) := by
    intro n
    have h := integral_mul_norm_pow_nonneg_of_posSemidef (ν := ν) hΞm hp hΞ hΘ hΘM (n + 1)
    simp only [hf]
    rw [integral_div]
    refine div_nonneg ?_ (sq_nonneg _)
    rw [integral_prod]
    · exact h
    refine ((hfi n).mul_const (((n : ℝ) + 1) ^ 2)).congr (ae_of_all _ fun z ↦ ?_)
    have : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    simp only [hf]
    field_simp
  have hle := le_hasSum hsum 0 fun n _ ↦ hnn n
  have e0 : ∫ z, f 0 z ∂(ν.prod ν) = ∫ t, ∫ s, ‖Ξ t s‖ ^ 2 * Θ t * Θ s ∂ν ∂ν := by
    have e : f 0 = fun z ↦ ‖Ξ z.1 z.2‖ ^ 2 * Θ z.1 * Θ z.2 := by
      funext z
      simp [hf]
    rw [integral_prod _ (hfi 0), e]
  have etot : ∫ z, ∑' n, f n z ∂(ν.prod ν) =
      ∫ z : T × T, Θ z.1 * Θ z.2 * dilog (‖Ξ z.1 z.2‖ ^ 2) ∂(ν.prod ν) := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp only [dilog]
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simp only [hf, ← pow_mul]
    ring
  rw [e0, etot] at hle
  rw [hvar]
  simp_rw [hcov, ← mul_div_assoc]
  rw [integral_div]
  exact div_le_div_of_nonneg_right hle (by norm_num)

end Statistic

end RandomZeros
