/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import RandomZeros.CLT.Decorrelation
public import RandomZeros.CLT.CondExp

/-!
# Lemmas for the differential equation of the characteristic function

Properties of a smooth observable `h` of a normalized Gaussian family: growth, independence of
`F t` and the family `F s - Ξ(s,t) F t`, moments, and the variance bound.  Also two general facts:
Cauchy–Schwarz and the variance of an integral as the integral of the covariances.
-/

open MeasureTheory ProbabilityTheory Complex Filter Topology
open TauCeti.Probability
open scoped ENNReal NNReal ComplexConjugate ComplexOrder Matrix

public section

namespace RandomZeros

universe v

/-! ### Growth of the observable -/

section Growth

variable {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) {M : ℝ}
  (hM : ∀ x, ‖fderiv ℝ h x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ M)
include hh hM

/-- A function with derivative bounded by `M` is `M`-Lipschitz. -/
theorem abs_sub_le_of_bound (x y : ℂ) : |h x - h y| ≤ M * ‖x - y‖ := by
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := h) (C := M)
    (fun z _ ↦ (hh.differentiable two_ne_zero).differentiableAt) (fun z _ ↦ (hM z).1)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using this

/-- A function with bounded derivative is square integrable for the standard complex Gaussian. -/
theorem memLp_stdComplexGaussian_of_bound : MemLp h 2 stdComplexGaussian := by
  have hn : MemLp (fun w : ℂ ↦ ‖w‖) 2 stdComplexGaussian :=
    (memLp_two_iff_integrable_sq (by fun_prop)).2 (integrable_norm_pow_stdComplexGaussian 2)
  refine ((memLp_const |h 0|).add (hn.const_mul M)).mono' hh.continuous.aestronglyMeasurable
    (ae_of_all _ fun w ↦ ?_)
  have h1 := abs_sub_le_of_bound hh hM w 0
  rw [sub_zero] at h1
  have h2 := abs_sub_abs_le_abs_sub (h w) (h 0)
  rw [Real.norm_eq_abs, Pi.add_apply]
  linarith

/-- Linear growth of a centred function with bounded derivative. -/
theorem abs_le_of_integral_eq_zero (hh0 : ∫ x, h x ∂stdComplexGaussian = 0) (x : ℂ) :
    |h x| ≤ M * (1 + ‖x‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have hn : Integrable (fun w : ℂ ↦ ‖w‖) stdComplexGaussian := by
    simpa using integrable_norm_pow_stdComplexGaussian 1
  have hi : Integrable h stdComplexGaussian :=
    (memLp_stdComplexGaussian_of_bound hh hM).integrable one_le_two
  have h0 : |h 0| ≤ M := by
    have e : h 0 = ∫ w, (h 0 - h w) ∂stdComplexGaussian := by
      rw [integral_sub (integrable_const _) hi, hh0]
      simp
    rw [e, ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hn.const_mul M) (ae_of_all _ fun w ↦ ?_)).trans ?_
    · have := abs_sub_le_of_bound hh hM 0 w
      rwa [zero_sub, norm_neg] at this
    rw [integral_const_mul]
    exact mul_le_of_le_one_right hM0 integral_norm_stdComplexGaussian_le
  have h1 := abs_sub_le_of_bound hh hM x 0
  rw [sub_zero] at h1
  have h2 := abs_sub_abs_le_abs_sub (h x) (h 0)
  nlinarith

/-- The increments `h b - h (b - v)` are Lipschitz in `b` with constant `M ‖v‖`. -/
theorem abs_increment_sub_le (v b b' : ℂ) :
    |(h b - h (b - v)) - (h b' - h (b' - v))| ≤ M * ‖v‖ * ‖b - b'‖ := by
  have hd : Differentiable ℝ h := hh.differentiable two_ne_zero
  have hd' : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
  have h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ h) x‖ ≤ M := fun x ↦ by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (hM x).2
  have hlip : ∀ x, ‖fderiv ℝ h x - fderiv ℝ h (x - v)‖ ≤ M * ‖v‖ := fun x ↦ by
    have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fderiv ℝ h) (C := M)
      (fun z _ ↦ hd'.differentiableAt) (fun z _ ↦ h2 z) (Set.mem_univ (x - v)) (Set.mem_univ x)
    simpa using this
  have hD : ∀ x, HasFDerivAt (fun y ↦ h y - h (y - v))
      (fderiv ℝ h x - fderiv ℝ h (x - v)) x := fun x ↦ by
    refine (hd x).hasFDerivAt.sub ?_
    have := (hd (x - v)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const v)
    simpa [Function.comp_def] using this
  have := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun y ↦ h y - h (y - v)) (C := M * ‖v‖)
    (fun z _ ↦ (hD z).differentiableAt) (fun z _ ↦ by rw [(hD z).fderiv]; exact hlip z)
    (Set.mem_univ b') (Set.mem_univ b)
  simpa [Real.norm_eq_abs] using this

/-- The normalized product `h(x₁) (h(x₂) - h(x₂ - ξ x₁))` has the growth needed in the
decorrelation lemma. -/
theorem abs_product_sub_le (hh0 : ∫ x, h x ∂stdComplexGaussian = 0) (ξ : ℂ) (x y : ℂ × ℂ) :
    |h x.1 * (h x.2 - h (x.2 - ξ * x.1)) - h y.1 * (h y.2 - h (y.2 - ξ * y.1))| ≤
      M ^ 2 * ‖ξ‖ * ((1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have hx1 : ‖x.1‖ ≤ ‖x‖ := norm_fst_le x
  have hy1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have hd1 : ‖x.1 - y.1‖ ≤ ‖x - y‖ := norm_fst_le (x - y)
  have hd2 : ‖x.2 - y.2‖ ≤ ‖x - y‖ := norm_snd_le (x - y)
  set a := h x.1
  set a' := h y.1
  set B := h x.2 - h (x.2 - ξ * x.1) with hB
  set B' := h y.2 - h (y.2 - ξ * y.1) with hB'
  have h1 : |a - a'| ≤ M * ‖x - y‖ :=
    (abs_sub_le_of_bound hh hM _ _).trans (mul_le_mul_of_nonneg_left hd1 hM0)
  have h2 : |a'| ≤ M * (1 + ‖y‖) :=
    (abs_le_of_integral_eq_zero hh hM hh0 _).trans
      (mul_le_mul_of_nonneg_left (by linarith) hM0)
  have h3 : |B| ≤ M * ‖ξ‖ * ‖x‖ := by
    refine (abs_sub_le_of_bound hh hM _ _).trans ?_
    rw [sub_sub_cancel, norm_mul, mul_assoc]
    gcongr
  have h4 : |B - B'| ≤ M * ‖ξ‖ * (1 + ‖x‖) * ‖x - y‖ := by
    have e : B - B' = ((h x.2 - h (x.2 - ξ * x.1)) - (h y.2 - h (y.2 - ξ * x.1))) +
        (h (y.2 - ξ * y.1) - h (y.2 - ξ * x.1)) := by
      rw [hB, hB']
      ring
    have e1 : |(h x.2 - h (x.2 - ξ * x.1)) - (h y.2 - h (y.2 - ξ * x.1))| ≤
        M * ‖ξ‖ * ‖x‖ * ‖x - y‖ := by
      refine (abs_increment_sub_le hh hM _ _ _).trans ?_
      rw [norm_mul, ← mul_assoc]
      gcongr
    have e2 : |h (y.2 - ξ * y.1) - h (y.2 - ξ * x.1)| ≤ M * ‖ξ‖ * ‖x - y‖ := by
      refine (abs_sub_le_of_bound hh hM _ _).trans ?_
      have : y.2 - ξ * y.1 - (y.2 - ξ * x.1) = ξ * (x.1 - y.1) := by ring
      rw [this, norm_mul, mul_assoc]
      gcongr
    rw [e]
    refine (abs_add_le _ _).trans ((add_le_add e1 e2).trans_eq ?_)
    ring
  have e : a * B - a' * B' = (a - a') * B + a' * (B - B') := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have hx0 := norm_nonneg x
  have hy0 := norm_nonneg y
  calc _ ≤ (M * ‖x - y‖) * (M * ‖ξ‖ * ‖x‖) +
        (M * (1 + ‖y‖)) * (M * ‖ξ‖ * (1 + ‖x‖) * ‖x - y‖) := by gcongr
    _ = M ^ 2 * ‖ξ‖ * ((‖x‖ + (1 + ‖y‖) * (1 + ‖x‖)) * ‖x - y‖) := by ring
    _ ≤ _ := by
      gcongr
      nlinarith [mul_nonneg hx0 hy0]

end Growth

/-! ### General lemmas -/

/-- The first order Taylor remainder of `exp (i u)`, for all real `u`. -/
theorem norm_exp_mul_I_sub_le (u : ℝ) : ‖Complex.exp (u * I) - 1 - u * I‖ ≤ 3 * u ^ 2 := by
  have hn : ‖(u : ℂ) * I‖ = |u| := by simp
  rcases le_or_gt |u| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (x := u * I) (hn ▸ h)
    rw [hn, sq_abs] at this
    nlinarith [sq_nonneg u]
  · have h1 : |u| ≤ u ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have : 1 ≤ u ^ 2 := h.le.trans h1
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le _ _) le_rfl).trans ?_
    rw [norm_exp_ofReal_mul_I, norm_one, hn]
    linarith

/-- Cauchy–Schwarz for two square integrable functions. -/
theorem abs_integral_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two
    (f := f) (g := g) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, Real.norm_eq_abs, sq_abs, ← abs_mul] at h
  exact abs_integral_le_integral_abs.trans h

/-- `(∫ f)² ≤ ν(T) ∫ f²` for a finite measure. -/
theorem sq_integral_le_measureReal_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun x ↦ f x ^ 2) μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  have h := abs_integral_mul_le_sqrt ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hf2)
    (memLp_const (μ := μ) (p := 2) (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, smul_eq_mul] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt measureReal_nonneg, mul_comm] at h2

/-- A measurable function which is uniformly integrable in the first variable is integrable on the
product with a finite measure. -/
theorem integrable_prod_of_uniform {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} [SFinite μ] {m : Measure β} [IsFiniteMeasure m]
    {f : α × β → E} (hf : AEStronglyMeasurable f (μ.prod m)) {g : β → α → ℝ}
    (hg : ∀ y, Integrable (g y) μ) {B : ℝ} (hB : ∀ y, ∫ x, g y x ∂μ ≤ B)
    (hfg : ∀ y, ∀ᵐ x ∂μ, ‖f (x, y)‖ ≤ g y x) : Integrable f (μ.prod m) := by
  rw [integrable_prod_iff' hf]
  have h1 : ∀ᵐ y ∂m, Integrable (fun x ↦ f (x, y)) μ := by
    filter_upwards [hf.prodMk_right] with y hy
    exact (hg y).mono' hy (hfg y)
  refine ⟨h1, ?_⟩
  refine (integrable_const B).mono'
    (MeasureTheory.AEStronglyMeasurable.integral_prod_right' hf.norm.prod_swap) ?_
  filter_upwards [h1] with y hy
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact (integral_mono_ae hy.norm (hg y) (hfg y)).trans (hB y)

/-- A jointly measurable family `G(·, a)` with uniformly bounded second moments: the integral
`∫ G(·, a) dm(a)` is square integrable and its variance is the integral of the covariances. -/
theorem variance_integral_of_bound {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : Measure α} [IsFiniteMeasure m]
    {G : Ω → α → ℝ} (hGm : Measurable (Function.uncurry G)) {B : ℝ}
    (hG2 : ∀ a, MemLp (fun ω ↦ G ω a) 2 P) (hB : ∀ a, ∫ ω, G ω a ^ 2 ∂P ≤ B) :
    MemLp (fun ω ↦ ∫ a, G ω a ∂m) 2 P ∧
      Integrable (fun z : α × α ↦
        covariance (fun ω ↦ G ω z.1) (fun ω ↦ G ω z.2) P) (m.prod m) ∧
      variance (fun ω ↦ ∫ a, G ω a ∂m) P =
        ∫ z : α × α, covariance (fun ω ↦ G ω z.1) (fun ω ↦ G ω z.2) P ∂(m.prod m) := by
  have hGi : Integrable (Function.uncurry G) (P.prod m) := by
    refine integrable_prod_of_uniform hGm.aestronglyMeasurable
      (g := fun a ω ↦ 1 + G ω a ^ 2) (fun a ↦ (integrable_const 1).add (hG2 a).integrable_sq)
      (B := 1 + B) (fun a ↦ ?_) fun a ↦ ae_of_all _ fun ω ↦ ?_
    · rw [integral_add (integrable_const 1) (hG2 a).integrable_sq]
      simpa using hB a
    · change |G ω a| ≤ 1 + G ω a ^ 2
      nlinarith [sq_abs (G ω a), sq_nonneg (|G ω a| - 1), abs_nonneg (G ω a)]
  set H : Ω → α × α → ℝ := fun ω z ↦ G ω z.1 * G ω z.2
  have hHm : Measurable (Function.uncurry H) := by
    have h1 : Measurable fun q : Ω × (α × α) ↦ (q.1, q.2.1) := by fun_prop
    have h2 : Measurable fun q : Ω × (α × α) ↦ (q.1, q.2.2) := by fun_prop
    exact (hGm.comp h1).mul (hGm.comp h2)
  have hHi : Integrable (Function.uncurry H) (P.prod (m.prod m)) := by
    refine integrable_prod_of_uniform hHm.aestronglyMeasurable
      (g := fun z ω ↦ G ω z.1 ^ 2 + G ω z.2 ^ 2)
      (fun z ↦ (hG2 _).integrable_sq.add (hG2 _).integrable_sq)
      (B := B + B) (fun z ↦ ?_) fun z ↦ ae_of_all _ fun ω ↦ ?_
    · rw [integral_add (hG2 _).integrable_sq (hG2 _).integrable_sq]
      exact add_le_add (hB _) (hB _)
    · change ‖G ω z.1 * G ω z.2‖ ≤ G ω z.1 ^ 2 + G ω z.2 ^ 2
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_abs (G ω z.1), sq_abs (G ω z.2), sq_nonneg (|G ω z.1| - |G ω z.2|),
        abs_nonneg (G ω z.1), abs_nonneg (G ω z.2)]
  set Q : Ω → ℝ := fun ω ↦ ∫ a, G ω a ∂m
  have hQm : AEStronglyMeasurable Q P := hGi.integral_prod_left.aestronglyMeasurable
  have hQsq : ∀ ω, Q ω ^ 2 = ∫ z, H ω z ∂(m.prod m) := fun ω ↦ by
    rw [sq]
    exact (integral_prod_mul (μ := m) (ν := m) (G ω) (G ω)).symm
  have hQ2 : MemLp Q 2 P := by
    refine (memLp_two_iff_integrable_sq hQm).2 ?_
    simp_rw [hQsq]
    exact hHi.integral_prod_left
  set e : α → ℝ := fun a ↦ ∫ ω, G ω a ∂P
  have hei : Integrable e m := hGi.integral_prod_right
  have hEQ : ∫ ω, Q ω ∂P = ∫ a, e a ∂m := integral_integral_swap hGi
  have hEQ2 : ∫ ω, Q ω ^ 2 ∂P = ∫ z, ∫ ω, H ω z ∂P ∂(m.prod m) := by
    simp_rw [hQsq]
    exact integral_integral_swap hHi
  have hee : Integrable (fun z : α × α ↦ e z.1 * e z.2) (m.prod m) := hei.mul_prod hei
  have hEHi : Integrable (fun z ↦ ∫ ω, H ω z ∂P) (m.prod m) := hHi.integral_prod_right
  have hcov : ∀ z : α × α, covariance (fun ω ↦ G ω z.1) (fun ω ↦ G ω z.2) P =
      (∫ ω, H ω z ∂P) - e z.1 * e z.2 := fun z ↦ by
    rw [covariance_eq_sub (hG2 _) (hG2 _)]
    rfl
  refine ⟨hQ2, ?_, ?_⟩
  · simp_rw [hcov]
    exact hEHi.sub hee
  simp_rw [hcov]
  rw [variance_eq_sub hQ2, integral_sub hEHi hee, integral_prod_mul, ← hEQ2, ← hEQ,
    sq (∫ ω, _ ∂P)]
  rfl

/-! ### The Gaussian family -/

section Family

variable {T : Type*} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → T → ℂ}
  {Ξ : T → T → ℂ} (hΞ : ∀ t, Ξ t t = 1) (hlaw : ∀ (n : ℕ) (t : Fin n → T),
      HasLaw (fun ω j ↦ F ω (t j))
        (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P)
include hΞ hlaw

/-- Each variable of the family is standard complex Gaussian. -/
theorem hasLaw_apply_stdComplexGaussian (t : T) :
    HasLaw (fun ω ↦ F ω t) stdComplexGaussian P := by
  have h := hlaw 1 fun _ ↦ t
  have h1 : (Matrix.of fun _ _ : Fin 1 ↦ Ξ t t) = 1 := by
    ext a b
    simp [hΞ, Matrix.one_apply, Subsingleton.elim a b]
  rw [h1] at h
  exact (hasLaw_eval_gaussian Matrix.PosSemidef.one (i := (0 : Fin 1)) (by simp)).comp h

/-- A function square integrable for the standard Gaussian, composed with a variable of the
family, is square integrable. -/
theorem memLp_comp_apply {q : ℂ → ℝ} (hq : MemLp q 2 stdComplexGaussian) (t : T) :
    MemLp (fun ω ↦ q (F ω t)) 2 P := by
  have h := hasLaw_apply_stdComplexGaussian hΞ hlaw t
  rw [← h.map_eq] at hq
  exact hq.comp_of_map h.aemeasurable

/-- Each variable of the family has all moments. -/
theorem integrable_norm_apply_pow (t : T) (n : ℕ) : Integrable (fun ω ↦ ‖F ω t‖ ^ n) P := by
  have h := hasLaw_apply_stdComplexGaussian hΞ hlaw t
  have h2 := integrable_norm_pow_stdComplexGaussian n
  rw [← h.map_eq] at h2
  exact h2.comp_aemeasurable h.aemeasurable

/-- The moments of the variables of the family are those of the standard Gaussian. -/
theorem integral_norm_apply_pow (t : T) (n : ℕ) :
    ∫ ω, ‖F ω t‖ ^ n ∂P = ∫ w, ‖w‖ ^ n ∂stdComplexGaussian :=
  (hasLaw_apply_stdComplexGaussian hΞ hlaw t).integral_comp (f := fun w : ℂ ↦ ‖w‖ ^ n)
    (by fun_prop)

/-- `F t` is independent of the family `s ↦ F s - Ξ(s,t) F t`. -/
theorem indepFun_apply_residual (hFm : ∀ s, Measurable fun ω ↦ F ω s) (t : T) :
    IndepFun (fun ω ↦ F ω t) (fun ω s ↦ F ω s - Ξ s t * F ω t) P := by
  have : IsProbabilityMeasure P := (hlaw 0 Fin.elim0).isProbabilityMeasure_iff.2 inferInstance
  refine (IndepFun.process_indepFun (X := fun s ω ↦ F ω s - Ξ s t * F ω t)
    (Y := fun ω ↦ F ω t) (fun s ↦ (hFm s).sub ((hFm t).const_mul _)) (hFm t) fun I ↦ ?_).symm
  set n := I.card
  set e : I ≃ Fin n := I.equivFin
  set u : Fin (n + 1) → T := Fin.cons t fun j ↦ (e.symm j).val with hu
  set C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun i k ↦ Ξ (u i) (u k)
  have hCp : C.PosSemidef := posSemidef_of_hasLaw hΞ hlaw (n + 1) u
  have hZ : HasLaw (fun ω j ↦ F ω (u j)) (properComplexGaussianMeasure 0 C) P := hlaw (n + 1) u
  set L : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
    Matrix.of fun i a ↦ if a = i then 1 else if a = 0 then -Ξ (u i) t else 0 with hL
  have hu0 : u 0 = t := rfl
  have hL0 : ∀ a, L 0 a = if a = 0 then 1 else 0 := fun a ↦ by
    simp only [hL, Matrix.of_apply]
    split_ifs <;> rfl
  have hrow : ∀ (i : Fin (n + 1)), i ≠ 0 → ∀ v : Fin (n + 1) → ℂ,
      ∑ a, L i a * v a = v i - Ξ (u i) t * v 0 := by
    intro i hi v
    rw [Fintype.sum_eq_add i 0 hi]
    · simp [hL, hi.symm]
      ring
    · rintro a ⟨ha, ha0⟩
      simp [hL, ha, ha0]
  have hLv : ∀ v : Fin (n + 1) → ℂ, (L.mulVec v) 0 = v 0 ∧
      ∀ j : Fin n, (L.mulVec v) j.succ = v j.succ - Ξ (u j.succ) t * v 0 := by
    intro v
    refine ⟨?_, fun j ↦ hrow _ (Fin.succ_ne_zero j) v⟩
    simp [Matrix.mulVec, dotProduct, hL0]
  set C' := L * C * Lᴴ with hC'
  have hC'p : C'.PosSemidef := hCp.mul_mul_conjTranspose_same L
  have hC'0 : ∀ j : Fin n, C' 0 j.succ = 0 := by
    intro j
    have hLC : ∀ b, (L * C) 0 b = C 0 b := fun b ↦ by
      simp [Matrix.mul_apply, hL0]
    have h1 : C' 0 j.succ = conj (∑ b, L j.succ b * conj (C 0 b)) := by
      rw [hC', Matrix.mul_apply, map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hLC, Matrix.conjTranspose_apply, map_mul, Complex.conj_conj, Complex.star_def, mul_comm]
    rw [h1, hrow _ (Fin.succ_ne_zero j)]
    have : C 0 0 = 1 := hΞ _
    have h3 : conj (C 0 j.succ) = Ξ (u j.succ) t :=
      (hCp.isHermitian.apply j.succ 0)
    rw [this, h3, map_one, mul_one, sub_self, map_zero]
  have hC'0' : ∀ j : Fin n, C' j.succ 0 = 0 := fun j ↦ by
    have := hC'p.isHermitian.apply j.succ 0
    rw [hC'0 j, star_zero] at this
    exact this.symm
  have hW : HasLaw (fun ω ↦ L.mulVec fun j ↦ F ω (u j)) (properComplexGaussianMeasure 0 C') P := by
    have hm : HasLaw (fun z : Fin (n + 1) → ℂ ↦ L.mulVec z) (properComplexGaussianMeasure 0 C')
        (properComplexGaussianMeasure 0 C) :=
      ⟨by fun_prop, map_mulVec_gaussian hCp L⟩
    exact hm.comp hZ
  have hind := indepFun_zero_succ_gaussian hC'p hC'0 hC'0'
  have hf : Measurable fun z : Fin (n + 1) → ℂ ↦ z 0 := by fun_prop
  have hg : Measurable fun (z : Fin (n + 1) → ℂ) (j : Fin n) ↦ z j.succ := by fun_prop
  have hPind : IndepFun (fun ω ↦ (L.mulVec fun j ↦ F ω (u j)) 0)
      (fun ω (j : Fin n) ↦ (L.mulVec fun j ↦ F ω (u j)) j.succ) P := by
    have hWm := hW.aemeasurable
    change IndepFun ((fun z : Fin (n + 1) → ℂ ↦ z 0) ∘ fun ω ↦ L.mulVec fun j ↦ F ω (u j))
      ((fun (z : Fin (n + 1) → ℂ) (j : Fin n) ↦ z j.succ) ∘
        fun ω ↦ L.mulVec fun j ↦ F ω (u j)) P
    rw [indepFun_iff_map_prod_eq_prod_map_map (hf.comp_aemeasurable hWm)
      (hg.comp_aemeasurable hWm)]
    have e1 := AEMeasurable.map_map_of_aemeasurable (hf.prodMk hg).aemeasurable hWm
    have e2 := AEMeasurable.map_map_of_aemeasurable hf.aemeasurable hWm
    have e3 := AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hWm
    simp only [Function.comp_def] at e1 e2 e3 ⊢
    rw [← e1, ← e2, ← e3, hW.map_eq]
    exact (indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable).1 hind
  have hfin := hPind.symm.comp (φ := fun (v : Fin n → ℂ) (i : I) ↦ v (e i)) (ψ := id)
    (by fun_prop) measurable_id
  have e1 : (fun ω (i : I) ↦ F ω i - Ξ i t * F ω t) =
      (fun (v : Fin n → ℂ) (i : I) ↦ v (e i)) ∘
        fun ω (j : Fin n) ↦ (L.mulVec fun j ↦ F ω (u j)) j.succ := by
    funext ω i
    simp only [Function.comp_apply, (hLv _).2, hu0]
    simp [hu]
  have e2 : (fun ω ↦ F ω t) = id ∘ fun ω ↦ (L.mulVec fun j ↦ F ω (u j)) 0 := by
    funext ω
    simp only [Function.comp_apply, (hLv _).1, hu0, id]
  rw [e1, e2]
  exact hfin

end Family

/-! ### The observable integrated against the family -/

section Observable

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν] {Θ : T → ℝ}
  (hΘ : Measurable Θ) {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) {M : ℝ}
  (hM : ∀ x, ‖fderiv ℝ h x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ M)
  (hh0 : ∫ x, h x ∂stdComplexGaussian = 0) (hΘM : ∀ t, |Θ t| ≤ M)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → T → ℂ}
  (hF : Measurable (Function.uncurry F)) {Ξ : T → T → ℂ} (hΞ : ∀ t, Ξ t t = 1)
  (hlaw : ∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
    (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P)

include hF hΞ hlaw in
/-- The powers of `|F|` are integrable on the product space. -/
theorem integrable_norm_pow_prod (n : ℕ) :
    Integrable (fun p : Ω × T ↦ ‖F p.1 p.2‖ ^ n) (P.prod ν) := by
  refine integrable_prod_of_uniform (hF.norm.pow_const n).aestronglyMeasurable
    (g := fun t ω ↦ ‖F ω t‖ ^ n) (fun t ↦ integrable_norm_apply_pow hΞ hlaw t n)
    (B := ∫ w, ‖w‖ ^ n ∂stdComplexGaussian)
    (fun t ↦ (integral_norm_apply_pow hΞ hlaw t n).le) fun t ↦ ae_of_all _ fun ω ↦ ?_
  rw [Real.norm_of_nonneg (by positivity)]

include hh hM hh0 hΘ hΘM hF hΞ hlaw in
/-- The field `h(F t) Θ t` and its square are integrable. -/
theorem integrable_observable :
    Integrable (fun p : Ω × T ↦ h (F p.1 p.2) * Θ p.2) (P.prod ν) ∧
      Integrable (fun p : Ω × T ↦ (h (F p.1 p.2) * Θ p.2) ^ 2) (P.prod ν) := by
  have hm : Measurable fun p : Ω × T ↦ h (F p.1 p.2) * Θ p.2 :=
    (hh.continuous.measurable.comp hF).mul (hΘ.comp measurable_snd)
  have hb : ∀ p : Ω × T, ‖h (F p.1 p.2) * Θ p.2‖ ≤ M ^ 2 * (1 + ‖F p.1 p.2‖) := by
    intro p
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hΘM p.2)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (M * (1 + ‖F p.1 p.2‖)) * M :=
          mul_le_mul (abs_le_of_integral_eq_zero hh hM hh0 _) (hΘM _) (abs_nonneg _)
            (by positivity)
      _ = _ := by ring
  have i1 : Integrable (fun p : Ω × T ↦ ‖F p.1 p.2‖) (P.prod ν) := by
    simpa using integrable_norm_pow_prod hF hΞ hlaw 1
  have i2 := integrable_norm_pow_prod (ν := ν) hF hΞ hlaw 2
  refine ⟨(((integrable_const 1).add i1).const_mul (M ^ 2)).mono' hm.aestronglyMeasurable
    (ae_of_all _ hb), ?_⟩
  refine ((((integrable_const 1).add (i1.const_mul 2)).add i2).const_mul (M ^ 4)).mono'
    (hm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hb p) 2).trans_eq ?_
  simp only [Pi.add_apply]
  ring

include hh hM hh0 hΘ hΘM hF hΞ hlaw in
/-- `h(F t)` is uncorrelated with every function of `∫ h(F s - Ξ(s,t) F t) Θ(s) dν(s)`. -/
theorem integral_apply_mul_residual (hΞm : Measurable (Function.uncurry Ξ)) (t : T) (q : ℝ → ℂ)
    (hq : Measurable q) :
    ∫ ω, (h (F ω t) : ℂ) * q (∫ s, h (F ω s - Ξ s t * F ω t) * Θ s ∂ν) ∂P = 0 := by
  have hFs : ∀ s, Measurable fun ω ↦ F ω s := fun s ↦
    hF.comp (measurable_id.prodMk measurable_const)
  set X : Ω → T → ℂ := fun ω s ↦ F ω s - Ξ s t * F ω t
  have hXm : Measurable X :=
    measurable_pi_iff.2 fun s ↦ (hFs s).sub ((hFs t).const_mul _)
  have h𝒢le : MeasurableSpace.comap X MeasurableSpace.pi ≤ ‹MeasurableSpace Ω› := hXm.comap_le
  set g : Ω → T → ℝ := fun ω s ↦ h (X ω s) * Θ s
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Measurable fun p : Ω × T ↦ X p.1 p.2 := by
      have hΞt : Measurable fun p : Ω × T ↦ Ξ p.2 t :=
        hΞm.comp (measurable_snd.prodMk measurable_const)
      exact hF.sub (hΞt.mul ((hFs t).comp measurable_fst))
    exact (hh.continuous.measurable.comp h1).mul (hΘ.comp measurable_snd)
  have hgi : Integrable (Function.uncurry g) (P.prod ν) := by
    have hp := posSemidef_of_hasLaw hΞ hlaw
    have i1 : Integrable (fun p : Ω × T ↦ ‖F p.1 p.2‖) (P.prod ν) := by
      simpa using integrable_norm_pow_prod hF hΞ hlaw 1
    have i2 : Integrable (fun p : Ω × T ↦ ‖F p.1 t‖) (P.prod ν) := by
      have := integrable_norm_apply_pow hΞ hlaw t 1
      simp only [pow_one] at this
      exact this.comp_fst ν
    refine ((((integrable_const 1).add i1).add i2).const_mul (M ^ 2)).mono'
      hgm.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hΘM p.2)
    have h1 : ‖X p.1 p.2‖ ≤ ‖F p.1 p.2‖ + ‖F p.1 t‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_le_one_of_posSemidef hΞ hp _ _)
    change ‖h (X p.1 p.2) * Θ p.2‖ ≤ M ^ 2 * (1 + ‖F p.1 p.2‖ + ‖F p.1 t‖)
    rw [Real.norm_eq_abs, abs_mul]
    calc _ ≤ (M * (1 + ‖X p.1 p.2‖)) * M :=
          mul_le_mul (abs_le_of_integral_eq_zero hh hM hh0 _) (hΘM _) (abs_nonneg _)
            (by positivity)
      _ ≤ (M * (1 + ‖F p.1 p.2‖ + ‖F p.1 t‖)) * M := by
          rw [add_assoc]
          gcongr
      _ = _ := by ring
  have hg𝒢 : ∀ s, Measurable[MeasurableSpace.comap X MeasurableSpace.pi] fun ω ↦ g ω s := by
    intro s
    have h1 : Measurable[MeasurableSpace.comap X MeasurableSpace.pi] X := comap_measurable X
    exact (hh.continuous.measurable.comp ((measurable_pi_apply s).comp h1)).mul_const _
  have hae := integral_ae_eq_condExp h𝒢le hgm hgi hg𝒢
  set Z' := P[fun ω ↦ ∫ s, g ω s ∂ν | MeasurableSpace.comap X MeasurableSpace.pi]
  have hZ'm : Measurable[MeasurableSpace.comap X MeasurableSpace.pi] Z' :=
    stronglyMeasurable_condExp.measurable
  have hind : IndepFun (fun ω ↦ F ω t) X P := indepFun_apply_residual hΞ hlaw hFs t
  have hind2 : IndepFun (fun ω ↦ F ω t) Z' P := by
    rw [IndepFun_iff_Indep] at hind ⊢
    exact indep_of_indep_of_le_right hind hZ'm.comap_le
  have hind3 : IndepFun (fun ω ↦ (h (F ω t) : ℂ)) (fun ω ↦ q (Z' ω)) P :=
    hind2.comp (φ := fun w ↦ (h w : ℂ)) (ψ := q)
      (Complex.measurable_ofReal.comp hh.continuous.measurable) hq
  have e : ∫ ω, (h (F ω t) : ℂ) * q (∫ s, h (F ω s - Ξ s t * F ω t) * Θ s ∂ν) ∂P =
      ∫ ω, (h (F ω t) : ℂ) * q (Z' ω) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with ω hω
    rw [← hω]
  have h1 : AEStronglyMeasurable (fun ω ↦ (h (F ω t) : ℂ)) P :=
    (Complex.measurable_ofReal.comp
      (hh.continuous.measurable.comp (hFs t))).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun ω ↦ q (Z' ω)) P :=
    (hq.comp (hZ'm.mono h𝒢le le_rfl)).aestronglyMeasurable
  rw [e, hind3.integral_fun_mul_eq_mul_integral h1 h2, integral_complex_ofReal,
    show ∫ ω, h (F ω t) ∂P = 0 from
      ((hasLaw_apply_stdComplexGaussian hΞ hlaw t).integral_comp
        hh.continuous.aestronglyMeasurable).trans hh0]
  simp

end Observable

/-! ### The variance bound -/

section Variance

variable {T : Type*} [MeasurableSpace T] {ν : Measure T} [IsFiniteMeasure ν]

/-- A nonnegative bounded measurable function is integrable for a finite measure. -/
private lemma integrable_of_nonneg_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {B : ℝ} (hf : Measurable f) (h0 : ∀ a, 0 ≤ f a)
    (hB : ∀ a, f a ≤ B) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_of_nonneg (h0 a)]
  exact hB a

/-- If `0 ≤ f ≤ 1` has integral at most `ε`, then `∫ √f ≤ √(ν(T) ε)`. -/
private lemma integral_sqrt_le {f : T → ℝ} (hf : Measurable f) (h0 : ∀ y, 0 ≤ f y)
    (h1 : ∀ y, f y ≤ 1) {ε : ℝ} (hfε : ∫ y, f y ∂ν ≤ ε) :
    ∫ y, √(f y) ∂ν ≤ √(ν.real Set.univ * ε) := by
  have hi : Integrable (fun y ↦ √(f y)) ν :=
    integrable_of_nonneg_of_le hf.sqrt (fun _ ↦ Real.sqrt_nonneg _)
      fun y ↦ Real.sqrt_le_one.2 (h1 y)
  have h2 : (fun y ↦ √(f y) ^ 2) = f := funext fun y ↦ Real.sq_sqrt (h0 y)
  have h3 := sq_integral_le_measureReal_mul hi
    (by rw [h2]; exact integrable_of_nonneg_of_le hf h0 h1)
  rw [h2] at h3
  exact Real.le_sqrt_of_sq_le (h3.trans (mul_le_mul_of_nonneg_left hfε measureReal_nonneg))

/-- For a symmetric kernel `0 ≤ k ≤ 1` with rows of integral at most `ε`, the integral of
`k(y, y') (√k(x, y) + √k(x, y'))` is at most `2 ε √(ν(T) ε)`. -/
private lemma integral_kernel_mul_sqrt_le {k : T → T → ℝ} (hkm : Measurable (Function.uncurry k))
    (hk0 : ∀ x y, 0 ≤ k x y) (hk1 : ∀ x y, k x y ≤ 1) (hks : ∀ x y, k x y = k y x) {ε : ℝ}
    (hε : 0 ≤ ε) (hk : ∀ x, ∫ y, k x y ∂ν ≤ ε) (x : T) :
    ∫ q : T × T, k q.1 q.2 * (√(k x q.1) + √(k x q.2)) ∂(ν.prod ν) ≤
      2 * ε * √(ν.real Set.univ * ε) := by
  set R := √(ν.real Set.univ * ε)
  have hs1 : ∀ x y, √(k x y) ≤ 1 := fun x y ↦ Real.sqrt_le_one.2 (hk1 x y)
  have hkx : Measurable (k x) := hkm.comp (measurable_const.prodMk measurable_id)
  have hr : ∫ y, √(k x y) ∂ν ≤ R := integral_sqrt_le hkx (hk0 x) (hk1 x) (hk x)
  have hkp : Measurable fun q : T × T ↦ k q.1 q.2 := hkm
  have hi : ∀ π : T × T → T, Measurable π →
      Integrable (fun q : T × T ↦ k q.1 q.2 * √(k x (π q))) (ν.prod ν) := fun π hπ ↦
    integrable_of_nonneg_of_le (B := 1) (hkp.mul (hkx.comp hπ).sqrt)
      (fun _ ↦ mul_nonneg (hk0 _ _) (Real.sqrt_nonneg _)) fun _ ↦
      (mul_le_mul (hk1 _ _) (hs1 _ _) (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have i1 := hi Prod.fst measurable_fst
  have i2 := hi Prod.snd measurable_snd
  have hr1 : Integrable (fun y ↦ √(k x y) * ε) ν :=
    (integrable_of_nonneg_of_le hkx.sqrt (fun _ ↦ Real.sqrt_nonneg _) (hs1 x)).mul_const ε
  have b : ∫ y, √(k x y) * ε ∂ν ≤ ε * R := by
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left hr hε
  have b1 : ∫ q : T × T, k q.1 q.2 * √(k x q.1) ∂(ν.prod ν) ≤ ε * R := by
    rw [integral_prod _ i1]
    refine (integral_mono i1.integral_prod_left hr1 fun u ↦ ?_).trans b
    change ∫ u', k u u' * √(k x u) ∂ν ≤ √(k x u) * ε
    rw [integral_mul_const, mul_comm]
    exact mul_le_mul_of_nonneg_left (hk u) (Real.sqrt_nonneg _)
  have b2 : ∫ q : T × T, k q.1 q.2 * √(k x q.2) ∂(ν.prod ν) ≤ ε * R := by
    rw [integral_prod_symm _ i2]
    refine (integral_mono i2.integral_prod_right hr1 fun u' ↦ ?_).trans b
    change ∫ u, k u u' * √(k x u') ∂ν ≤ √(k x u') * ε
    rw [integral_mul_const, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    simp_rw [hks _ u']
    exact hk u'
  simp_rw [mul_add]
  rw [integral_add i1 i2]
  linarith

/-- Bounds for the integrals of a symmetric kernel `k` with small rows, against `√k`. -/
theorem integral_kernel_bound {k : T → T → ℝ} (hkm : Measurable (Function.uncurry k))
    (hk0 : ∀ x y, 0 ≤ k x y) (hk1 : ∀ x y, k x y ≤ 1) (hks : ∀ x y, k x y = k y x) {ε : ℝ}
    (hε : 0 ≤ ε) (hk : ∀ x, ∫ y, k x y ∂ν ≤ ε) :
    ∫ z : (T × T) × (T × T), k z.1.1 z.1.2 * k z.2.1 z.2.2 *
        (√(k z.1.1 z.2.1) + √(k z.1.1 z.2.2) + √(k z.1.2 z.2.1) + √(k z.1.2 z.2.2))
        ∂((ν.prod ν).prod (ν.prod ν)) ≤
      4 * ε ^ 2 * ν.real Set.univ * √(ν.real Set.univ * ε) := by
  set V := ν.real Set.univ
  set R := √(V * ε)
  have : 0 ≤ V := measureReal_nonneg
  have : 0 ≤ R := Real.sqrt_nonneg _
  have hs1 : ∀ x y, √(k x y) ≤ 1 := fun x y ↦ Real.sqrt_le_one.2 (hk1 x y)
  have hkx : ∀ x, Measurable (k x) := fun x ↦ hkm.comp (measurable_const.prodMk measurable_id)
  have hkp : Measurable fun q : T × T ↦ k q.1 q.2 := hkm
  have hin := integral_kernel_mul_sqrt_le (ν := ν) hkm hk0 hk1 hks hε hk
  set f : (T × T) × (T × T) → ℝ := fun z ↦ k z.1.1 z.1.2 * k z.2.1 z.2.2 *
    (√(k z.1.1 z.2.1) + √(k z.1.1 z.2.2) + √(k z.1.2 z.2.1) + √(k z.1.2 z.2.2)) with hf
  have hfm : Measurable f := by
    have hr' : ∀ a b : (T × T) × (T × T) → T, Measurable a → Measurable b →
        Measurable fun z ↦ √(k (a z) (b z)) := fun a b ha hb ↦ (hkm.comp (ha.prodMk hb)).sqrt
    exact ((hkp.comp measurable_fst).mul (hkp.comp measurable_snd)).mul
      ((((hr' _ _ (by fun_prop) (by fun_prop)).add (hr' _ _ (by fun_prop) (by fun_prop))).add
        (hr' _ _ (by fun_prop) (by fun_prop))).add (hr' _ _ (by fun_prop) (by fun_prop)))
  have hfi : Integrable f ((ν.prod ν).prod (ν.prod ν)) := by
    refine integrable_of_nonneg_of_le (B := 1 * 4) hfm (fun z ↦ ?_) fun z ↦ ?_
    · exact mul_nonneg (mul_nonneg (hk0 _ _) (hk0 _ _)) (by positivity)
    · refine mul_le_mul
        ((mul_le_mul (hk1 _ _) (hk1 _ _) (hk0 _ _) zero_le_one).trans_eq (one_mul 1))
        ?_ (by positivity)
        zero_le_one
      linarith [hs1 z.1.1 z.2.1, hs1 z.1.1 z.2.2, hs1 z.1.2 z.2.1, hs1 z.1.2 z.2.2]
  have hkpi : Integrable (fun p : T × T ↦ k p.1 p.2) (ν.prod ν) :=
    integrable_of_nonneg_of_le hkp (fun _ ↦ hk0 _ _) fun _ ↦ hk1 _ _
  have hktot : ∫ p : T × T, k p.1 p.2 ∂(ν.prod ν) ≤ V * ε := by
    rw [integral_prod _ hkpi]
    refine (integral_mono hkpi.integral_prod_left (integrable_const ε) hk).trans_eq ?_
    rw [integral_const, smul_eq_mul]
  change ∫ z, f z ∂_ ≤ _
  rw [integral_prod _ hfi]
  have hout : ∀ p : T × T, ∫ q, f (p, q) ∂(ν.prod ν) ≤ k p.1 p.2 * (4 * ε * R) := by
    intro p
    have hi : ∀ x, Integrable (fun q : T × T ↦ k q.1 q.2 * (√(k x q.1) + √(k x q.2)))
        (ν.prod ν) := by
      intro x
      refine integrable_of_nonneg_of_le (B := 1 * 2) (hkp.mul
        (((hkx x).comp measurable_fst).sqrt.add ((hkx x).comp measurable_snd).sqrt))
        (fun q ↦ ?_) fun q ↦ ?_
      · exact mul_nonneg (hk0 _ _) (by positivity)
      · refine mul_le_mul (hk1 _ _) ?_ (by positivity) zero_le_one
        linarith [hs1 x q.1, hs1 x q.2]
    have e : ∀ q : T × T, f (p, q) = k p.1 p.2 * (k q.1 q.2 * (√(k p.1 q.1) + √(k p.1 q.2)) +
        k q.1 q.2 * (√(k p.2 q.1) + √(k p.2 q.2))) := fun q ↦ by
      simp only [hf]
      ring
    simp_rw [e]
    rw [integral_const_mul, integral_add (hi _) (hi _)]
    refine mul_le_mul_of_nonneg_left ?_ (hk0 _ _)
    linarith [hin p.1, hin p.2]
  refine (integral_mono hfi.integral_prod_left (hkpi.mul_const _) hout).trans ?_
  rw [integral_mul_const]
  refine (mul_le_mul_of_nonneg_right hktot (by positivity)).trans_eq ?_
  ring

variable {Θ : T → ℝ} (hΘ : Measurable Θ) {h : ℂ → ℝ} (hh : ContDiff ℝ 2 h) {M : ℝ}
  (hM : ∀ x, ‖fderiv ℝ h x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 h x‖ ≤ M)
  (hh0 : ∫ x, h x ∂stdComplexGaussian = 0) (hΘM : ∀ t, |Θ t| ≤ M)
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → T → ℂ}
  (hF : Measurable (Function.uncurry F)) {Ξ : T → T → ℂ} (hΞ : ∀ t, Ξ t t = 1)
  (hlaw : ∀ (n : ℕ) (t : Fin n → T), HasLaw (fun ω j ↦ F ω (t j))
    (properComplexGaussianMeasure 0 (Matrix.of fun j k ↦ Ξ (t j) (t k))) P)

include hh hM hh0 in
/-- The size of the increments. -/
theorem abs_increment_product_le (ξ a b : ℂ) :
    |h a * (h b - h (b - ξ * a))| ≤ M ^ 2 * ‖ξ‖ * (‖a‖ * (1 + ‖a‖)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have h1 : |h b - h (b - ξ * a)| ≤ M * ‖ξ‖ * ‖a‖ := by
    refine (abs_sub_le_of_bound hh hM _ _).trans ?_
    rw [sub_sub_cancel, norm_mul, mul_assoc]
  rw [abs_mul]
  refine (mul_le_mul (abs_le_of_integral_eq_zero hh hM hh0 a) h1 (abs_nonneg _)
    (by positivity)).trans_eq ?_
  ring

omit [MeasurableSpace T] [IsProbabilityMeasure P] in
include hh hM hh0 hΞ hlaw in
/-- The covariance of two increments `h(F t)(h(F t') - h(F t' - Ξ(t',t) F t))`. -/
theorem abs_covariance_increments_le {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdec : ∀ (X : Ω → Fin 4 → ℂ) (S : Matrix (Fin 4) (Fin 4) ℂ), S.PosSemidef →
      (∀ i, S i i = 1) → HasLaw X (properComplexGaussianMeasure 0 S) P →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → ‖S 0 2‖ ≤ κ → ‖S 0 3‖ ≤ κ → ‖S 1 2‖ ≤ κ → ‖S 1 3‖ ≤ κ →
      ∀ G H : ℂ × ℂ → ℝ,
        (∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |G 0| ≤ 1 →
        (∀ x y, |H x - H y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |H 0| ≤ 1 →
        |covariance (fun ω ↦ G (X ω 0, X ω 1)) (fun ω ↦ H (X ω 2, X ω 3)) P| ≤ C₀ * √κ)
    (p q : T × T) :
    |covariance
        (fun ω ↦ h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1)))
        (fun ω ↦ h (F ω q.1) * (h (F ω q.2) - h (F ω q.2 - Ξ q.2 q.1 * F ω q.1))) P| ≤
      M ^ 4 * C₀ * (‖Ξ p.1 p.2‖ * ‖Ξ q.1 q.2‖ * (√‖Ξ p.1 q.1‖ + √‖Ξ p.1 q.2‖ +
        √‖Ξ p.2 q.1‖ + √‖Ξ p.2 q.2‖)) := by
  have hp := posSemidef_of_hasLaw hΞ hlaw
  have hk1 := norm_le_one_of_posSemidef hΞ hp
  have hks : ∀ x y, ‖Ξ x y‖ = ‖Ξ y x‖ := fun x y ↦ by
    rw [conj_of_posSemidef hp x y, Complex.norm_conj]
  set g : T × T → Ω → ℝ := fun p ω ↦
    h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1))
  change |covariance (g p) (g q) P| ≤ _
  have hprodb := abs_increment_product_le hh hM hh0
  have : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have hrhs : 0 ≤ M ^ 4 * C₀ * (‖Ξ p.1 p.2‖ * ‖Ξ q.1 q.2‖ * (√‖Ξ p.1 q.1‖ + √‖Ξ p.1 q.2‖ +
      √‖Ξ p.2 q.1‖ + √‖Ξ p.2 q.2‖)) := by positivity
  set a := M ^ 2 * ‖Ξ p.2 p.1‖ with ha
  set b := M ^ 2 * ‖Ξ q.2 q.1‖ with hb
  have hzero : ∀ p : T × T, M ^ 2 * ‖Ξ p.2 p.1‖ = 0 → g p = 0 := by
    intro p h0
    funext ω
    have := hprodb (Ξ p.2 p.1) (F ω p.1) (F ω p.2)
    rw [h0, zero_mul] at this
    exact abs_nonpos_iff.1 this
  rcases eq_or_ne a 0 with ha0 | ha0
  · rw [hzero p ha0, covariance_zero_left, abs_zero]
    exact hrhs
  rcases eq_or_ne b 0 with hb0 | hb0
  · rw [hzero q hb0, covariance_zero_right, abs_zero]
    exact hrhs
  have hapos : 0 < a := lt_of_le_of_ne (by positivity) ha0.symm
  have hbpos : 0 < b := lt_of_le_of_ne (by positivity) hb0.symm
  set N : ℂ → ℝ → ℂ × ℂ → ℝ := fun ξ c x ↦ h x.1 * (h x.2 - h (x.2 - ξ * x.1)) / c with hN
  have hNg : ∀ ξ : ℂ, 0 < M ^ 2 * ‖ξ‖ → ∀ x y : ℂ × ℂ,
      |N ξ (M ^ 2 * ‖ξ‖) x - N ξ (M ^ 2 * ‖ξ‖) y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖ := by
    intro ξ hξ x y
    simp only [hN]
    rw [← sub_div, abs_div, abs_of_pos hξ, div_le_iff₀ hξ, mul_comm _ (M ^ 2 * ‖ξ‖)]
    exact abs_product_sub_le hh hM hh0 ξ x y
  have hN0 : ∀ (ξ : ℂ) (c : ℝ), |N ξ c 0| ≤ 1 := fun ξ c ↦ by
    simp [hN]
  have hgN : ∀ p : T × T, M ^ 2 * ‖Ξ p.2 p.1‖ ≠ 0 → g p = fun ω ↦
      M ^ 2 * ‖Ξ p.2 p.1‖ * N (Ξ p.2 p.1) (M ^ 2 * ‖Ξ p.2 p.1‖) (F ω p.1, F ω p.2) := by
    intro p h0
    funext ω
    simp only [hN, g]
    rw [mul_div_cancel₀ _ h0]
  set u : Fin 4 → T := ![p.1, p.2, q.1, q.2]
  set S : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ Ξ (u i) (u j)
  set κ := max (max ‖Ξ p.1 q.1‖ ‖Ξ p.1 q.2‖) (max ‖Ξ p.2 q.1‖ ‖Ξ p.2 q.2‖)
  have h02 : ‖Ξ p.1 q.1‖ ≤ κ := le_max_of_le_left (le_max_left _ _)
  have h03 : ‖Ξ p.1 q.2‖ ≤ κ := le_max_of_le_left (le_max_right _ _)
  have h12 : ‖Ξ p.2 q.1‖ ≤ κ := le_max_of_le_right (le_max_left _ _)
  have h13 : ‖Ξ p.2 q.2‖ ≤ κ := le_max_of_le_right (le_max_right _ _)
  have hd := hdec (fun ω j ↦ F ω (u j)) S (hp 4 u) (fun i ↦ hΞ _) (hlaw 4 u) κ
    ((norm_nonneg _).trans h02) (max_le (max_le (hk1 _ _) (hk1 _ _))
      (max_le (hk1 _ _) (hk1 _ _))) h02 h03 h12 h13
    (N (Ξ p.2 p.1) a) (N (Ξ q.2 q.1) b) (hNg _ hapos) (hN0 _ _) (hNg _ hbpos) (hN0 _ _)
  have hsq : √κ ≤ √‖Ξ p.1 q.1‖ + √‖Ξ p.1 q.2‖ + √‖Ξ p.2 q.1‖ + √‖Ξ p.2 q.2‖ := by
    set s := √‖Ξ p.1 q.1‖ + √‖Ξ p.1 q.2‖ + √‖Ξ p.2 q.1‖ + √‖Ξ p.2 q.2‖
    have hs0 : 0 ≤ s := by positivity
    have key : ∀ c : ℝ, 0 ≤ c → √c ≤ s → c ≤ s ^ 2 := fun c hc h ↦ by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg c) h 2
      rwa [Real.sq_sqrt hc] at this
    refine Real.sqrt_le_iff.2 ⟨hs0, max_le (max_le ?_ ?_) (max_le ?_ ?_)⟩ <;>
      refine key _ (norm_nonneg _) ?_ <;>
      linarith [Real.sqrt_nonneg ‖Ξ p.1 q.1‖, Real.sqrt_nonneg ‖Ξ p.1 q.2‖,
        Real.sqrt_nonneg ‖Ξ p.2 q.1‖, Real.sqrt_nonneg ‖Ξ p.2 q.2‖]
  rw [hgN p ha0, hgN q hb0]
  change |covariance (fun ω ↦ a * N (Ξ p.2 p.1) a (F ω p.1, F ω p.2))
    (fun ω ↦ b * N (Ξ q.2 q.1) b (F ω q.1, F ω q.2)) P| ≤ _
  rw [covariance_const_mul_left, covariance_const_mul_right, abs_mul a, abs_mul b,
    abs_of_pos hapos, abs_of_pos hbpos]
  change |covariance (fun ω ↦ N (Ξ p.2 p.1) a (F ω p.1, F ω p.2))
    (fun ω ↦ N (Ξ q.2 q.1) b (F ω q.1, F ω q.2)) P| ≤ C₀ * √κ at hd
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hd.trans (mul_le_mul_of_nonneg_left hsq hC₀)) hbpos.le) hapos.le).trans_eq ?_
  rw [ha, hb, hks p.2, hks q.2]
  ring

omit [IsProbabilityMeasure P] in
include hh hF in
/-- The increments `h(F t)(h(F s) - h(F s - Ξ(s,t) F t))` are jointly measurable. -/
theorem measurable_increment_product (hΞm : Measurable (Function.uncurry Ξ)) :
    Measurable fun q : Ω × (T × T) ↦ h (F q.1 q.2.1) *
      (h (F q.1 q.2.2) - h (F q.1 q.2.2 - Ξ q.2.2 q.2.1 * F q.1 q.2.1)) := by
  have h1 : Measurable fun q : Ω × (T × T) ↦ F q.1 q.2.1 :=
    hF.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun q : Ω × (T × T) ↦ F q.1 q.2.2 :=
    hF.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have h3 : Measurable fun q : Ω × (T × T) ↦ Ξ q.2.2 q.2.1 :=
    hΞm.comp ((measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd))
  have hhm := hh.continuous.measurable
  exact (hhm.comp h1).mul ((hhm.comp h2).sub (hhm.comp (h2.sub (h3.mul h1))))

omit [IsProbabilityMeasure P] in
include hh hM hh0 hΘM hF hΞ hlaw in
/-- The weighted increments `Θ Θ h(F t)(h(F s) - h(F s - Ξ(s,t) F t))` are square integrable,
with second moments bounded uniformly in `(t, s)`. -/
private lemma memLp_weighted_increment_product (hΞm : Measurable (Function.uncurry Ξ))
    (p : T × T) :
    let G : Ω → ℝ := fun ω ↦ Θ p.1 * Θ p.2 *
      (h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1)))
    MemLp G 2 P ∧ ∫ ω, G ω ^ 2 ∂P ≤ 2 * (M ^ 8 *
      ((∫ w, ‖w‖ ^ 2 ∂stdComplexGaussian) + ∫ w, ‖w‖ ^ 4 ∂stdComplexGaussian)) := by
  intro G
  have hk1 := norm_le_one_of_posSemidef hΞ (posSemidef_of_hasLaw hΞ hlaw)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  set D : Ω → ℝ := fun ω ↦ M ^ 8 * (‖F ω p.1‖ ^ 2 + ‖F ω p.1‖ ^ 4)
  have hDi : Integrable D P := ((integrable_norm_apply_pow hΞ hlaw p.1 2).add
    (integrable_norm_apply_pow hΞ hlaw p.1 4)).const_mul _
  have hGb : ∀ ω, |G ω| ≤ M ^ 4 * (‖F ω p.1‖ + ‖F ω p.1‖ ^ 2) := by
    intro ω
    have h1 : |h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1))| ≤
        M ^ 2 * (‖F ω p.1‖ * (1 + ‖F ω p.1‖)) := by
      refine (abs_increment_product_le hh hM hh0 _ _ _).trans ?_
      gcongr
      exact mul_le_of_le_one_right (by positivity) (hk1 _ _)
    simp only [G, abs_mul] at h1 ⊢
    calc _ ≤ M * M * (M ^ 2 * (‖F ω p.1‖ * (1 + ‖F ω p.1‖))) := by
          gcongr
          exacts [hΘM _, hΘM _]
      _ = _ := by ring
  have hGsq : ∀ ω, G ω ^ 2 ≤ 2 * D ω := by
    intro ω
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (hGb ω) 2
    rw [sq_abs] at h1
    refine h1.trans ?_
    have h2 : (‖F ω p.1‖ + ‖F ω p.1‖ ^ 2) ^ 2 ≤
        2 * (‖F ω p.1‖ ^ 2 + ‖F ω p.1‖ ^ 4) := by
      nlinarith [sq_nonneg (‖F ω p.1‖ - ‖F ω p.1‖ ^ 2)]
    calc _ = M ^ 8 * (‖F ω p.1‖ + ‖F ω p.1‖ ^ 2) ^ 2 := by ring
      _ ≤ M ^ 8 * (2 * (‖F ω p.1‖ ^ 2 + ‖F ω p.1‖ ^ 4)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by simp only [D]; ring
  have hm : AEStronglyMeasurable G P :=
    (((measurable_increment_product hh hF hΞm).comp
      (measurable_id.prodMk measurable_const)).const_mul (Θ p.1 * Θ p.2)).aestronglyMeasurable
  have hG2 : Integrable (fun ω ↦ G ω ^ 2) P := by
    refine (hDi.const_mul 2).mono' (hm.pow 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hGsq ω
  refine ⟨(memLp_two_iff_integrable_sq hm).2 hG2,
    (integral_mono hG2 (hDi.const_mul 2) hGsq).trans_eq ?_⟩
  simp only [D]
  rw [integral_const_mul, integral_const_mul, integral_add (integrable_norm_apply_pow hΞ hlaw p.1 2)
    (integrable_norm_apply_pow hΞ hlaw p.1 4), integral_norm_apply_pow hΞ hlaw,
    integral_norm_apply_pow hΞ hlaw]

include hΘ hh hM hh0 hΘM hF hΞ hlaw in
/-- The double integral which approximates `E[h(F t) (Z - Z^t)]` has small variance. -/
theorem variance_double_integral_le (hΞm : Measurable (Function.uncurry Ξ)) {ε : ℝ}
    (hε : 0 ≤ ε) (hk : ∀ t, ∫ s, ‖Ξ t s‖ ∂ν ≤ ε) {C₀ : ℝ} (hC₀ : 0 ≤ C₀)
    (hdec : ∀ (X : Ω → Fin 4 → ℂ) (S : Matrix (Fin 4) (Fin 4) ℂ), S.PosSemidef →
      (∀ i, S i i = 1) → HasLaw X (properComplexGaussianMeasure 0 S) P →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1 → ‖S 0 2‖ ≤ κ → ‖S 0 3‖ ≤ κ → ‖S 1 2‖ ≤ κ → ‖S 1 3‖ ≤ κ →
      ∀ G H : ℂ × ℂ → ℝ,
        (∀ x y, |G x - G y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |G 0| ≤ 1 →
        (∀ x y, |H x - H y| ≤ (1 + ‖x‖ + ‖y‖) ^ 2 * ‖x - y‖) → |H 0| ≤ 1 →
        |covariance (fun ω ↦ G (X ω 0, X ω 1)) (fun ω ↦ H (X ω 2, X ω 3)) P| ≤ C₀ * √κ) :
    let Q : Ω → ℝ := fun ω ↦ ∫ p : T × T, Θ p.1 * Θ p.2 *
      (h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1))) ∂(ν.prod ν)
    MemLp Q 2 P ∧ variance Q P ≤
      M ^ 8 * C₀ * (4 * ε ^ 2 * ν.real Set.univ * √(ν.real Set.univ * ε)) := by
  intro Q
  have hp := posSemidef_of_hasLaw hΞ hlaw
  have hk1 := norm_le_one_of_posSemidef hΞ hp
  have hks : ∀ x y, ‖Ξ x y‖ = ‖Ξ y x‖ := fun x y ↦ by
    rw [conj_of_posSemidef hp x y, Complex.norm_conj]
  set g : T × T → Ω → ℝ := fun p ω ↦
    h (F ω p.1) * (h (F ω p.2) - h (F ω p.2 - Ξ p.2 p.1 * F ω p.1))
  set G : Ω → T × T → ℝ := fun ω p ↦ Θ p.1 * Θ p.2 * g p ω
  have hGm : Measurable (Function.uncurry G) :=
    (((hΘ.comp (measurable_fst.comp measurable_snd)).mul
      (hΘ.comp (measurable_snd.comp measurable_snd)))).mul
      (measurable_increment_product hh hF hΞm)
  have hmem := memLp_weighted_increment_product (P := P) hh hM hh0 hΘM hF hΞ hlaw hΞm
  obtain ⟨hQ2, -, hvar⟩ := variance_integral_of_bound (P := P) (m := ν.prod ν) hGm
    (fun p ↦ (hmem p).1) fun p ↦ (hmem p).2
  change MemLp Q 2 P at hQ2
  change variance Q P = _ at hvar
  refine ⟨hQ2, ?_⟩
  -- the covariances
  have hcovb := abs_covariance_increments_le (P := P) (F := F) hh hM hh0 hΞ hlaw hC₀ hdec
  set f : (T × T) × (T × T) → ℝ := fun z ↦ ‖Ξ z.1.1 z.1.2‖ * ‖Ξ z.2.1 z.2.2‖ *
    (√‖Ξ z.1.1 z.2.1‖ + √‖Ξ z.1.1 z.2.2‖ + √‖Ξ z.1.2 z.2.1‖ + √‖Ξ z.1.2 z.2.2‖)
  have hfm : Measurable f := by
    have hn : Measurable fun q : T × T ↦ ‖Ξ q.1 q.2‖ := hΞm.norm
    have hr' : ∀ a b : (T × T) × (T × T) → T, Measurable a → Measurable b →
        Measurable fun z ↦ √‖Ξ (a z) (b z)‖ := fun a b ha hb ↦ (hn.comp (ha.prodMk hb)).sqrt
    exact ((hn.comp measurable_fst).mul (hn.comp measurable_snd)).mul
      ((((hr' _ _ (by fun_prop) (by fun_prop)).add (hr' _ _ (by fun_prop) (by fun_prop))).add
        (hr' _ _ (by fun_prop) (by fun_prop))).add (hr' _ _ (by fun_prop) (by fun_prop)))
  have hfi : Integrable f ((ν.prod ν).prod (ν.prod ν)) := by
    refine Integrable.of_bound hfm.aestronglyMeasurable (1 * 4) (ae_of_all _ fun z ↦ ?_)
    have hs1 : ∀ x y, √‖Ξ x y‖ ≤ 1 := fun x y ↦ Real.sqrt_le_one.2 (hk1 x y)
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul
      ((mul_le_mul (hk1 _ _) (hk1 _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
        ?_ (by positivity) zero_le_one
    linarith [hs1 z.1.1 z.2.1, hs1 z.1.1 z.2.2, hs1 z.1.2 z.2.1, hs1 z.1.2 z.2.2]
  have hbound : ∀ z : (T × T) × (T × T),
      ‖covariance (fun ω ↦ G ω z.1) (fun ω ↦ G ω z.2) P‖ ≤ M ^ 8 * C₀ * f z := by
    intro z
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
    have hw : ∀ p : T × T, |Θ p.1 * Θ p.2| ≤ M ^ 2 := fun p ↦ by
      rw [abs_mul, sq]
      exact mul_le_mul (hΘM _) (hΘM _) (abs_nonneg _) hM0
    have e1 : ∀ p : T × T, (fun ω ↦ G ω p) = fun ω ↦ (Θ p.1 * Θ p.2) * g p ω := fun _ ↦ rfl
    rw [e1, e1, covariance_const_mul_left, covariance_const_mul_right, Real.norm_eq_abs,
      abs_mul (Θ z.1.1 * Θ z.1.2), abs_mul (Θ z.2.1 * Θ z.2.2)]
    have h1 := hcovb z.1 z.2
    change _ ≤ M ^ 4 * C₀ * f z at h1
    refine (mul_le_mul (hw _) (mul_le_mul (hw _) h1 (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq ?_
    ring
  rw [hvar]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hfi.const_mul _) (ae_of_all _ hbound)).trans ?_
  rw [integral_const_mul]
  have : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact integral_kernel_bound (k := fun x y ↦ ‖Ξ x y‖) hΞm.norm (fun _ _ ↦ norm_nonneg _) hk1
    hks hε hk

end Variance

end RandomZeros
