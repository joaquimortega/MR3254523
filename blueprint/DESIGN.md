# Detailed design of the proofs (coordinator, 2026-12-23). Source for the module files.

General facts used everywhere (vendored): MMO.lemma13_holomorphic (φ = φ(z) + Re H + O(1) on D^K(z), H holomorphic), MMO.oscillation_small, MMO.lemma19a, MMO.appendix_peak
(P(η)=1, polynomial decay of any order), MMO.appendix_claim (f(η)=0, f'(η)=1), MMO.corollary3, MMO.massRadius_smul_comparison, WeightedFock.lemma2_7, lemma2_7_tail, massRadius_rpow_mul_exp_le,
exists_exp_neg_mul_rpow_le, exists_cutoff, IsBergmanKernel API. All constants depend only on Cd, so everything applies to (Lφ, Lμ), L > 0, with the same constants.

## K. Kernel (Prop 2.9)
K1. IsRegularization (φ + log ρ) μ Φ' Cd' A: ANALYSIS.md. K2. Decay for a continuous φ' with IsRegularization φ' μ Φ' Cd' A (copy of lemma3_3, norm_sq_le_exp_neg_psi, theorem1_1 of WeightedFock).
K3. IsFockKernel φ μ K ↔ IsBergmanKernel (φ + log ρ) K (up to the order of variables / conjugation). Existence, uniqueness, hermitian symmetry, continuity. Existence of a basis (F² is separable and infinite dimensional: peak × polynomials).

## S. Fock systems: u : ℕ → ℂ → ℂ, constant B
(S1) u n ∈ F²; (S2) ‖Σ_{finite} b_n u_n‖² ≤ BΣ|b_n|²; (S3) every f ∈ F² is Σ b_n u_n(z) (HasSum) with Σ|b_n|² ≤ B‖f‖². K = Σ u_n(z) conj u_n(w).
- (b) upper: |Σ b_n u_n(z)|² ≤ C e^{2φ}BΣ|b|² for finite sums ⇒ Σ|u_n(z)|² ≤ CBe^{2φ(z)}. Lower: (S3) for the peak function.
- dist²(u(z), ℂu(w)) = K(z,z)(1-|θ|²) = sup{|f(z)|² : f=Σb_nu_n, f(w)=0, Σ|b|²≤1}. Lower bound c·min(1,|z-w|/ρ(z))²: f(ζ)=P_z(ζ)(ζ-w)/max(ρ(z),|z-w|). Upper bound C(|z-w|/ρ)²: Schwarz lemma for f e^{-H}.
- (c): Δlog K = 4 dist²(u'(z), ℂu(z))/K(z,z); same with f(z)=0, |f'(z)|; lower by appendix_claim, upper by Cauchy.
- (d): f = K(·,z), oscillation_small, (b).  [The paper uses (2.5), which is false for φ not smooth: MR2538941, item 5.]
Bases: B = 1 (Parseval). Frames: Bessel + duality for (S2); T bounded, T* bounded below ⇒ (S3) with the dual frame (Def 1.4).

## F. Frames
u_n = k_{p_n}. Sampling upper inequality with f = k_ζ ⇒ #{n : p_n ∈ D^r(ζ)} ≤ N(Cs, r). Sum version of Lemma 2.7 for sequences with bounded counting: Σ_n g(p_n) ≤ C∫g dσ for g slowly varying.
Decay of K_frame: split d(z,λ) ≥ ½d(z,w) or d(w,λ) ≥ ½d(z,w) (paper). Existence of Λ_L with uniform constant: maximal δρ-separated set, oscillation_small.

## G. Gaussian analytic functions
G1. a.s. locally uniform convergence of Σ a_n u_n: Hilbert space L²(disc) valued independent series, Doob/Kolmogorov, mean value. Hypothesis: Σ|u_n|² locally bounded.
G2. law of (f(z_1),…,f(z_k)) = properComplexGaussianMeasure 0 (K(z_i,z_j)) (partial sums: affine image; continuity of the Gaussian measure in the covariance).
G3. Poincaré-Lelong for entire f ≢ 0. G4. Edelman-Kostlan (Fubini, E log|f(z)| = ½ log K + const). G5. simple zeros a.s. (Wronskian W = f₀'u_n - f₀u_n'; on u_n(z) ≠ 0 a double zero forces W(z)=0,
a_n = -f₀(z)/u_n(z): countable set if W ≢ 0; if W ≡ 0 then f₀ = c u_n and a_n = -c). Measurability of n(ψ), n(U).

## C. Covariance of logarithms: ¼Σ_{n≥1}|θ|^{2n}/n²
R=|ξ|², S independent Exp(1), t=|θ|². Averaging the argument: E[log|η| | ξ] = ½E_S log max(tR,(1-t)S), and E_S log max(r,cS) = log r + ∫_0^∞ e^{-(r/c)e^x}dx.
E[log R e^{-sR}] = (-γ-log(1+s))/(1+s). u = 1/(1+e^x/c): Cov(log R, log max(R,cS)) = Var(log R) + ∫_0^{1-t} log u/(1-u) du = Σt^n/n², with Var(log R) = -∫_0^1 log u/(1-u)du = π²/6.

## V. Mean and variance
1.2(a): |E n(ψ,L) - (2π)⁻¹∫ψdμ| = (4πL)⁻¹|∫Δψ(log K_L(z,z) - 2Lφ)|. 1.3 upper: Schur, ∫e^{-cd^ε}dm ≤ Cρ². 1.2(b): ΣE(...)² < ∞.
1.3 lower, a = Δψ, κ = |θ|²: every ∬aaκ^m ≥ 0 (κ^m = Σ_I F_I(z)conj F_I(w)). Fix n. ∬aaκ^n = ∫a²I_n - ½∬(a(z)-a(w))²κ^n.
 I_n = ∫κ^n dw ≥ cρ²/n since κ ≥ 1-C(|z-w|/ρ)². Far part |z-w| ≥ ρ(z)/4: ≤ C q^{n-1}∫a²ρ², q < 1. Near part: ≤ (C/n²)∫ρ⁴ sup_{D(z,ρ/4)}|∇a|² (κ^n ≤ e^{-cn|z-w|²/ρ²}).
 Local: ρ²sup_{D(z,ρ/4)}|∇a|² ≤ C_k(ρ⁻²∫_{D(z,ρ/2)}a² + A_k²ρ^{2k}) (Taylor polynomial, equivalence of norms on polynomials of degree < k on the unit disc).
 Fubini: ∫ρ⁴sup|∇a|² ≤ C_k∫a²ρ² + C_aL^{-γ(2k+2)}; ∫a²ρ_L² ≥ c_aL^{-2/γ}. Choose k (γ), n, L.

## N. CLT (corrected Theorem 4.1), general finite measure space (T,ν), unit Gaussian field, any filter
As in ANALYSIS.md with these changes: h_δ(x) = g_δ(|x|²), g_δ(s) = ½log s for s ≥ δ², and for s < δ² the second Taylor polynomial of ½log at δ²: h_δ is C² with bounded gradient and Hessian, r_δ = log|x| - h_δ is supported in |x| ≤ δ.
(With a merely Lipschitz h, h(y)-h(y-ξx) is not Lipschitz with constant O(|ξ|).) Hypotheses for ν-a.e. s: c∫|Ξ(s,t)|dν(t) ≤ ∬|Ξ|²ΘΘ and sup∫|Ξ| → 0.
Var ≥ ¼∬|Ξ|²ΘΘ. |φ'+tφ| ≤ C(|t|ε^{1/4} + t²ε^{1/2}).
1.7: ν = m on supp ψ, Θ = Δψ/2π; ∬aa|θ|² = ∫a²I - ½∬(a(z)-a(w))²|θ|² ≥ c/L - C/L².

## P. Potential theory on discs
P1. φ(w) = Poisson integral of φ on ∂D at w - ∫_D G(w,z)dμ(z) (MMO.lemma13_decomposition, Mathlib circleAverage_poissonKernel_smul_log). P2. log|g(w)| ≤ Poisson integral of log|g| (Poisson-Jensen).
P3. Theorem 5.4 for doubling weights and for log|f|: verify it for harmonic functions (Möbius change of variables + mean value) and for log|z-a|, then Fubini.

## D. Large deviations (§5)
5.2 lower tail, for every Fock system with decay: N ≃ Lμ(D) separated points in D, σ = I + A with row sums ≤ ½, σ = BB*, ζ = B⁻¹ξ iid (paper).
5.2 upper tail for frames: event A (paper), with "some λ" instead of "all λ".
5.2 upper tail for EVERY system (new; the paper says in §6 that it could not prove it for bases): cover D by ≤ CLμ(D) discs D_L(z_j); on each, φ_L = φ_L(z_j) + Re H_j + O(1), and Lemma 6.2 for g e^{-H_j-φ_L(z_j)},
 whose variance is ≤ C, gives probability ≤ CLμ(D)·2exp(-ce^{2δL}). So Theorem 1.5(b) and Corollary 1.6 hold for bases too.
5.3, 5.1, 1.5(b), 1.6 (with μ(∂U)=0) from the two tails, for any system.

## H. §6: Lemma 6.2 (Cauchy on the circle 2r: max|f|² ≤ 4 avg|f|², Jensen, E exp(|f|²/2σ²) ≤ 2), 6.1, 6.3, Claims 6.4-6.6, Theorem 1.8 as in the paper.
6.5: |P(ζ_j,z)-P(z_j,z)| ≤ Cδ/(1-κ)² = Cδ^{1/2}; the average of P(z_j,·) over the N-th roots is 1+O(κ^N).

## W. §7: Lemma 7.1 (constant C^{2N} missing in the paper, harmless), Theorem 1.9: disc D ⊃ U; E₁, E₂ independent; P(E₁) ≥ ½ by the union bound; P(|a-c| ≤ t) ≥ c't². τ = 2 + α/γ.

## A. Appendix: scaling to L = 1; ‖z^n‖² ≃ Γ(2n/α+1). Fast decay without Stirling: Γ(a+1,X) ≤ 2^{a+1}e^{-X/2}Γ(a+1) for n ≤ N; for n > N compare x^n with (x/y)^N y^n, y = e^M x; E_{2/α}(x) ≤ C e^{2x^{α/2}} is enough.
