import AbsoluteHodgeHeights.Defs.WeilHeight
import AbsoluteHodgeHeights.Defs.HodgeAndTensors
import AbsoluteHodgeHeights.Proofs.WeilHeightSum
import AbsoluteHodgeHeights.Proofs.ArchimedeanBounds
import AbsoluteHodgeHeights.Proofs.NonVacuity
import AbsoluteHodgeHeights.Proofs.ProjectorHodgeNorm
import AbsoluteHodgeHeights.Proofs.CurveAndComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Formal Statements for *Absolute Hodge Tensors on Abelian Varieties Satisfy Degree-Free Height Bounds*

Every theorem docstring cites the corresponding result or proof step in the paper.
All published refereed inputs (`Del70`, `Del82`, `Bla94`, `And96`, `Sch13`, `BMS18`, `CK19`,
`PdJ95`) and open in-paper geometric bridges enter transparently as explicit Lean hypotheses
and structures (no custom declarations are postulated).
-/

namespace AbsoluteHodgeHeights

/-! ### Section 2: Tensor Normalization and Reduction to a Fixed Bertini Curve Family -/

/-- **Section 2.1 — Galois descent** (also the descent clause of Theorem 1.1):
If the `ℓ`-adic étale realization `τ_et` at a single prime `ℓ` is invariant under
`Gal(ℚ̄/F)` for a subfield `F ⊇ E_0(b)`, then `τ_dR` is `Gal(ℚ̄/F)`-invariant and hence
its coordinates in the fixed algebraic frame lie in `F`. -/
theorem section2_galois_descent
    (R : AbsoluteHodgeRealizations) (τ : R.V_AH)
    (h_et_inv : ∀ g : R.G, R.actEt g (R.ev_et τ) = R.ev_et τ) :
    R.inSubfield (R.ev_dR τ) :=
  section2_galois_descent_proved R τ h_et_inv

/-- **Section 2.1 — Conjugate Hodge norm invariance**:
If `τ` and its `σ`-conjugate `τ^σ` satisfy `conj τ = τ ∧ C_Weil τ = τ` and
`conj τ^σ = τ^σ ∧ C_Weil τ^σ = τ^σ`, and their polarization contractions agree
(`Q(τ^σ, τ^σ) = Q(τ, τ)`), then `‖τ^σ‖_Hod = ‖τ‖_Hod`. -/
theorem section2_conjugate_hodge_norm_invariance
    (P Pσ : PolarizedHodgeData) (τ : P.V) (τσ : Pσ.V)
    (hτ : P.FixedByConjAndWeil τ) (hτσ : Pσ.FixedByConjAndWeil τσ)
    (hQ : Pσ.Q τσ τσ = P.Q τ τ) :
    Pσ.hodgeNorm τσ = P.hodgeNorm τ :=
  section2_conjugate_hodge_norm_invariance_proved P Pσ τ τσ hτ hτσ hQ

/-- **Section 2.2 — Pure weight-`0` tensor word balancing**:
For any pure weight-`0` tensor word `H^{⊗ a} ⊗ (H^∨)^{⊗ b_0}(m)` (`a - b_0 = 2m`),
converting `m` factors of `H` to `H^∨(-1)` (when `m ≥ 0`) or `-m` factors of `H^∨` to
`H(1)` (when `m < 0`) yields a balanced endomorphism space `End(H^{⊗ l})` with
`l = (a + b_0) / 2`, satisfying `a - m = l`, `b_0 + m = l`, and `2 * l = a + b_0`. -/
theorem section2_weight_zero_balancing (w : TensorWord) (hw : w.weight = 0) :
    ((w.a : ℤ) - w.m = (w.balancedDegree : ℤ)) ∧
    ((w.b₀ : ℤ) + w.m = (w.balancedDegree : ℤ)) ∧
    (2 * w.balancedDegree = w.a + w.b₀) :=
  section2_weight_zero_balancing_proved w hw

/-- **Section 2.3 — Bertini Hard-Lefschetz pairing retraction**:
If `j : H_A →ₗ[K] H_C` pulls back the curve pairing `P_C` to `κ • P_A` (`κ ≠ 0`),
where `P_A` is induced by the Hard-Lefschetz isomorphism `L : H_A ≃ₗ[K] (H_A →ₗ[K] K)`,
then the retraction `q := κ⁻¹ • L⁻¹ ∘ₗ pairingAdjoint P_C j` satisfies `q ∘ₗ j = LinearMap.id`. -/
theorem section2_bertini_pairing_retraction
    {K : Type} [Field K] {H_A H_C : Type}
    [AddCommGroup H_A] [Module K H_A] [AddCommGroup H_C] [Module K H_C]
    (j : H_A →ₗ[K] H_C)
    (P_C : H_C →ₗ[K] (H_C →ₗ[K] K))
    (L : H_A ≃ₗ[K] (H_A →ₗ[K] K))
    (κ : K) (hκ : κ ≠ 0)
    (h_pullback : ∀ α β : H_A, P_C (j α) (j β) = κ * L α β) :
    (κ⁻¹ • (L.symm.toLinearMap.comp (pairingAdjoint P_C j))).comp j = LinearMap.id :=
  section2_bertini_pairing_retraction_proved j P_C L κ hκ h_pullback

/-- **Section 2.3 — Balanced endomorphism recovery on the Bertini curve**:
Whenever `q ∘ₗ j = id`, lifting `u ∈ End(H_A^{⊗ l})` to `ũ := j^{⊗ l} ∘ u ∘ q^{⊗ l}`
on `H_C^{⊗ l}` satisfies `q^{⊗ l} ∘ ũ ∘ j^{⊗ l} = u` identically. -/
theorem section2_bertini_tensor_recovery
    {K : Type} [CommRing K] {H_A H_C : Type}
    [AddCommGroup H_A] [Module K H_A] [AddCommGroup H_C] [Module K H_C]
    (j : H_A →ₗ[K] H_C) (q : H_C →ₗ[K] H_A) (hqj : q.comp j = LinearMap.id)
    (l : ℕ) (u : Module.End K (TensorPow K H_A l)) :
    (tensorPowMap q l).comp ((liftBalancedEnd j q l u).comp (tensorPowMap j l)) = u :=
  section2_bertini_tensor_recovery_proved j q hqj l u

/-- **Section 2.3 — Integral denominator tracking under Bertini lift**:
If `N • u` preserves `L_A^{⊗ l}`, `c_j • j` maps `L_A` into `L_C`, and `c_q • q` maps
`L_C` into `L_A`, then `(c_j * c_q)^l * N • ũ` preserves `L_C^{⊗ l}`. -/
theorem section2_bertini_denominator_tracking
    {K : Type} [CommRing K] {H_A H_C : Type}
    [AddCommGroup H_A] [Module K H_A] [AddCommGroup H_C] [Module K H_C]
    (j : H_A →ₗ[K] H_C) (q : H_C →ₗ[K] H_A)
    (L_A : Submodule ℤ H_A) (L_C : Submodule ℤ H_C)
    (c_j c_q N l : ℕ)
    (hj : ∀ x ∈ L_A, (c_j : ℤ) • j x ∈ L_C)
    (hq : ∀ y ∈ L_C, (c_q : ℤ) • q y ∈ L_A)
    (u : Module.End K (TensorPow K H_A l))
    (hu : ∀ t ∈ latticeTensorPow L_A l, (N : ℤ) • u t ∈ latticeTensorPow L_A l) :
    ∀ t ∈ latticeTensorPow L_C l,
      (((c_j * c_q) ^ l * N : ℕ) : ℤ) • liftBalancedEnd j q l u t ∈ latticeTensorPow L_C l :=
  section2_bertini_denominator_tracking_proved j q L_A L_C c_j c_q N l hj hq u hu

/-! ### Section 3: Rational `p`-Adic Comparison for Motivated Cycles (Lemma 3.1) -/

/-- **Section 3 — Top-degree trace uniqueness** (proof of Lemma 3.1):
Two linear functionals on a 1-dimensional space (such as `H^{2d}(X)`) that agree on a
nonzero generator (the `d`-th cup power of a very ample class) are identical. -/
theorem lemma3_1_top_trace_unique
    {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (v₀ : V) (hspan : ∀ v : V, ∃ c : K, v = c • v₀)
    (tr₁ tr₂ : V →ₗ[K] K) (h_agree : tr₁ v₀ = tr₂ v₀) :
    tr₁ = tr₂ :=
  lemma3_1_top_trace_unique_proved v₀ hspan tr₁ tr₂ h_agree

/-- **Section 3 — Gysin pushforward compatibility from Poincaré duality adjunction**
(proof of Lemma 3.1):
If comparison maps intertwine pullback `f^*` and nondegenerate Poincaré duality pairings,
they automatically intertwine the adjoint Gysin pushforward `f_*`. -/
theorem lemma3_1_pushforward_adjunction
    {K : Type} [CommRing K] {X_et Y_et X_dR Y_dR : Type}
    [AddCommGroup X_et] [Module K X_et] [AddCommGroup Y_et] [Module K Y_et]
    [AddCommGroup X_dR] [Module K X_dR] [AddCommGroup Y_dR] [Module K Y_dR]
    (Φ_X : X_et →ₗ[K] X_dR) (Φ_Y : Y_et ≃ₗ[K] Y_dR)
    (pull_et : Y_et →ₗ[K] X_et) (pull_dR : Y_dR →ₗ[K] X_dR)
    (push_et : X_et →ₗ[K] Y_et) (push_dR : X_dR →ₗ[K] Y_dR)
    (pairX_et : X_et → X_et → K) (pairX_dR : X_dR → X_dR → K)
    (pairY_et : Y_et → Y_et → K) (pairY_dR : Y_dR → Y_dR → K)
    (h_pull : ∀ y, Φ_X (pull_et y) = pull_dR (Φ_Y y))
    (h_pairX : ∀ x₁ x₂, pairX_dR (Φ_X x₁) (Φ_X x₂) = pairX_et x₁ x₂)
    (h_pairY : ∀ y₁ y₂, pairY_dR (Φ_Y y₁) (Φ_Y y₂) = pairY_et y₁ y₂)
    (h_adj_et : ∀ x y, pairY_et (push_et x) y = pairX_et x (pull_et y))
    (h_adj_dR : ∀ x y, pairY_dR (push_dR x) y = pairX_dR x (pull_dR y))
    (h_nondeg : ∀ y₁ y₂ : Y_dR, (∀ z : Y_dR, pairY_dR y₁ z = pairY_dR y₂ z) → y₁ = y₂) :
    Φ_Y.toLinearMap.comp push_et = push_dR.comp Φ_X :=
  lemma3_1_pushforward_adjunction_proved Φ_X Φ_Y pull_et pull_dR push_et push_dR
    pairX_et pairX_dR pairY_et pairY_dR h_pull h_pairX h_pairY h_adj_et h_adj_dR h_nondeg

/-- **Section 3 — Inverse Lefschetz operator compatibility** (proof of Lemma 3.1):
A comparison map intertwining invertible Lefschetz operators `L_et` and `L_dR` intertwines
their inverses `L_et⁻¹` and `L_dR⁻¹`. -/
theorem lemma3_1_inv_lefschetz_comm
    {K : Type} [CommRing K] {V_et W_et V_dR W_dR : Type}
    [AddCommGroup V_et] [Module K V_et] [AddCommGroup W_et] [Module K W_et]
    [AddCommGroup V_dR] [Module K V_dR] [AddCommGroup W_dR] [Module K W_dR]
    (Φ_V : V_et →ₗ[K] V_dR) (Φ_W : W_et →ₗ[K] W_dR)
    (L_et : V_et ≃ₗ[K] W_et) (L_dR : V_dR ≃ₗ[K] W_dR)
    (hL : Φ_W.comp L_et.toLinearMap = L_dR.toLinearMap.comp Φ_V) :
    Φ_V.comp L_et.symm.toLinearMap = L_dR.symm.toLinearMap.comp Φ_W :=
  lemma3_1_inv_lefschetz_comm_proved Φ_V Φ_W L_et L_dR hL

/-- **Section 3 — Motivated-cycle closure preservation** (proof of Lemma 3.1):
Any relation `R_rel` preserved by `ℚ`-linear combinations, algebraic cycles, pullbacks,
pushforwards, cup products, and inverse Lefschetz operators holds on every motivated cycle
generated by them. -/
theorem lemma3_1_motivated_closure
    {BaseCycle Pull Push Cup InvL V_et V_dR : Type}
    [Add V_et] [SMul ℚ V_et] [Add V_dR] [SMul ℚ V_dR]
    (R_rel : V_et → V_dR → Prop)
    (algEt : BaseCycle → V_et) (algDR : BaseCycle → V_dR)
    (pullEt : Pull → V_et → V_et) (pullDR : Pull → V_dR → V_dR)
    (pushEt : Push → V_et → V_et) (pushDR : Push → V_dR → V_dR)
    (cupEt : Cup → V_et → V_et → V_et) (cupDR : Cup → V_dR → V_dR → V_dR)
    (invLEt : InvL → V_et → V_et) (invLDR : InvL → V_dR → V_dR)
    (hAdd : ∀ x₁ y₁ x₂ y₂, R_rel x₁ y₁ → R_rel x₂ y₂ → R_rel (x₁ + x₂) (y₁ + y₂))
    (hSmul : ∀ (r : ℚ) x y, R_rel x y → R_rel (r • x) (r • y))
    (hAlg : ∀ c, R_rel (algEt c) (algDR c))
    (hPull : ∀ f x y, R_rel x y → R_rel (pullEt f x) (pullDR f y))
    (hPush : ∀ f x y, R_rel x y → R_rel (pushEt f x) (pushDR f y))
    (hCup : ∀ op x₁ y₁ x₂ y₂, R_rel x₁ y₁ → R_rel x₂ y₂ → R_rel (cupEt op x₁ x₂) (cupDR op y₁ y₂))
    (hInvL : ∀ op x y, R_rel x y → R_rel (invLEt op x) (invLDR op y))
    (e : MotivatedExpr BaseCycle Pull Push Cup InvL) :
    R_rel
      (evalMotivated algEt pullEt pushEt cupEt invLEt e)
      (evalMotivated algDR pullDR pushDR cupDR invLDR e) :=
  lemma3_1_motivated_closure_proved R_rel algEt algDR pullEt pullDR pushEt pushDR
    cupEt cupDR invLEt invLDR hAdd hSmul hAlg hPull hPush hCup hInvL e

/-- **Lemma 3.1 — Rational `B_dR`-comparison for `ũ`** (Section 3):
Derives `compA^{⊗ l}`-intertwining of `u_et` and `u_dR` from `lemma3_1_motivated_closure`,
derives `q`-compatibility `compA ∘ q_et = q_dR ∘ compC` from `lemma3_1_inv_lefschetz_comm`
and `comp_push`, and concludes that `compC^{⊗ l}` intertwines `ũ_et` and `ũ_dR` on
`End(H^1(C_b)^{⊗ l})` over `B_dR`. -/
theorem lemma3_1_rational_comparison
    {K : Type} [Field K] [Algebra ℚ K] (I : RationalComparisonInput K) :
    (tensorPowMap I.compC.toLinearMap I.l).comp
        (liftBalancedEnd I.j_et I.q_et I.l I.u_et) =
      (liftBalancedEnd I.j_dR I.q_dR I.l I.u_dR).comp
        (tensorPowMap I.compC.toLinearMap I.l) :=
  lemma3_1_rational_comparison_proved I

/-! ### Section 4: Integral Log-de Rham Control and Proper Level-`3`/`4` Denominator Bounds -/

/-- **Section 4.1 — Integral `E_1`-degeneration from torsion-freeness** (proof of Lemma 4.1):
If `d : M →ₗ[R] N` vanishes after composition with an injective `R`-linear map `ι : N →ₗ[R] N_K`,
then `d = 0` integrally over `R`. -/
theorem lemma4_1_e1_degeneration_integral
    {R : Type} [CommRing R] {M N N_K : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup N_K] [Module R N_K]
    (d : M →ₗ[R] N) (ι : N →ₗ[R] N_K)
    (hι : Function.Injective ι)
    (h_gen : ι.comp d = 0) :
    d = 0 :=
  lemma4_1_e1_degeneration_integral_proved d ι hι h_gen

/-- **Section 4.1 — Lattice descent via `K ∩ 𝒪_{C_p} = R`** (proof of Lemma 4.1):
If a `K`-matrix preserves the `𝒪_{C_p}`-lattice (all entries lie in `𝒪_{C_p}`) and
`K ∩ 𝒪_{C_p} = R`, then every entry lies in `R` and defines an integral `R`-matrix. -/
theorem lemma4_1_lattice_descent_OCp
    {K : Type} [Field K] (inR : Subring K) (inOCp : K → Prop)
    (h_inter : ∀ x : K, inOCp x → x ∈ inR)
    {d : ℕ} (A : Matrix (Fin d) (Fin d) K)
    (hA : ∀ i j : Fin d, inOCp (A i j)) :
    ∃ A_R : Matrix (Fin d) (Fin d) inR, ∀ i j : Fin d, (A_R i j : K) = A i j :=
  lemma4_1_lattice_descent_OCp_proved inR inOCp h_inter A hA

/-- **Lemma 4.1 — Exact integral log-de Rham preservation** (Section 4.1):
Lifts the compatible pair `(c N · ũ_et, c N · ũ_dR)` via BKF full faithfulness, specializes
via the literal Fontaine map `θ` to deduce entrywise `𝒪_{C_p}`-integrality with zero
`(ζ_p - 1)` loss at every prime `p ≥ 2`, and descends via `K ∩ 𝒪_{C_p} = R` to an integral
`R`-endomorphism of `L_𝒳^{⊗ l}`. -/
theorem lemma4_1_integral_log_dR_preservation (B : StableCurveBKFInput) :
    ∃ M_R : Matrix (Fin B.d) (Fin B.d) B.inR,
      ∀ i j : Fin B.d, (M_R i j : B.K) = B.matrixOfXi B.u_Xi i j :=
  lemma4_1_integral_log_dR_preservation_proved B

/-- **Section 4.2 — Level-`3`/`4` universal prime coverage** (proof of Proposition 4.2):
For every rational prime `p`, either `m = 3` (`p ≠ 3`) or `m = 4` (`p = 3`) is coprime to `p`,
so at least one of the level-`3` or level-`4` covers is invertible at every finite place `v | p`. -/
theorem prop4_2_level34_prime_coverage (p : ℕ) (hp : Nat.Prime p) :
    ∃ m : ℕ, (m = 3 ∨ m = 4) ∧ Nat.Coprime m p :=
  prop4_2_level34_prime_coverage_proved p hp

/-- **Proposition 4.2 — Uniform finite-place estimate** (Section 4.2):
Given integral lattice preservation at `v` (Lemma 4.1) and the cleared level-`3`/`4`
coordinate data (`PdJ95` + cleared comparison bridge), chooses `m ∈ {3, 4}` coprime to `p`,
divides by the positive local factors `|c_1 N|_v` and `|X_0|_v^{c_2}`, and derives
`max(1, ‖τ_dR‖_v) ≤ |c_1 N|_v⁻¹ · H_v(b)^{c_2}`. -/
theorem prop4_2_uniform_finite_bound
    (E : NumberFieldPlaces) (L : Level34CoverInput E)
    (p : ℕ) (hp : Nat.Prime p) (v : E.VFin) (hv : v ∈ E.placesOver p)
    (h_int : L.latticeIntegral v) :
    max 1 (L.tau_fin v) ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ :=
  prop4_2_uniform_finite_bound_proved E L p hp v hv h_int

/-- **Section 4.2 — Finite-place weighted Weil height sum**:
Summing the local weighted logarithms of `prop4_2_uniform_finite_bound` over any finite
set `S` of primes cancels `[E : ℚ]` identically and gives
`finHeightSum E S tau_fin ≤ log(c_1 N) + c_2 · weilHeight E S H_fin H_arch` with zero
dependence on `[E : ℚ]`. -/
theorem section4_finite_height_sum
    (E : NumberFieldPlaces) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L : Level34CoverInput E) (H_arch : E.VArch → ℝ)
    (h_int : ∀ p ∈ S, ∀ v ∈ E.placesOver p, L.latticeIntegral v) :
    finHeightSum E S L.tau_fin ≤
      Real.log ((L.c₁ * L.N : ℕ) : ℝ) + (L.c₂ : ℝ) * weilHeight E S L.H_fin H_arch :=
  section4_finite_height_sum_proved E S hS L H_arch h_int

/-! ### Section 5: Archimedean Boundary Growth and Completion of the Proofs -/

/-- **Section 5 — Radial Gronwall polynomial growth** (proof of Proposition 5.1):
Along radial segments from `r ∈ (0, 1/2]` to `1/2`, `exp(K · log(1 / (2r))) ≤ r^{-K}`. -/
theorem prop5_1_radial_gronwall_poly (r K : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ (1 : ℝ) / 2)
    (hK : 0 ≤ K) :
    Real.exp (K * Real.log (1 / (2 * r))) ≤ r ^ (-K) :=
  prop5_1_radial_gronwall_poly_proved r K hr₀ hr₁ hK

/-- **Section 5 — Siegel upper-half-plane Poincaré distance bound** (proof of Proposition 5.1):
On a shrunk punctured polydisk `0 < t_i ≤ 1/2` with universal-cover lifts
`Im ζ_i = (1 / 2π) log(1 / t_i)` and bounded real parts `|x_i - x₀_i| ≤ M`, there exists
`C_1 > 0` depending only on the chart parameters `(y₀, M, D_compact, L_S)` such that the
Siegel distance bound is at most `C_1 * (1 + ∑ i, log(1 + |log t_i|))`. -/
theorem prop5_1_siegel_poincare_distance
    (a : ℕ) (x₀ y₀ : Fin a → ℝ) (hy₀ : ∀ i, 0 < y₀ i)
    (M D_compact L_S : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D_compact) (hL : 0 ≤ L_S) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (x t : Fin a → ℝ),
        (∀ i, |x i - x₀ i| ≤ M) →
        (∀ i, 0 < t i) →
        (∀ i, t i ≤ (1 : ℝ) / 2) →
        L_S * (D_compact + ∑ i : Fin a,
          poincareUpperBound (x i) ((1 / (2 * Real.pi)) * Real.log (1 / t i)) (x₀ i) (y₀ i)) ≤
        C₁ * (1 + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|)) :=
  prop5_1_siegel_poincare_distance_proved a x₀ y₀ hy₀ M D_compact L_S hM hD hL

/-- **Section 5 — Log-to-polynomial and SNC vanishing-order domination** (proof of Proposition 5.1):
(1) For `0 < r ≤ 1`, `1 + |log r| ≤ r⁻¹`;
(2) For `0 < t_i ≤ 1` and `m_i ≥ 1`, `∏ t_i⁻¹ ≤ (∏ t_i^{m_i})⁻¹`. -/
theorem prop5_1_log_to_poly_bound :
    (∀ r : ℝ, 0 < r → r ≤ 1 → 1 + |Real.log r| ≤ r⁻¹) ∧
    (∀ (a : ℕ) (t : Fin a → ℝ) (m : Fin a → ℕ),
      (∀ i, 0 < t i) → (∀ i, t i ≤ 1) → (∀ i, 1 ≤ m i) →
      (∏ i : Fin a, (t i)⁻¹) ≤ (∏ i : Fin a, (t i) ^ (m i))⁻¹) :=
  prop5_1_log_to_poly_bound_proved

/-- **Proposition 5.1 — Uniform archimedean estimate** (Section 5):
With the explicit chart-only constant
`C_∞ := archConstant c_SNC K_frame K_cartan C_dist C_frame C_cartan ≥ 1`
(independent of `[E : ℚ]` and `B`), combines the separated frame, Siegel-distance,
Cartan-transport, and SNC bounds to yield `max(1, ‖τ_dR‖_v) ≤ C_∞ · (1 + B) · H_v(b)^{C_∞}`
at every archimedean place `v | ∞`. -/
theorem prop5_1_uniform_archimedean_bound
    (c_SNC K_frame K_cartan C_dist C_frame C_cartan : ℝ)
    (hc : 1 ≤ c_SNC) (hKf : 0 ≤ K_frame) (hKc : 0 ≤ K_cartan) (hCd : 0 ≤ C_dist)
    (hCf : 1 ≤ C_frame) (hCc : 1 ≤ C_cartan) :
    let C_inf := archConstant c_SNC K_frame K_cartan C_dist C_frame C_cartan
    1 ≤ C_inf ∧
      ∀ (E : NumberFieldPlaces) (A : ArchimedeanBoundaryInput E),
        A.c_SNC = c_SNC → A.K_frame = K_frame → A.K_cartan = K_cartan →
        A.C_dist = C_dist → A.C_frame = C_frame → A.C_cartan = C_cartan →
        ∀ v : E.VArch,
          max 1 (A.tau_arch v) ≤ C_inf * (1 + A.B) * (A.H_arch v) ^ C_inf :=
  prop5_1_uniform_archimedean_bound_proved c_SNC K_frame K_cartan C_dist C_frame C_cartan
    hc hKf hKc hCd hCf hCc

/-- **Theorem 1.1 — Universal degree-free height bound for absolute Hodge tensors** (Sections 1.1 & 5):
There exists a constant `C > 0` (`globalConstant S`), depending ONLY on the fixed stratification
parameters `S` and completely independent of the field degree `[E : ℚ]`, such that for every
number field `E`, stratum `k`, prime set `Sp`, finite-place level-`3`/`4` data `L` (with local
lattice integrality from Lemma 4.1), archimedean boundary data `A` (with matching chart parameters
and `A.B = B`), and point height `h_b ≥ 0` with `h(b') ≤ A_1(k)(1 + h_b)`:
`weilHeight E Sp L.tau_fin A.tau_arch ≤ C · (1 + h_b + log N + log(1 + B))`.
(Here `weilHeight` equals the full Weil height whenever `Sp` covers all contributing primes.)
Moreover, `Gal(ℚ̄/F)`-invariance of `τ_et` at a single prime `ℓ` implies `τ_dR` descends to `F`. -/
theorem theorem1_1_universal_degree_free_height_bound
    (S : StratumHeightBound) :
    (∃ C : ℝ, 0 < C ∧
      ∀ (E : NumberFieldPlaces) (k : Fin S.numStrata)
        (Sp : Finset ℕ) (_hSp : ∀ p ∈ Sp, Nat.Prime p)
        (L : Level34CoverInput E)
        (_hc₁ : L.c₁ = S.c₁ k) (_hc₂ : L.c₂ = S.c₂ k)
        (_h_int : ∀ p ∈ Sp, ∀ v ∈ E.placesOver p, L.latticeIntegral v)
        (A : ArchimedeanBoundaryInput E)
        (_hc_SNC : A.c_SNC = S.c_SNC k) (_hKf : A.K_frame = S.K_frame k)
        (_hKc : A.K_cartan = S.K_cartan k) (_hCd : A.C_dist = S.C_dist k)
        (_hCf : A.C_frame = S.C_frame k) (_hCc : A.C_cartan = S.C_cartan k)
        (h_b : ℝ) (_hhb_nonneg : 0 ≤ h_b)
        (_h_stratum : weilHeight E Sp L.H_fin A.H_arch ≤ S.A₁ k * (1 + h_b)),
        weilHeight E Sp L.tau_fin A.tau_arch ≤
          C * (1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B))) ∧
    (∀ (R : AbsoluteHodgeRealizations) (τ : R.V_AH),
      (∀ g : R.G, R.actEt g (R.ev_et τ) = R.ev_et τ) → R.inSubfield (R.ev_dR τ)) :=
  theorem1_1_universal_degree_free_height_bound_proved S

/-! ### Corollary 1.2: Uniform Degree-Free Height Bound for Orthogonal Hodge Projectors -/

/-- **Section 5 — Coincidence of `Q`- and `H`-orthogonal complements** (proof of Corollary 1.2):
If `W ⊆ V` is preserved by `C_Weil` (with `C_Weil(W) = W`) and by complex conjugation
(`conj(W) ⊆ W`), then `W^{⊥_Q} = W^{⊥_H}`. -/
theorem cor1_2_orthogonal_complement_coincidence
    (P : PolarizedHodgeData) (W : Set P.V)
    (hC_mem : ∀ x ∈ W, P.C_Weil x ∈ W)
    (hC_inv : ∀ x ∈ W, P.C_Weil.symm x ∈ W)
    (hconj : ∀ x ∈ W, P.conj x ∈ W) :
    P.orthoQ W = P.orthoH W :=
  cor1_2_orthogonal_complement_coincidence_proved P W hC_mem hC_inv hconj

/-- **Section 5 — Unconditional Hilbert–Schmidt norm of an orthogonal projector** (proof of Corollary 1.2):
For any finite-dimensional complex inner product space `V` and any subspace `W ≤ V`,
the orthogonal projector `e_W := orthoProjEnd W` is self-adjoint and idempotent, its
Hilbert–Schmidt norm squared equals `Module.finrank ℂ W`, and
`‖e_W‖_HS = √(finrank W) ≤ √(finrank V)`. -/
theorem cor1_2_orthogonal_projector_hs_norm
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (W : Submodule ℂ V) :
    (LinearMap.adjoint (orthoProjEnd W) = orthoProjEnd W) ∧
    ((orthoProjEnd W).comp (orthoProjEnd W) = orthoProjEnd W) ∧
    (hilbertSchmidtNormSq (orthoProjEnd W) = (Module.finrank ℂ W : ℝ)) ∧
    (hilbertSchmidtNorm (orthoProjEnd W) = Real.sqrt (Module.finrank ℂ W : ℝ)) ∧
    (hilbertSchmidtNorm (orthoProjEnd W) ≤ Real.sqrt (Module.finrank ℂ V : ℝ)) :=
  cor1_2_orthogonal_projector_hs_norm_proved W

/-- **Corollary 1.2 — Uniform degree-free height bound for orthogonal Hodge projectors**
(Sections 1.1 & 5):
Chains Theorem 1.1 with `cor1_2_orthogonal_projector_hs_norm`: there exists `C' > 0`
depending ONLY on `(S, finrank V)` — independent of BOTH the field degree `[E : ℚ]`
AND the varying sub-Hodge structure `W ≤ V` — such that whenever `A.B = ‖e_W‖_HS`,
`weilHeight E Sp L.tau_fin A.tau_arch ≤ C' · (1 + h_b + log N)`. -/
theorem corollary1_2_orthogonal_projector_height_bound
    (S : StratumHeightBound)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (E : NumberFieldPlaces) (k : Fin S.numStrata)
        (Sp : Finset ℕ) (_hSp : ∀ p ∈ Sp, Nat.Prime p)
        (L : Level34CoverInput E)
        (_hc₁ : L.c₁ = S.c₁ k) (_hc₂ : L.c₂ = S.c₂ k)
        (_h_int : ∀ p ∈ Sp, ∀ v ∈ E.placesOver p, L.latticeIntegral v)
        (W : Submodule ℂ V)
        (A : ArchimedeanBoundaryInput E)
        (_hB_proj : A.B = hilbertSchmidtNorm (orthoProjEnd W))
        (_hc_SNC : A.c_SNC = S.c_SNC k) (_hKf : A.K_frame = S.K_frame k)
        (_hKc : A.K_cartan = S.K_cartan k) (_hCd : A.C_dist = S.C_dist k)
        (_hCf : A.C_frame = S.C_frame k) (_hCc : A.C_cartan = S.C_cartan k)
        (h_b : ℝ) (_hhb_nonneg : 0 ≤ h_b)
        (_h_stratum : weilHeight E Sp L.H_fin A.H_arch ≤ S.A₁ k * (1 + h_b)),
        weilHeight E Sp L.tau_fin A.tau_arch ≤
          C' * (1 + h_b + Real.log (L.N : ℝ)) :=
  corollary1_2_orthogonal_projector_height_bound_of S
    (theorem1_1_universal_degree_free_height_bound S).1

/-! ### Non-Vacuity Witnesses -/

/-- **Non-vacuity of all input packages**: Every structure hypothesis introduced in
`Defs/WeilHeight.lean` and `Defs/HodgeAndTensors.lean` is unconditionally inhabited
(including `NumberFieldPlaces` of any positive degree `d ≥ 1`). -/
theorem nonvacuity_all_packages (d : ℕ) (hd : 0 < d) :
    (∃ E : NumberFieldPlaces, E.deg = d) ∧
    Nonempty AbsoluteHodgeRealizations ∧
    Nonempty PolarizedHodgeData ∧
    Nonempty (RationalComparisonInput ℚ) ∧
    Nonempty StableCurveBKFInput ∧
    (∀ E : NumberFieldPlaces, Nonempty (Level34CoverInput E)) ∧
    (∀ E : NumberFieldPlaces, Nonempty (ArchimedeanBoundaryInput E)) ∧
    Nonempty StratumHeightBound :=
  nonvacuity_all_packages_proved d hd

end AbsoluteHodgeHeights
