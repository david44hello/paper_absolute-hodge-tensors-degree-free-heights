import AbsoluteHodgeHeights.Defs.WeilHeight
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic

/-!
# Hodge Structures, Tensor Constructions, and External Comparison Interfaces (Sections 1–5)

Defines the concrete mathematical structures and explicit external/in-paper interfaces used in
the formalization of *Absolute Hodge Tensors on Abelian Varieties Satisfy Degree-Free Height Bounds*:
- Absolute Hodge realization spaces and Galois descent (Section 2.1),
- Polarized Hodge spaces and conjugate norm invariance (Section 2.1; Corollary 1.2),
- Pure weight-`0` tensor word balancing (Section 2.2),
- Iterated tensor powers `V^{⊗ l}` and Bertini curve retractions `q ∘ j = id` (Section 2.3),
- André motivated-cycle algebra (including rational linear combinations) and Scholze
  rational `B_dR`-comparison (Section 3, Lemma 3.1),
- Integral log-de Rham / BKF `θ`-specialization (`CK19`/`BMS18`) and level-`3`/`4`
  cleared-coordinate data (`PdJ95`) (Section 4, Lemma 4.1 & Proposition 4.2),
- Separated archimedean frame-transition, Siegel-distance, Cartan-transport, and SNC
  boundary data (`Del70`) (Section 5, Proposition 5.1),
- Stratification parameters and constants for Theorem 1.1 and Corollary 1.2.

All cited foundations (`Del70`, `Del82`, `Bla94`, `And96`, `Sch13`, `BMS18`, `CK19`, `PdJ95`)
are published refereed works; unformalized geometric/analytic bridges are explicitly separated
and documented on each structure.
-/

namespace AbsoluteHodgeHeights

/-! ### Section 2.1: Absolute Hodge Realizations, Galois Descent, and Hodge Norm Invariance -/

/-- Simultaneous rational realization space of absolute Hodge classes at a fiber `𝒜_b`
with `Gal(ℚ̄/F)`-action (Section 2.1; Theorem 1.1).
External refereed input when instantiated on an abelian fiber: Deligne (`Del82`, Prop. 2.9,
Rem. 2.10, Thm. 2.11). Instantiating a geometric abelian scheme fiber into this interface
is not formalized here. -/
structure AbsoluteHodgeRealizations where
  /-- Galois group `Gal(ℚ̄/F)` acting on realizations. -/
  G : Type
  /-- Space of simultaneous rational absolute Hodge classes. -/
  V_AH : Type
  /-- `ℓ`-adic étale realization space at a chosen prime `ℓ`. -/
  V_et : Type
  /-- Algebraic de Rham realization space over `ℚ̄`. -/
  V_dR : Type
  /-- Action of `G` on absolute Hodge classes. -/
  actAH : G → V_AH → V_AH
  /-- Action of `G` on étale cohomology. -/
  actEt : G → V_et → V_et
  /-- Action of `G` on de Rham cohomology. -/
  actDR : G → V_dR → V_dR
  /-- Betti–étale realization map (injective at any single prime `ℓ`). -/
  ev_et : V_AH → V_et
  /-- de Rham realization map. -/
  ev_dR : V_AH → V_dR
  /-- Injectivity of `ev_et` (Betti–étale comparison, `Del82` Proof 2.9(b)(ii)). -/
  ev_et_inj : Function.Injective ev_et
  /-- `G`-equivariance of `ev_et`. -/
  ev_et_equiv : ∀ g x, ev_et (actAH g x) = actEt g (ev_et x)
  /-- `G`-equivariance of `ev_dR` (framed fiber defined over `F ⊇ E_0(b)`). -/
  ev_dR_equiv : ∀ g x, ev_dR (actAH g x) = actDR g (ev_dR x)
  /-- Predicate expressing that de Rham coordinates lie in the subfield `F`. -/
  inSubfield : V_dR → Prop
  /-- Galois descent for coordinates: `G`-invariant vectors have coordinates in `F`. -/
  descent : ∀ y : V_dR, (∀ g : G, actDR g y = y) → inSubfield y

/-- Polarized complex Hodge space `(V, Q, C_Weil, conj)` with Hermitian Hodge form
`H(x, y) := Q(C_Weil x, conj y)` (Sections 1.1, 2.1, and proof of Corollary 1.2). -/
structure PolarizedHodgeData where
  /-- Complex vector space `𝒯_{B,b} ⊗ ℂ`. -/
  V : Type
  [addCommGroup : AddCommGroup V]
  [moduleC : Module ℂ V]
  /-- Complex-bilinear polarization form `Q` on `V`. -/
  Q : V → V → ℂ
  /-- `Q` is additive in the first argument. -/
  Q_add_left : ∀ x y z, Q (x + y) z = Q x z + Q y z
  /-- `Q` is `ℂ`-homogeneous in the first argument. -/
  Q_smul_left : ∀ (c : ℂ) x y, Q (c • x) y = c * Q x y
  /-- `Q` is additive in the second argument. -/
  Q_add_right : ∀ x y z, Q x (y + z) = Q x y + Q x z
  /-- `Q` is `ℂ`-homogeneous in the second argument. -/
  Q_smul_right : ∀ (c : ℂ) x y, Q x (c • y) = c * Q x y
  /-- Weil operator `C_Weil` (acting as `i^{p-q}` on `(p,q)`-summands). -/
  C_Weil : V ≃ₗ[ℂ] V
  /-- Complex conjugation involution on `V` (`conj (conj x) = x`). -/
  conj : V → V
  conj_invol : ∀ x, conj (conj x) = x
  /-- Rationality of `Q`: `star (Q x y) = Q (conj x) (conj y)`. -/
  Q_conj : ∀ x y, star (Q x y) = Q (conj x) (conj y)
  /-- Positive semidefiniteness of `H(x, y) = Q(C_Weil x, conj y)` on the diagonal
  (sufficient for well-defined real Hodge norm `H(x, x).re ≥ 0`). -/
  H_nonneg : ∀ x, 0 ≤ (Q (C_Weil x) (conj x)).re

attribute [instance] PolarizedHodgeData.addCommGroup PolarizedHodgeData.moduleC

/-- The Hermitian Hodge form `H(x, y) := Q(C_Weil x, conj y)`. -/
def PolarizedHodgeData.H (P : PolarizedHodgeData) (x y : P.V) : ℂ :=
  P.Q (P.C_Weil x) (P.conj y)

/-- The polarized Hodge norm `‖τ‖_Hod := H(τ, τ)^{1/2}`. -/
noncomputable def PolarizedHodgeData.hodgeNorm (P : PolarizedHodgeData) (x : P.V) : ℝ :=
  Real.sqrt (P.H x x).re

/-- Necessary invariance conditions `conj x = x ∧ C_Weil x = x` satisfied by every real
Hodge tensor of type `(0, 0)` (note that real tensors of type `(2k, -2k)` also satisfy
`C_Weil x = x`; this predicate records only the two identities used in the norm calculation). -/
def PolarizedHodgeData.FixedByConjAndWeil (P : PolarizedHodgeData) (x : P.V) : Prop :=
  P.conj x = x ∧ P.C_Weil x = x

/-- `Q`-orthogonal complement `W^{⊥_Q} = {y | ∀ x ∈ W, Q x y = 0}`. -/
def PolarizedHodgeData.orthoQ (P : PolarizedHodgeData) (W : Set P.V) : Set P.V :=
  {y | ∀ x ∈ W, P.Q x y = 0}

/-- `H`-orthogonal complement `W^{⊥_H} = {y | ∀ x ∈ W, H x y = 0}`. -/
def PolarizedHodgeData.orthoH (P : PolarizedHodgeData) (W : Set P.V) : Set P.V :=
  {y | ∀ x ∈ W, P.H x y = 0}

/-! ### Section 2.2: Pure Weight-`0` Tensor Word Balancing -/

/-- A pure tensor word `H^{⊗ a} ⊗ (H^∨)^{⊗ b_0}(m)` (Section 2.2). -/
structure TensorWord where
  /-- Number of covariant `H` factors. -/
  a : ℕ
  /-- Number of contravariant `H^∨` factors. -/
  b₀ : ℕ
  /-- Tate twist integer `m` in `ℚ(m)`. -/
  m : ℤ

/-- Weight of `H^{⊗ a} ⊗ (H^∨)^{⊗ b_0}(m)` is `a - b_0 - 2m` (`H^1` has weight `+1`,
`H^∨` has weight `-1`, `ℚ(m)` has weight `-2m`). -/
def TensorWord.weight (w : TensorWord) : ℤ :=
  (w.a : ℤ) - (w.b₀ : ℤ) - 2 * w.m

/-- Balanced endomorphism tensor degree `l = (a + b_0) / 2` after polarization conversion
`H^∨ ≅ H(1)` (Section 2.2). -/
def TensorWord.balancedDegree (w : TensorWord) : ℕ :=
  (w.a + w.b₀) / 2

/-! ### Section 2.3: Iterated Tensor Powers and Bertini Curve Retraction -/

/-- Concrete `l`-th tensor power `V^{⊗ l}` over a commutative ring `K`, realized via Mathlib's
`PiTensorProduct K (fun _ : Fin l => V)`. -/
abbrev TensorPow (K : Type) [CommRing K] (V : Type) [AddCommGroup V] [Module K V] (l : ℕ) : Type :=
  PiTensorProduct K (fun _ : Fin l => V)

/-- Functorial `l`-th tensor power `f^{⊗ l} : V^{⊗ l} →ₗ[K] W^{⊗ l}` of a `K`-linear map `f`. -/
noncomputable def tensorPowMap {K : Type} [CommRing K] {V W : Type}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (l : ℕ) : TensorPow K V l →ₗ[K] TensorPow K W l :=
  PiTensorProduct.map (fun _ : Fin l => f)

/-- Adjoint map `j^* : H_C →ₗ[K] (H_A →ₗ[K] K)` induced by a bilinear pairing `P_C` on `H_C`
and a linear map `j : H_A →ₗ[K] H_C` (Section 2.3). -/
def pairingAdjoint {K : Type} [CommRing K] {H_A H_C : Type}
    [AddCommGroup H_A] [Module K H_A] [AddCommGroup H_C] [Module K H_C]
    (P_C : H_C →ₗ[K] (H_C →ₗ[K] K)) (j : H_A →ₗ[K] H_C) : H_C →ₗ[K] (H_A →ₗ[K] K) :=
  (LinearMap.lcomp K K j).comp P_C

/-- Balanced endomorphism lift `ũ := j^{⊗ l} ∘ u ∘ q^{⊗ l}` on `H^1(C_b)^{⊗ l}` (Section 2.3). -/
noncomputable def liftBalancedEnd {K : Type} [CommRing K] {H_A H_C : Type}
    [AddCommGroup H_A] [Module K H_A] [AddCommGroup H_C] [Module K H_C]
    (j : H_A →ₗ[K] H_C) (q : H_C →ₗ[K] H_A) (l : ℕ)
    (u : Module.End K (TensorPow K H_A l)) : Module.End K (TensorPow K H_C l) :=
  (tensorPowMap j l).comp (u.comp (tensorPowMap q l))

/-- Submodule `L^{⊗ l}` generated inside `TensorPow K V l` by pure tensors from an
integral lattice `L : Submodule ℤ V` (for tracking Betti/étale integral denominators in Section 2.3). -/
noncomputable def latticeTensorPow {K : Type} [CommRing K] {V : Type}
    [AddCommGroup V] [Module K V]
    (L : Submodule ℤ V) (l : ℕ) : Submodule ℤ (TensorPow K V l) :=
  Submodule.span ℤ
    {t : TensorPow K V l | ∃ v : Fin l → V, (∀ i, v i ∈ L) ∧ t = PiTensorProduct.tprod K v}

/-! ### Section 3: Motivated Cycle Algebra and Rational `B_dR`-Comparison (Lemma 3.1) -/

/-- Inductive presentation of a class in André's motivated cycle algebra (`And96`),
generated by algebraic cycles `[Z] = f_*(1)`, rational linear combinations (`add`, `smul`),
pullbacks, pushforwards, cup products, and inverse Lefschetz operators (Section 3, proof of Lemma 3.1). -/
inductive MotivatedExpr (BaseCycle : Type) (Pull Push Cup InvL : Type) : Type
  | algCycle : BaseCycle → MotivatedExpr BaseCycle Pull Push Cup InvL
  | add : MotivatedExpr BaseCycle Pull Push Cup InvL →
      MotivatedExpr BaseCycle Pull Push Cup InvL →
      MotivatedExpr BaseCycle Pull Push Cup InvL
  | smul : ℚ → MotivatedExpr BaseCycle Pull Push Cup InvL →
      MotivatedExpr BaseCycle Pull Push Cup InvL
  | pullback : Pull → MotivatedExpr BaseCycle Pull Push Cup InvL →
      MotivatedExpr BaseCycle Pull Push Cup InvL
  | pushforward : Push → MotivatedExpr BaseCycle Pull Push Cup InvL →
      MotivatedExpr BaseCycle Pull Push Cup InvL
  | cup : Cup → MotivatedExpr BaseCycle Pull Push Cup InvL →
      MotivatedExpr BaseCycle Pull Push Cup InvL →
      MotivatedExpr BaseCycle Pull Push Cup InvL
  | invLefschetz : InvL → MotivatedExpr BaseCycle Pull Push Cup InvL →
      MotivatedExpr BaseCycle Pull Push Cup InvL

/-- Evaluator of a motivated-cycle expression into a `ℚ`-vector space realization `V`. -/
def evalMotivated {BaseCycle Pull Push Cup InvL V : Type} [Add V] [SMul ℚ V]
    (evalAlg : BaseCycle → V)
    (evalPull : Pull → V → V)
    (evalPush : Push → V → V)
    (evalCup : Cup → V → V → V)
    (evalInvL : InvL → V → V) :
    MotivatedExpr BaseCycle Pull Push Cup InvL → V
  | .algCycle c => evalAlg c
  | .add e₁ e₂ =>
      evalMotivated evalAlg evalPull evalPush evalCup evalInvL e₁ +
        evalMotivated evalAlg evalPull evalPush evalCup evalInvL e₂
  | .smul r e => r • evalMotivated evalAlg evalPull evalPush evalCup evalInvL e
  | .pullback f e => evalPull f (evalMotivated evalAlg evalPull evalPush evalCup evalInvL e)
  | .pushforward f e => evalPush f (evalMotivated evalAlg evalPull evalPush evalCup evalInvL e)
  | .cup op e₁ e₂ =>
      evalCup op
        (evalMotivated evalAlg evalPull evalPush evalCup evalInvL e₁)
        (evalMotivated evalAlg evalPull evalPush evalCup evalInvL e₂)
  | .invLefschetz op e => evalInvL op (evalMotivated evalAlg evalPull evalPush evalCup evalInvL e)

/-- Explicit interface for Lemma 3.1 (Section 3):
- Published refereed external facts: Scholze's proper smooth `B_dR`-comparison (`Sch13`,
  Thms. 7.11 & 8.4; identified with `CK19 (6.7.2)`) and André's motivated-cycle theorem
  on abelian varieties (`And96`, Thm. 0.6.2).
- Open in-paper geometric bridges (explicitly exposed as structure fields rather than
  attributed verbatim to `Sch13`/`And96`/`Bla94`): realization of the balanced endomorphism `u`
  as a `MotivatedExpr` on `𝒜_b^{2l}` via Künneth/Poincaré duality and spreading to `ℚ̄`,
  and compatibility of Scholze's comparison on the generator operations (`evalAlg`, `evalPull`,
  `evalPush`, `evalCup`, `evalInvL`) and the Hard-Lefschetz / pushforward ingredients of `q`.
From these ingredients, Lean derives compatibility with `u` (via `lemma3_1_motivated_closure`),
compatibility with `q = κ⁻¹ • L⁻¹ ∘ push` (via `lemma3_1_inv_lefschetz_comm`), and the full
intertwining identity for `ũ = j^{⊗ l} ∘ u ∘ q^{⊗ l}`. -/
structure RationalComparisonInput (K : Type) [Field K] [Algebra ℚ K] where
  /-- Étale `H^1(𝒜_b) ⊗ B_dR`, `H^1(C_b) ⊗ B_dR`, and `H^{2g-1}(𝒜_b)(g-1) ⊗ B_dR`. -/
  H_A_et : Type
  H_C_et : Type
  H_top_et : Type
  /-- de Rham `H^1(𝒜_b) ⊗ B_dR`, `H^1(C_b) ⊗ B_dR`, and `H^{2g-1}(𝒜_b)(g-1) ⊗ B_dR`. -/
  H_A_dR : Type
  H_C_dR : Type
  H_top_dR : Type
  [addAet : AddCommGroup H_A_et] [modAet : Module K H_A_et]
  [addCet : AddCommGroup H_C_et] [modCet : Module K H_C_et]
  [addTopEt : AddCommGroup H_top_et] [modTopEt : Module K H_top_et]
  [addAdR : AddCommGroup H_A_dR] [modAdR : Module K H_A_dR]
  [addCdR : AddCommGroup H_C_dR] [modCdR : Module K H_C_dR]
  [addTopDR : AddCommGroup H_top_dR] [modTopDR : Module K H_top_dR]
  /-- Scholze comparison isomorphisms over `B_dR`. -/
  compA : H_A_et ≃ₗ[K] H_A_dR
  compC : H_C_et ≃ₗ[K] H_C_dR
  compTop : H_top_et ≃ₗ[K] H_top_dR
  /-- Bertini pullback `j = (π_1|_C)^*`, pushforward `push = (π_1|_C)_*`, and Hard-Lefschetz
  isomorphisms `L_et`, `L_dR`, with nonzero rational scaling factor `κ`. -/
  j_et : H_A_et →ₗ[K] H_C_et
  j_dR : H_A_dR →ₗ[K] H_C_dR
  push_et : H_C_et →ₗ[K] H_top_et
  push_dR : H_C_dR →ₗ[K] H_top_dR
  L_et : H_A_et ≃ₗ[K] H_top_et
  L_dR : H_A_dR ≃ₗ[K] H_top_dR
  κ : K
  /-- Functoriality of Scholze's comparison for pullback `j` (`Sch13`, Thms. 7.11 & 8.4). -/
  comp_j : compC.toLinearMap.comp j_et = j_dR.comp compA.toLinearMap
  /-- Gysin pushforward compatibility for `(π_1|_C)_*` (proved from Poincaré adjunction via
  `lemma3_1_pushforward_adjunction` once Poincaré duality is instantiated). -/
  comp_push : compTop.toLinearMap.comp push_et = push_dR.comp compC.toLinearMap
  /-- Lefschetz operator compatibility (from cup product with the ample polarization class). -/
  comp_L : compTop.toLinearMap.comp L_et.toLinearMap = L_dR.toLinearMap.comp compA.toLinearMap
  /-- Balanced tensor degree `l`. -/
  l : ℕ
  /-- Étale and de Rham realizations of the balanced Hodge endomorphism `u`. -/
  u_et : Module.End K (TensorPow K H_A_et l)
  u_dR : Module.End K (TensorPow K H_A_dR l)
  /-- Motivated-cycle presentation of `u` (open in-paper bridge combining `And96` Thm. 0.6.2,
  spreading from `ℂ` to `ℚ̄`, and Künneth/Poincaré embedding with canceling Tate twists). -/
  BaseCycle : Type
  Pull : Type
  Push : Type
  Cup : Type
  InvL : Type
  u_expr : MotivatedExpr BaseCycle Pull Push Cup InvL
  algEt : BaseCycle → Module.End K (TensorPow K H_A_et l)
  algDR : BaseCycle → Module.End K (TensorPow K H_A_dR l)
  pullEt : Pull → Module.End K (TensorPow K H_A_et l) → Module.End K (TensorPow K H_A_et l)
  pullDR : Pull → Module.End K (TensorPow K H_A_dR l) → Module.End K (TensorPow K H_A_dR l)
  pushEt : Push → Module.End K (TensorPow K H_A_et l) → Module.End K (TensorPow K H_A_et l)
  pushDR : Push → Module.End K (TensorPow K H_A_dR l) → Module.End K (TensorPow K H_A_dR l)
  cupEt : Cup → Module.End K (TensorPow K H_A_et l) → Module.End K (TensorPow K H_A_et l) →
    Module.End K (TensorPow K H_A_et l)
  cupDR : Cup → Module.End K (TensorPow K H_A_dR l) → Module.End K (TensorPow K H_A_dR l) →
    Module.End K (TensorPow K H_A_dR l)
  invLEt : InvL → Module.End K (TensorPow K H_A_et l) → Module.End K (TensorPow K H_A_et l)
  invLDR : InvL → Module.End K (TensorPow K H_A_dR l) → Module.End K (TensorPow K H_A_dR l)
  /-- Conjugation action of `compA^{⊗ l}` on `End(H_A^{⊗ l})`. -/
  hAlg : ∀ c,
    (tensorPowMap compA.toLinearMap l).comp (algEt c) =
      (algDR c).comp (tensorPowMap compA.toLinearMap l)
  hPull : ∀ f x y,
    (tensorPowMap compA.toLinearMap l).comp x = y.comp (tensorPowMap compA.toLinearMap l) →
    (tensorPowMap compA.toLinearMap l).comp (pullEt f x) =
      (pullDR f y).comp (tensorPowMap compA.toLinearMap l)
  hPush : ∀ f x y,
    (tensorPowMap compA.toLinearMap l).comp x = y.comp (tensorPowMap compA.toLinearMap l) →
    (tensorPowMap compA.toLinearMap l).comp (pushEt f x) =
      (pushDR f y).comp (tensorPowMap compA.toLinearMap l)
  hCup : ∀ op x₁ y₁ x₂ y₂,
    (tensorPowMap compA.toLinearMap l).comp x₁ = y₁.comp (tensorPowMap compA.toLinearMap l) →
    (tensorPowMap compA.toLinearMap l).comp x₂ = y₂.comp (tensorPowMap compA.toLinearMap l) →
    (tensorPowMap compA.toLinearMap l).comp (cupEt op x₁ x₂) =
      (cupDR op y₁ y₂).comp (tensorPowMap compA.toLinearMap l)
  hInvL : ∀ op x y,
    (tensorPowMap compA.toLinearMap l).comp x = y.comp (tensorPowMap compA.toLinearMap l) →
    (tensorPowMap compA.toLinearMap l).comp (invLEt op x) =
      (invLDR op y).comp (tensorPowMap compA.toLinearMap l)
  /-- `u_et` and `u_dR` are the étale and de Rham evaluations of the motivated expression `u_expr`. -/
  u_et_eq : u_et = evalMotivated algEt pullEt pushEt cupEt invLEt u_expr
  u_dR_eq : u_dR = evalMotivated algDR pullDR pushDR cupDR invLDR u_expr

attribute [instance]
  RationalComparisonInput.addAet RationalComparisonInput.modAet
  RationalComparisonInput.addCet RationalComparisonInput.modCet
  RationalComparisonInput.addTopEt RationalComparisonInput.modTopEt
  RationalComparisonInput.addAdR RationalComparisonInput.modAdR
  RationalComparisonInput.addCdR RationalComparisonInput.modCdR
  RationalComparisonInput.addTopDR RationalComparisonInput.modTopDR

/-- Constructed étale Hard-Lefschetz retraction `q_et := κ⁻¹ • L_et⁻¹ ∘ push_et`. -/
noncomputable def RationalComparisonInput.q_et {K : Type} [Field K] [Algebra ℚ K]
    (I : RationalComparisonInput K) : I.H_C_et →ₗ[K] I.H_A_et :=
  I.κ⁻¹ • (I.L_et.symm.toLinearMap.comp I.push_et)

/-- Constructed de Rham Hard-Lefschetz retraction `q_dR := κ⁻¹ • L_dR⁻¹ ∘ push_dR`. -/
noncomputable def RationalComparisonInput.q_dR {K : Type} [Field K] [Algebra ℚ K]
    (I : RationalComparisonInput K) : I.H_C_dR →ₗ[K] I.H_A_dR :=
  I.κ⁻¹ • (I.L_dR.symm.toLinearMap.comp I.push_dR)

/-! ### Section 4: Integral Log-de Rham / BKF `θ`-Specialization and Level-`3`/`4` Covers -/

/-- Explicit interface for Lemma 4.1 (Section 4.1):
Separates the paper's inputs cleanly into:
1. Scaled étale preservation `u_et` on `T_p^{⊗ l}` (Section 2.3),
2. Period-lattice `Ξ^{⊗ l}` preservation `u_Xi` over `K ⊂ B_dR^+`,
3. Rational `B_dR`-compatibility `toBdR_et u_et = toBdR_Xi u_Xi` (Lemma 3.1),
4. Plain BKF full-faithfulness lift for compatible pairs (`BMS18`, Thm. 4.28 & Rem. 4.29;
   `CK19`, §§8.2–8.5, published refereed),
5. Exact literal `θ`-specialization identifying the specialized BKF endomorphism inside
   `End(L_𝒳^{⊗ l} ⊗_R 𝒪_{C_p})` with the `K`-matrix of `u_Xi` (`CK19`, Thm. 8.7 & (8.7.1),
   published refereed — zero `(ζ_p - 1)` loss at all `p ≥ 2`),
6. Valuation-ring intersection `K ∩ 𝒪_{C_p} = R`.
Construction of the stable curve model, its free basis, and the tensor BKF functor itself
are unformalized geometric bridges. Lean proves entrywise `𝒪_{C_p}`-integrality from
(1)–(5) and descends to `End_R(L_𝒳^{⊗ l})` via (6). -/
structure StableCurveBKFInput where
  /-- Local field `K / ℚ_p`. -/
  K : Type
  [fieldK : Field K]
  /-- Valuation ring `R = 𝒪_K ⊂ K`. -/
  inR : Subring K
  /-- Ambient integral ring `𝒪_{C_p}` inside `C_p` restricted to `K`. -/
  inOCp : K → Prop
  /-- Intersection identity `K ∩ 𝒪_{C_p} = R`. -/
  K_inter_OCp : ∀ x : K, inOCp x → x ∈ inR
  /-- Rank `d = (2 a_C)^l` of the free `R`-lattice `L_𝒳^{⊗ l}`. -/
  d : ℕ
  /-- Abstract types of endomorphisms of `T_p^{⊗ l}`, `Ξ^{⊗ l}`, the `B_dR`-base change,
  the free BKF tensor power `𝔐^{⊗ l}`, and the specialized `𝒪_{C_p}`-lattice
  `L_𝒳^{⊗ l} ⊗_R 𝒪_{C_p}`. -/
  EndEt : Type
  EndXi : Type
  EndBdR : Type
  EndBKF : Type
  EndOCp : Type
  /-- Base-change embeddings into `End(H^1 ⊗ B_dR)^{⊗ l}`. -/
  toBdR_et : EndEt → EndBdR
  toBdR_Xi : EndXi → EndBdR
  /-- Scaled étale endomorphism `c N · ũ_et ∈ End_{ℤ_p}(T_p^{⊗ l})` (Section 2.3). -/
  u_et : EndEt
  /-- Scaled de Rham period-lattice endomorphism `c N · ũ_dR ∈ End_{B_dR^+}(Ξ^{⊗ l})`. -/
  u_Xi : EndXi
  /-- Rational `B_dR`-compatibility of `(c N · ũ_et, c N · ũ_dR)` (Lemma 3.1). -/
  compat_BdR : toBdR_et u_et = toBdR_Xi u_Xi
  /-- Plain BKF full-faithfulness lift for compatible pairs (`BMS18` Thm. 4.28, `CK19` §8.2). -/
  bkfLift : ∀ (e : EndEt) (x : EndXi), toBdR_et e = toBdR_Xi x → EndBKF
  /-- Literal `θ`-specialization `𝔐^{⊗ l} ⊗_{A_inf, θ} 𝒪_{C_p} = L_𝒳^{⊗ l} ⊗_R 𝒪_{C_p}`
  (`CK19` Thm. 8.7, zero `(ζ_p - 1)` loss). -/
  thetaSpec : EndBKF → EndOCp
  /-- Matrix representation of `End_{B_dR^+}(Ξ^{⊗ l})` (defined over `K`) in an `R`-basis of `L_𝒳^{⊗ l}`. -/
  matrixOfXi : EndXi → Matrix (Fin d) (Fin d) K
  /-- Matrix representation of an `𝒪_{C_p}`-lattice endomorphism in the induced `𝒪_{C_p}`-basis. -/
  matrixOfOCp : EndOCp → Matrix (Fin d) (Fin d) K
  /-- An `𝒪_{C_p}`-endomorphism of `L_𝒳^{⊗ l} ⊗_R 𝒪_{C_p}` has matrix entries in `𝒪_{C_p}`. -/
  matrixOfOCp_integral : ∀ (f : EndOCp) (i j : Fin d), inOCp (matrixOfOCp f i j)
  /-- Compatibility of `θ : A_inf → 𝒪_{C_p}` with `B_dR^+ → C_p`: specializing `bkfLift e x h`
  recovers the matrix of `x` identically (zero cyclotomic factor). -/
  thetaSpec_matrix : ∀ (e : EndEt) (x : EndXi) (h : toBdR_et e = toBdR_Xi x),
    matrixOfOCp (thetaSpec (bkfLift e x h)) = matrixOfXi x

attribute [instance] StableCurveBKFInput.fieldK

/-- Explicit cleared-coordinate interface for Proposition 4.2 (Section 4.2):
- Published refereed external fact: Pikaart–de Jong (`PdJ95`, §§2.3.3–2.3.7) provides proper
  representable abelian level-`m` covers of `ℳ̄_{a_C}` carrying universal stable curves over
  `ℤ[1/m]` whenever `m ≥ 3` is invertible at the place `v | p`.
- Open in-paper geometric bridge: construction of the graph closure `Y_m`, clearing `c_1` and
  `X_0^{c_2}` to obtain an integral bundle comparison morphism on `Y_m` sending integral
  lattice endomorphisms (from Lemma 4.1) to integral outputs (norm `≤ 1`).
From these separated local ingredients, Lean derives the level choice `m ∈ {3, 4}`,
integrality of the cleared output, division by the positive factors `|c_1 N|_v` and `|X_0|_v^{c_2}`,
and the uniform bound `max(1, ‖τ_dR‖_v) ≤ |c_1 N|_v⁻¹ · H_v(b)^{c_2}`. -/
structure Level34CoverInput (E : NumberFieldPlaces) where
  /-- Fixed clearing integer `c_1 ≥ 1` (absorbing `c_0, c` and chart integer clearings). -/
  c₁ : ℕ
  c₁_pos : 0 < c₁
  /-- Fixed `X_0`-pole exponent `c_2 ≥ 1` across affine trivializing charts and `m ∈ {3, 4}`. -/
  c₂ : ℕ
  c₂_pos : 0 < c₂
  /-- Betti denominator integer `N ≥ 1`. -/
  N : ℕ
  N_pos : 0 < N
  /-- Local coordinate height `H_v(b) = max(1, |b_1|_v, ..., |b_s|_v) ≥ 1` at finite places. -/
  H_fin : E.VFin → ℝ
  H_fin_ge_one : ∀ v, 1 ≤ H_fin v
  /-- Local `v`-adic norm `‖τ_dR‖_v` in the fixed algebraic de Rham frame. -/
  tau_fin : E.VFin → ℝ
  /-- Predicate recording that `c N · ũ_dR` preserves the stable lattice `L_𝒳^{⊗ l}`
  integrally at place `v` (discharged locally by Lemma 4.1). -/
  latticeIntegral : E.VFin → Prop
  /-- Local `v`-adic norm `x₀ = |X_0|_v` at the proper `𝒪_K`-lift to `Y_m`, satisfying
  `x₀ > 0` and `x₀ * H_v(b) = 1`. -/
  x₀ : (p : ℕ) → E.VFin → ℕ → ℝ
  /-- Local `v`-adic norm `scale_c1N = |c_1 N|_v`, satisfying
  `scale_c1N * |c_1 N|_v⁻¹ = 1`. -/
  scale_c1N : (p : ℕ) → E.VFin → ℝ
  /-- `v`-adic norm of the cleared comparison image `(c_1 N) X_0^{c_2} τ_dR` on `Y_m`. -/
  clearedNorm : (p : ℕ) → E.VFin → ℕ → ℝ
  /-- Exact reciprocity `|X_0|_v * H_v(b) = 1` at any admissible level `m ∈ {3, 4}` with `gcd(m, p) = 1`. -/
  x₀_pos : ∀ p, Nat.Prime p → ∀ v ∈ E.placesOver p, ∀ m, (m = 3 ∨ m = 4) → Nat.Coprime m p →
    0 < x₀ p v m
  x₀_mul_H : ∀ p, Nat.Prime p → ∀ v ∈ E.placesOver p, ∀ m, (m = 3 ∨ m = 4) → Nat.Coprime m p →
    x₀ p v m * H_fin v = 1
  /-- Exact reciprocity `|c_1 N|_v * padicInvAbsNat p (c_1 * N) = 1`. -/
  scale_pos : ∀ p, Nat.Prime p → ∀ v ∈ E.placesOver p, 0 < scale_c1N p v
  scale_mul_inv : ∀ p, Nat.Prime p → ∀ v ∈ E.placesOver p,
    scale_c1N p v * padicInvAbsNat p (c₁ * N) = 1
  /-- Scaling relation `|c_1 N|_v * |X_0|_v^{c_2} * ‖τ_dR‖_v ≤ clearedNorm`. -/
  scaling_rel : ∀ p, Nat.Prime p → ∀ v ∈ E.placesOver p, ∀ m, (m = 3 ∨ m = 4) → Nat.Coprime m p →
    scale_c1N p v * (x₀ p v m) ^ c₂ * tau_fin v ≤ clearedNorm p v m
  /-- Regularity of the cleared integral bundle morphism on `Y_m`: integral input
  (`latticeIntegral v` from Lemma 4.1) maps to an integral output (`clearedNorm ≤ 1`). -/
  cleared_integral : ∀ p, Nat.Prime p → ∀ v ∈ E.placesOver p, ∀ m, (m = 3 ∨ m = 4) →
    Nat.Coprime m p → latticeIntegral v → clearedNorm p v m ≤ 1

/-! ### Section 5: Archimedean Boundary Package (Proposition 5.1) -/

/-- Explicit archimedean constant `C_∞ ≥ 1` depending solely on the fixed SNC/Deligne/Siegel/Cartan
chart parameters `(c_SNC, K_frame, K_cartan, C_dist, C_frame, C_cartan)` — completely
independent of the field degree `[E : ℚ]` and the Hodge norm bound `B`. -/
noncomputable def archConstant
    (c_SNC K_frame K_cartan C_dist C_frame C_cartan : ℝ) : ℝ :=
  let K_tot := K_frame + K_cartan * C_dist
  let pref := C_frame * C_cartan * Real.exp (K_cartan * C_dist) * c_SNC ^ K_tot
  max 1 (max pref K_tot)

/-- Explicit separated archimedean interface for Proposition 5.1 (Section 5):
Separates the paper's archimedean ingredients cleanly into:
- (a) Deligne regular-singular logarithmic frame transport (`Del70`, II Prop. 5.4 & Thm. 7.9,
  published refereed; plus in-paper sector Gronwall transport): polynomial frame factor
  `frameFactor v ≤ C_frame * (∏ |t_i|⁻¹)^{K_frame}`,
- (b) Siegel upper-half-plane Schwarz-contraction distance bound (`siegelDist v ≤ C_dist * (1 + ∑ log(1 + |log |t_i||))`)
  and Cartan Hodge-metric transport (`hodgeFactor v ≤ C_cartan * exp(K_cartan * siegelDist v)`),
- (c) SNC vanishing-order comparability `(∏ |t_i|^{m_i})⁻¹ ≤ c_SNC * H_v(b)` (`m_i ≥ 1`),
- (d) Frame-to-Hodge norm transfer `tau_arch v ≤ frameFactor v * hodgeFactor v * (1 + B)`
  (using conjugate Hodge norm invariance `‖τ^σ‖_Hod = ‖τ‖_Hod ≤ B`, Section 2.1).
Lean derives the exponential-of-Siegel-distance collapse to polynomial boundary growth,
the SNC power comparison, and `max(1, ‖τ_dR‖_v) ≤ C_∞ (1 + B) H_v(b)^{C_∞}` with explicit
degree-free constant `C_∞ = archConstant ...`. -/
structure ArchimedeanBoundaryInput (E : NumberFieldPlaces) where
  /-- Polarized Hodge norm bound `B ≥ 0` (`‖τ‖_Hod ≤ B`). -/
  B : ℝ
  B_nonneg : 0 ≤ B
  /-- Local archimedean height `H_v(b) ≥ 1`. -/
  H_arch : E.VArch → ℝ
  H_arch_ge_one : ∀ v, 1 ≤ H_arch v
  /-- Local archimedean de Rham norm `‖τ_dR‖_v`. -/
  tau_arch : E.VArch → ℝ
  /-- Number of SNC boundary divisors `a(v)` active in the chart containing `b` at place `v`. -/
  a : E.VArch → ℕ
  /-- Punctured-polydisk boundary coordinates `t_i(v) ∈ (0, 1/2]` at archimedean place `v`. -/
  t : (v : E.VArch) → Fin (a v) → ℝ
  t_pos : ∀ v i, 0 < t v i
  t_le_half : ∀ v i, t v i ≤ (1 : ℝ) / 2
  /-- Positive vanishing orders `m_i ≥ 1` of `X_0` along the SNC boundary divisors. -/
  m : (v : E.VArch) → Fin (a v) → ℕ
  m_pos : ∀ v i, 1 ≤ m v i
  /-- Uniform SNC comparability constant `c_SNC ≥ 1`:
  `(∏ |t_i|^{m_i})⁻¹ ≤ c_SNC · H_v(b)`. -/
  c_SNC : ℝ
  c_SNC_ge_one : 1 ≤ c_SNC
  snc_comparable : ∀ v, (∏ i : Fin (a v), (t v i) ^ (m v i))⁻¹ ≤ c_SNC * H_arch v
  /-- Chart parameters for Deligne frame growth, Siegel distance, and Cartan transport. -/
  K_frame : ℝ
  K_frame_nonneg : 0 ≤ K_frame
  K_cartan : ℝ
  K_cartan_nonneg : 0 ≤ K_cartan
  C_dist : ℝ
  C_dist_nonneg : 0 ≤ C_dist
  C_frame : ℝ
  C_frame_ge_one : 1 ≤ C_frame
  C_cartan : ℝ
  C_cartan_ge_one : 1 ≤ C_cartan
  /-- Separated local quantities at each archimedean place `v | ∞`. -/
  frameFactor : E.VArch → ℝ
  frameFactor_nonneg : ∀ v, 0 ≤ frameFactor v
  frame_bound : ∀ v, frameFactor v ≤ C_frame * (∏ i : Fin (a v), (t v i)⁻¹) ^ K_frame
  siegelDist : E.VArch → ℝ
  siegelDist_bound : ∀ v,
    siegelDist v ≤ C_dist * (1 + ∑ i : Fin (a v), Real.log (1 + |Real.log (t v i)|))
  hodgeFactor : E.VArch → ℝ
  hodgeFactor_nonneg : ∀ v, 0 ≤ hodgeFactor v
  cartan_bound : ∀ v, hodgeFactor v ≤ C_cartan * Real.exp (K_cartan * siegelDist v)
  /-- Norm transfer combining algebraic-to-flat frame change, flat-to-Hodge metric transport,
  and conjugate Hodge norm invariance `‖τ^σ‖_Hod ≤ B`. -/
  norm_transfer : ∀ v, tau_arch v ≤ frameFactor v * hodgeFactor v * (1 + B)

/-! ### Section 5: Stratification Parameters and Global Constants (Theorem 1.1 & Corollary 1.2) -/

/-- Noetherian stratification data carrying per-stratum finite-place clearing constants `(c₁, c₂)`,
archimedean chart parameters `(c_SNC, K_frame, K_cartan, C_dist, C_frame, C_cartan)`, and
affine re-embedding height comparison `A₁ ≥ 1` (`h(b') ≤ A₁ (1 + h(b))`). -/
structure StratumHeightBound where
  /-- Number of strata in the finite Noetherian stratification (nonempty). -/
  numStrata : ℕ
  numStrata_pos : 0 < numStrata
  c₁ : Fin numStrata → ℕ
  c₁_pos : ∀ k, 0 < c₁ k
  c₂ : Fin numStrata → ℕ
  c₂_pos : ∀ k, 0 < c₂ k
  c_SNC : Fin numStrata → ℝ
  c_SNC_ge_one : ∀ k, 1 ≤ c_SNC k
  K_frame : Fin numStrata → ℝ
  K_frame_nonneg : ∀ k, 0 ≤ K_frame k
  K_cartan : Fin numStrata → ℝ
  K_cartan_nonneg : ∀ k, 0 ≤ K_cartan k
  C_dist : Fin numStrata → ℝ
  C_dist_nonneg : ∀ k, 0 ≤ C_dist k
  C_frame : Fin numStrata → ℝ
  C_frame_ge_one : ∀ k, 1 ≤ C_frame k
  C_cartan : Fin numStrata → ℝ
  C_cartan_ge_one : ∀ k, 1 ≤ C_cartan k
  A₁ : Fin numStrata → ℝ
  A₁_ge_one : ∀ k, 1 ≤ A₁ k

/-- Derived per-stratum archimedean constant `C_∞(k)` computed via `archConstant`. -/
noncomputable def StratumHeightBound.C_inf (S : StratumHeightBound) (k : Fin S.numStrata) : ℝ :=
  archConstant (S.c_SNC k) (S.K_frame k) (S.K_cartan k) (S.C_dist k) (S.C_frame k) (S.C_cartan k)

/-- Explicit single-stratum constant `C_{U'} = max{log(c_1 C_∞) + 1, c_2 + C_∞, 1}`
from the proof of Theorem 1.1 (Section 5). -/
noncomputable def stratumConstant (c₁ c₂ : ℕ) (C_inf : ℝ) : ℝ :=
  max (Real.log ((c₁ : ℝ) * C_inf) + 1) (max ((c₂ : ℝ) + C_inf) 1)

/-- Explicit global constant `C` for Theorem 1.1 obtained as the maximum of
`C_{U'} (1 + A_1)` over the finitely many strata of the Noetherian induction (Section 5). -/
noncomputable def globalConstant (S : StratumHeightBound) : ℝ :=
  Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp S.numStrata_pos))
    (fun k => stratumConstant (S.c₁ k) (S.c₂ k) (S.C_inf k) * (1 + S.A₁ k))

/-- Explicit Hilbert–Schmidt norm squared `Tr(A^* A).re` of a `ℂ`-linear endomorphism `A`
on a finite-dimensional complex inner product space (Section 5, proof of Corollary 1.2). -/
noncomputable def hilbertSchmidtNormSq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (A : V →ₗ[ℂ] V) : ℝ :=
  (LinearMap.trace ℂ V ((LinearMap.adjoint A).comp A)).re

/-- Explicit Hilbert–Schmidt norm `‖A‖_HS = √(Tr(A^* A).re)`. -/
noncomputable def hilbertSchmidtNorm {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (A : V →ₗ[ℂ] V) : ℝ :=
  Real.sqrt (hilbertSchmidtNormSq A)

/-- Orthogonal projector `e_W : V →ₗ[ℂ] V` onto a subspace `W ≤ V` of a finite-dimensional
complex inner product space (Section 5, proof of Corollary 1.2). -/
noncomputable def orthoProjEnd {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (W : Submodule ℂ V) : V →ₗ[ℂ] V :=
  letI : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  W.subtype.comp (W.orthogonalProjectionOnto).toLinearMap

end AbsoluteHodgeHeights
