import AbsoluteHodgeHeights.Defs.WeilHeight
import AbsoluteHodgeHeights.Defs.HodgeAndTensors

/-!
# Curve Retraction, Rational Comparison, Integral Lattice, and Level-3/4 Proofs

Proves all 14 algebraic, comparison, and finite-place results of Sections 2.2–4.2:
- `section2_weight_zero_balancing_proved`
- `section2_bertini_pairing_retraction_proved`
- `section2_bertini_tensor_recovery_proved`
- `section2_bertini_denominator_tracking_proved`
- `lemma3_1_top_trace_unique_proved`
- `lemma3_1_pushforward_adjunction_proved`
- `lemma3_1_inv_lefschetz_comm_proved`
- `lemma3_1_motivated_closure_proved`
- `lemma3_1_rational_comparison_proved`
- `lemma4_1_e1_degeneration_integral_proved`
- `lemma4_1_lattice_descent_OCp_proved`
- `lemma4_1_integral_log_dR_preservation_proved`
- `prop4_2_level34_prime_coverage_proved`
- `prop4_2_uniform_finite_bound_proved`
-/

namespace AbsoluteHodgeHeights

/-! ### Section 2.2–2.3: Weight-0 Balancing and Bertini Curve Retraction -/

theorem section2_weight_zero_balancing_proved (w : TensorWord) (hw : w.weight = 0) :
    ((w.a : ℤ) - w.m = (w.balancedDegree : ℤ)) ∧
    ((w.b₀ : ℤ) + w.m = (w.balancedDegree : ℤ)) ∧
    (2 * w.balancedDegree = w.a + w.b₀) := by
  unfold TensorWord.weight at hw
  unfold TensorWord.balancedDegree
  omega

theorem section2_bertini_pairing_retraction_proved
    {K : Type} [Field K] {H_A H_C : Type}
    [AddCommGroup H_A] [Module K H_A] [AddCommGroup H_C] [Module K H_C]
    (j : H_A →ₗ[K] H_C)
    (P_C : H_C →ₗ[K] (H_C →ₗ[K] K))
    (L : H_A ≃ₗ[K] (H_A →ₗ[K] K))
    (κ : K) (hκ : κ ≠ 0)
    (h_pullback : ∀ α β : H_A, P_C (j α) (j β) = κ * L α β) :
    (κ⁻¹ • (L.symm.toLinearMap.comp (pairingAdjoint P_C j))).comp j = LinearMap.id := by
  apply LinearMap.ext
  intro α
  have h1 : pairingAdjoint P_C j (j α) = κ • L α := by
    apply LinearMap.ext
    intro β
    change P_C (j α) (j β) = κ * L α β
    exact h_pullback α β
  change κ⁻¹ • L.symm (pairingAdjoint P_C j (j α)) = α
  rw [h1, map_smul, LinearEquiv.symm_apply_apply, smul_smul, inv_mul_cancel₀ hκ, one_smul]

/-- Functoriality of `tensorPowMap` with respect to composition. -/
private lemma tensorPowMap_comp {K : Type} [CommRing K] {U V W : Type}
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (g : U →ₗ[K] V) (l : ℕ) :
    tensorPowMap (f.comp g) l = (tensorPowMap f l).comp (tensorPowMap g l) := by
  apply PiTensorProduct.ext
  ext v
  simp [tensorPowMap]

/-- Functoriality of `tensorPowMap` with respect to identity. -/
private lemma tensorPowMap_id {K : Type} [CommRing K] {V : Type}
    [AddCommGroup V] [Module K V] (l : ℕ) :
    tensorPowMap (LinearMap.id : V →ₗ[K] V) l = LinearMap.id := by
  apply PiTensorProduct.ext
  ext v
  simp [tensorPowMap]

theorem section2_bertini_tensor_recovery_proved
    {K : Type} [CommRing K] {H_A H_C : Type}
    [AddCommGroup H_A] [Module K H_A] [AddCommGroup H_C] [Module K H_C]
    (j : H_A →ₗ[K] H_C) (q : H_C →ₗ[K] H_A) (hqj : q.comp j = LinearMap.id)
    (l : ℕ) (u : Module.End K (TensorPow K H_A l)) :
    (tensorPowMap q l).comp ((liftBalancedEnd j q l u).comp (tensorPowMap j l)) = u := by
  have h_id : (tensorPowMap q l).comp (tensorPowMap j l) = LinearMap.id := by
    rw [← tensorPowMap_comp, hqj, tensorPowMap_id]
  unfold liftBalancedEnd
  calc (tensorPowMap q l).comp (((tensorPowMap j l).comp (u.comp (tensorPowMap q l))).comp (tensorPowMap j l))
      = ((tensorPowMap q l).comp (tensorPowMap j l)).comp (u.comp ((tensorPowMap q l).comp (tensorPowMap j l))) := by
        simp [LinearMap.comp_assoc]
    _ = LinearMap.id.comp (u.comp LinearMap.id) := by rw [h_id]
    _ = u := by simp

/-- Lattice denominator tracking for `tensorPowMap f l`. -/
private lemma tensorPowMap_lattice_scale
    {K : Type} [CommRing K] {V W : Type}
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (L_V : Submodule ℤ V) (L_W : Submodule ℤ W)
    (c l : ℕ) (hf : ∀ x ∈ L_V, (c : ℤ) • f x ∈ L_W) :
    ∀ t ∈ latticeTensorPow L_V l,
      ((c ^ l : ℕ) : ℤ) • tensorPowMap f l t ∈ latticeTensorPow L_W l := by
  intro t ht
  refine Submodule.span_induction ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨v, hv, rfl⟩
    rw [show tensorPowMap f l (PiTensorProduct.tprod K v) =
      PiTensorProduct.tprod K (fun i => f (v i)) from PiTensorProduct.map_tprod _ _]
    have hsmul : ((c ^ l : ℕ) : ℤ) • PiTensorProduct.tprod K (fun i => f (v i)) =
        PiTensorProduct.tprod K (fun i => (c : ℤ) • f (v i)) := by
      rw [← Int.cast_smul_eq_zsmul K]
      have hcast : (((c ^ l : ℕ) : ℤ) : K) = ∏ _i : Fin l, (c : K) := by
        simp
      rw [hcast, ← MultilinearMap.map_smul_univ]
      congr 1
      ext i
      rw [← Int.cast_smul_eq_zsmul K]
      simp
    rw [hsmul]
    exact Submodule.subset_span ⟨fun i => (c : ℤ) • f (v i), fun i => hf (v i) (hv i), rfl⟩
  · simp only [map_zero, zsmul_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add, zsmul_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    have hcomm : ((c ^ l : ℕ) : ℤ) • tensorPowMap f l (a • x) =
        a • (((c ^ l : ℕ) : ℤ) • tensorPowMap f l x) := by
      rw [map_zsmul, smul_comm]
    rw [hcomm]
    exact Submodule.smul_mem _ a hx

theorem section2_bertini_denominator_tracking_proved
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
      (((c_j * c_q) ^ l * N : ℕ) : ℤ) • liftBalancedEnd j q l u t ∈ latticeTensorPow L_C l := by
  intro t ht
  have h1 : ((c_q ^ l : ℕ) : ℤ) • tensorPowMap q l t ∈ latticeTensorPow L_A l :=
    tensorPowMap_lattice_scale q L_C L_A c_q l hq t ht
  have h2 : (N : ℤ) • u (((c_q ^ l : ℕ) : ℤ) • tensorPowMap q l t) ∈ latticeTensorPow L_A l :=
    hu _ h1
  have h3 : ((c_j ^ l : ℕ) : ℤ) •
      tensorPowMap j l ((N : ℤ) • u (((c_q ^ l : ℕ) : ℤ) • tensorPowMap q l t)) ∈
      latticeTensorPow L_C l :=
    tensorPowMap_lattice_scale j L_A L_C c_j l hj _ h2
  have heq :
      ((c_j ^ l : ℕ) : ℤ) •
        tensorPowMap j l ((N : ℤ) • u (((c_q ^ l : ℕ) : ℤ) • tensorPowMap q l t)) =
      (((c_j * c_q) ^ l * N : ℕ) : ℤ) • liftBalancedEnd j q l u t := by
    unfold liftBalancedEnd
    simp only [LinearMap.comp_apply, map_zsmul, smul_smul]
    congr 1
    push_cast
    rw [mul_pow]
    ring
  rw [← heq]
  exact h3

/-! ### Section 3: Rational `p`-Adic Comparison for Motivated Cycles (Lemma 3.1) -/

theorem lemma3_1_top_trace_unique_proved
    {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
    (v₀ : V) (hspan : ∀ v : V, ∃ c : K, v = c • v₀)
    (tr₁ tr₂ : V →ₗ[K] K) (h_agree : tr₁ v₀ = tr₂ v₀) :
    tr₁ = tr₂ := by
  apply LinearMap.ext
  intro v
  rcases hspan v with ⟨c, rfl⟩
  simp [h_agree]

theorem lemma3_1_pushforward_adjunction_proved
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
    Φ_Y.toLinearMap.comp push_et = push_dR.comp Φ_X := by
  apply LinearMap.ext
  intro x
  apply h_nondeg
  intro z
  obtain ⟨y, rfl⟩ := Φ_Y.surjective z
  change pairY_dR (Φ_Y (push_et x)) (Φ_Y y) = pairY_dR (push_dR (Φ_X x)) (Φ_Y y)
  rw [h_pairY, h_adj_et, ← h_pairX, h_pull, ← h_adj_dR]

theorem lemma3_1_inv_lefschetz_comm_proved
    {K : Type} [CommRing K] {V_et W_et V_dR W_dR : Type}
    [AddCommGroup V_et] [Module K V_et] [AddCommGroup W_et] [Module K W_et]
    [AddCommGroup V_dR] [Module K V_dR] [AddCommGroup W_dR] [Module K W_dR]
    (Φ_V : V_et →ₗ[K] V_dR) (Φ_W : W_et →ₗ[K] W_dR)
    (L_et : V_et ≃ₗ[K] W_et) (L_dR : V_dR ≃ₗ[K] W_dR)
    (hL : Φ_W.comp L_et.toLinearMap = L_dR.toLinearMap.comp Φ_V) :
    Φ_V.comp L_et.symm.toLinearMap = L_dR.symm.toLinearMap.comp Φ_W := by
  apply LinearMap.ext
  intro w
  apply L_dR.injective
  have h1 : Φ_W (L_et (L_et.symm w)) = L_dR (Φ_V (L_et.symm w)) :=
    LinearMap.congr_fun hL (L_et.symm w)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply] at h1 ⊢
  exact h1.symm

theorem lemma3_1_motivated_closure_proved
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
      (evalMotivated algDR pullDR pushDR cupDR invLDR e) := by
  induction e with
  | algCycle c => exact hAlg c
  | add e₁ e₂ ih₁ ih₂ => exact hAdd _ _ _ _ ih₁ ih₂
  | smul r e ih => exact hSmul r _ _ ih
  | pullback f e ih => exact hPull f _ _ ih
  | pushforward f e ih => exact hPush f _ _ ih
  | cup op e₁ e₂ ih₁ ih₂ => exact hCup op _ _ _ _ ih₁ ih₂
  | invLefschetz op e ih => exact hInvL op _ _ ih

theorem lemma3_1_rational_comparison_proved
    {K : Type} [Field K] [Algebra ℚ K] (I : RationalComparisonInput K) :
    (tensorPowMap I.compC.toLinearMap I.l).comp
        (liftBalancedEnd I.j_et I.q_et I.l I.u_et) =
      (liftBalancedEnd I.j_dR I.q_dR I.l I.u_dR).comp
        (tensorPowMap I.compC.toLinearMap I.l) := by
  have hcomp_u :
      (tensorPowMap I.compA.toLinearMap I.l).comp I.u_et =
      I.u_dR.comp (tensorPowMap I.compA.toLinearMap I.l) := by
    rw [I.u_et_eq, I.u_dR_eq]
    refine lemma3_1_motivated_closure_proved
      (fun x y =>
        (tensorPowMap I.compA.toLinearMap I.l).comp x =
          y.comp (tensorPowMap I.compA.toLinearMap I.l))
      I.algEt I.algDR I.pullEt I.pullDR I.pushEt I.pushDR I.cupEt I.cupDR I.invLEt I.invLDR
      ?_ ?_ I.hAlg I.hPull I.hPush I.hCup I.hInvL I.u_expr
    · intro x₁ y₁ x₂ y₂ h₁ h₂
      rw [LinearMap.comp_add, LinearMap.add_comp, h₁, h₂]
    · intro r x y hxy
      apply LinearMap.ext
      intro v
      have hv := LinearMap.congr_fun hxy v
      simp only [LinearMap.comp_apply] at hv ⊢
      change (tensorPowMap I.compA.toLinearMap I.l) (r • x v) = r • y (tensorPowMap I.compA.toLinearMap I.l v)
      rw [← algebraMap_smul K r (x v), ← algebraMap_smul K r (y _), map_smul, hv]
  have hinvL :
      I.compA.toLinearMap.comp I.L_et.symm.toLinearMap =
      I.L_dR.symm.toLinearMap.comp I.compTop.toLinearMap :=
    lemma3_1_inv_lefschetz_comm_proved I.compA.toLinearMap I.compTop.toLinearMap
      I.L_et I.L_dR I.comp_L
  have hcomp_q :
      I.compA.toLinearMap.comp I.q_et = I.q_dR.comp I.compC.toLinearMap := by
    unfold RationalComparisonInput.q_et RationalComparisonInput.q_dR
    rw [LinearMap.comp_smul, LinearMap.smul_comp]
    congr 1
    calc I.compA.toLinearMap.comp (I.L_et.symm.toLinearMap.comp I.push_et)
        = (I.compA.toLinearMap.comp I.L_et.symm.toLinearMap).comp I.push_et :=
          (LinearMap.comp_assoc _ _ _).symm
      _ = (I.L_dR.symm.toLinearMap.comp I.compTop.toLinearMap).comp I.push_et := by rw [hinvL]
      _ = I.L_dR.symm.toLinearMap.comp (I.compTop.toLinearMap.comp I.push_et) :=
          LinearMap.comp_assoc _ _ _
      _ = I.L_dR.symm.toLinearMap.comp (I.push_dR.comp I.compC.toLinearMap) := by rw [I.comp_push]
      _ = (I.L_dR.symm.toLinearMap.comp I.push_dR).comp I.compC.toLinearMap :=
          (LinearMap.comp_assoc _ _ _).symm
  have hj_pow :
      (tensorPowMap I.compC.toLinearMap I.l).comp (tensorPowMap I.j_et I.l) =
      (tensorPowMap I.j_dR I.l).comp (tensorPowMap I.compA.toLinearMap I.l) := by
    rw [← tensorPowMap_comp, I.comp_j, tensorPowMap_comp]
  have hq_pow :
      (tensorPowMap I.compA.toLinearMap I.l).comp (tensorPowMap I.q_et I.l) =
      (tensorPowMap I.q_dR I.l).comp (tensorPowMap I.compC.toLinearMap I.l) := by
    rw [← tensorPowMap_comp, hcomp_q, tensorPowMap_comp]
  unfold liftBalancedEnd
  calc (tensorPowMap I.compC.toLinearMap I.l).comp
          ((tensorPowMap I.j_et I.l).comp (I.u_et.comp (tensorPowMap I.q_et I.l)))
      = ((tensorPowMap I.compC.toLinearMap I.l).comp (tensorPowMap I.j_et I.l)).comp
          (I.u_et.comp (tensorPowMap I.q_et I.l)) := by simp [LinearMap.comp_assoc]
    _ = ((tensorPowMap I.j_dR I.l).comp (tensorPowMap I.compA.toLinearMap I.l)).comp
          (I.u_et.comp (tensorPowMap I.q_et I.l)) := by rw [hj_pow]
    _ = (tensorPowMap I.j_dR I.l).comp
          (((tensorPowMap I.compA.toLinearMap I.l).comp I.u_et).comp
            (tensorPowMap I.q_et I.l)) := by simp [LinearMap.comp_assoc]
    _ = (tensorPowMap I.j_dR I.l).comp
          ((I.u_dR.comp (tensorPowMap I.compA.toLinearMap I.l)).comp
            (tensorPowMap I.q_et I.l)) := by rw [hcomp_u]
    _ = (tensorPowMap I.j_dR I.l).comp
          (I.u_dR.comp
            ((tensorPowMap I.compA.toLinearMap I.l).comp (tensorPowMap I.q_et I.l))) := by
        simp [LinearMap.comp_assoc]
    _ = (tensorPowMap I.j_dR I.l).comp
          (I.u_dR.comp
            ((tensorPowMap I.q_dR I.l).comp (tensorPowMap I.compC.toLinearMap I.l))) := by
        rw [hq_pow]
    _ = ((tensorPowMap I.j_dR I.l).comp (I.u_dR.comp (tensorPowMap I.q_dR I.l))).comp
          (tensorPowMap I.compC.toLinearMap I.l) := by simp [LinearMap.comp_assoc]

/-! ### Section 4: Integral Log-de Rham Control and Level-3/4 Covers -/

theorem lemma4_1_e1_degeneration_integral_proved
    {R : Type} [CommRing R] {M N N_K : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup N_K] [Module R N_K]
    (d : M →ₗ[R] N) (ι : N →ₗ[R] N_K)
    (hι : Function.Injective ι)
    (h_gen : ι.comp d = 0) :
    d = 0 := by
  apply LinearMap.ext
  intro x
  apply hι
  simpa using LinearMap.congr_fun h_gen x

theorem lemma4_1_lattice_descent_OCp_proved
    {K : Type} [Field K] (inR : Subring K) (inOCp : K → Prop)
    (h_inter : ∀ x : K, inOCp x → x ∈ inR)
    {d : ℕ} (A : Matrix (Fin d) (Fin d) K)
    (hA : ∀ i j : Fin d, inOCp (A i j)) :
    ∃ A_R : Matrix (Fin d) (Fin d) inR, ∀ i j : Fin d, (A_R i j : K) = A i j :=
  ⟨fun i j => ⟨A i j, h_inter (A i j) (hA i j)⟩, fun _ _ => rfl⟩

theorem lemma4_1_integral_log_dR_preservation_proved (B : StableCurveBKFInput) :
    ∃ M_R : Matrix (Fin B.d) (Fin B.d) B.inR,
      ∀ i j : Fin B.d, (M_R i j : B.K) = B.matrixOfXi B.u_Xi i j := by
  have hOCp : ∀ i j : Fin B.d, B.inOCp (B.matrixOfXi B.u_Xi i j) := by
    intro i j
    have hmat := B.thetaSpec_matrix B.u_et B.u_Xi B.compat_BdR
    rw [← hmat]
    exact B.matrixOfOCp_integral (B.thetaSpec (B.bkfLift B.u_et B.u_Xi B.compat_BdR)) i j
  exact lemma4_1_lattice_descent_OCp_proved B.inR B.inOCp B.K_inter_OCp
    (B.matrixOfXi B.u_Xi) hOCp

theorem prop4_2_level34_prime_coverage_proved (p : ℕ) (hp : Nat.Prime p) :
    ∃ m : ℕ, (m = 3 ∨ m = 4) ∧ Nat.Coprime m p := by
  by_cases h : p = 3
  · refine ⟨4, Or.inr rfl, ?_⟩
    subst h
    decide
  · refine ⟨3, Or.inl rfl, ?_⟩
    rw [Nat.prime_three.coprime_iff_not_dvd]
    intro hdvd
    have h1 : 3 = 1 ∨ 3 = p := (Nat.dvd_prime hp).mp hdvd
    rcases h1 with h1 | h1
    · omega
    · exact h h1.symm

theorem prop4_2_uniform_finite_bound_proved
    (E : NumberFieldPlaces) (L : Level34CoverInput E)
    (p : ℕ) (hp : Nat.Prime p) (v : E.VFin) (hv : v ∈ E.placesOver p)
    (h_int : L.latticeIntegral v) :
    max 1 (L.tau_fin v) ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ := by
  rcases prop4_2_level34_prime_coverage_proved p hp with ⟨m, hm_or, hm_cop⟩
  have hx0_H : L.x₀ p v m * L.H_fin v = 1 := L.x₀_mul_H p hp v hv m hm_or hm_cop
  have hsc_inv : L.scale_c1N p v * padicInvAbsNat p (L.c₁ * L.N) = 1 :=
    L.scale_mul_inv p hp v hv
  have hrel : L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂ * L.tau_fin v ≤ L.clearedNorm p v m :=
    L.scaling_rel p hp v hv m hm_or hm_cop
  have hclr : L.clearedNorm p v m ≤ 1 :=
    L.cleared_integral p hp v hv m hm_or hm_cop h_int
  have hprod_le : L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂ * L.tau_fin v ≤ 1 :=
    le_trans hrel hclr
  have hpadic_ge_one : 1 ≤ padicInvAbsNat p (L.c₁ * L.N) := by
    unfold padicInvAbsNat
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
    exact one_le_pow₀ hp1
  have hH_ge_one : 1 ≤ (L.H_fin v) ^ L.c₂ := one_le_pow₀ (L.H_fin_ge_one v)
  have hrhs_ge_one : 1 ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ :=
    one_le_mul_of_one_le_of_one_le hpadic_ge_one hH_ge_one
  have hrhs_nonneg : 0 ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ :=
    le_trans zero_le_one hrhs_ge_one
  have hcancel :
      (L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂) *
        (padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂) = 1 := by
    calc (L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂) *
            (padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂)
        = (L.scale_c1N p v * padicInvAbsNat p (L.c₁ * L.N)) *
            ((L.x₀ p v m * L.H_fin v) ^ L.c₂) := by
          rw [mul_pow]
          ring
      _ = 1 * 1 ^ L.c₂ := by rw [hsc_inv, hx0_H]
      _ = 1 := by simp
  have htau : L.tau_fin v ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ := by
    have hmul := mul_le_mul_of_nonneg_right hprod_le hrhs_nonneg
    have hleft :
        L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂ * L.tau_fin v *
          (padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂) = L.tau_fin v := by
      calc L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂ * L.tau_fin v *
              (padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂)
          = ((L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂) *
              (padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂)) * L.tau_fin v := by ring
        _ = 1 * L.tau_fin v := by rw [hcancel]
        _ = L.tau_fin v := one_mul _
    rw [hleft, one_mul] at hmul
    exact hmul
  exact max_le hrhs_ge_one htau

end AbsoluteHodgeHeights
