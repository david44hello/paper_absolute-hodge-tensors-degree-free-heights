import AbsoluteHodgeHeights.Defs.WeilHeight
import AbsoluteHodgeHeights.Defs.HodgeAndTensors

/-!
# Orthogonal Hodge Projector Norm & Corollary 1.2 Proofs

Proves:
- `cor1_2_orthogonal_complement_coincidence_proved`
- `cor1_2_orthogonal_projector_hs_norm_proved`
- `corollary1_2_orthogonal_projector_height_bound_of`
-/

namespace AbsoluteHodgeHeights

open scoped InnerProductSpace

/-- Coincidence of `Q`-orthogonal and `H`-orthogonal complements for a subspace preserved
by `C_Weil` (bijectively) and `conj`. -/
theorem cor1_2_orthogonal_complement_coincidence_proved
    (P : PolarizedHodgeData) (W : Set P.V)
    (hC_mem : ∀ x ∈ W, P.C_Weil x ∈ W)
    (hC_inv : ∀ x ∈ W, P.C_Weil.symm x ∈ W)
    (hconj : ∀ x ∈ W, P.conj x ∈ W) :
    P.orthoQ W = P.orthoH W := by
  ext y
  constructor
  · intro hy x hx
    change P.Q (P.C_Weil x) (P.conj y) = 0
    have h1 : P.Q (P.conj (P.C_Weil x)) y = 0 := hy _ (hconj _ (hC_mem x hx))
    have h2 : star (P.Q (P.C_Weil x) (P.conj y)) = 0 := by
      rw [P.Q_conj, P.conj_invol]
      exact h1
    exact star_eq_zero.mp h2
  · intro hy x hx
    have h1 : P.Q (P.C_Weil (P.C_Weil.symm (P.conj x))) (P.conj y) = 0 :=
      hy _ (hC_inv _ (hconj x hx))
    rw [P.C_Weil.apply_symm_apply] at h1
    have h2 : star (P.Q x y) = 0 := by
      rw [P.Q_conj]
      exact h1
    exact star_eq_zero.mp h2

/-- `orthoProjEnd W` fixes every element of `W`. -/
private lemma orthoProjEnd_eq_self_of_mem {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (W : Submodule ℂ V) {x : V} (hx : x ∈ W) :
    orthoProjEnd W x = x := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  change (W.orthogonalProjectionOnto x : V) = x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hx⟩]

/-- Unconditional Mathlib proof that for any finite-dimensional complex inner product space `V`
and any subspace `W ≤ V`, the orthogonal projector `e_W = orthoProjEnd W` is self-adjoint,
idempotent, has Hilbert–Schmidt norm squared equal to `finrank ℂ W`, and satisfies
`‖e_W‖_HS = √(finrank ℂ W) ≤ √(finrank ℂ V)`. -/
theorem cor1_2_orthogonal_projector_hs_norm_proved
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (W : Submodule ℂ V) :
    (LinearMap.adjoint (orthoProjEnd W) = orthoProjEnd W) ∧
    ((orthoProjEnd W).comp (orthoProjEnd W) = orthoProjEnd W) ∧
    (hilbertSchmidtNormSq (orthoProjEnd W) = (Module.finrank ℂ W : ℝ)) ∧
    (hilbertSchmidtNorm (orthoProjEnd W) = Real.sqrt (Module.finrank ℂ W : ℝ)) ∧
    (hilbertSchmidtNorm (orthoProjEnd W) ≤ Real.sqrt (Module.finrank ℂ V : ℝ)) := by
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hself : LinearMap.adjoint (orthoProjEnd W) = orthoProjEnd W := by
    apply LinearMap.ext
    intro x
    apply ext_inner_right ℂ
    intro y
    rw [LinearMap.adjoint_inner_left]
    have hx_mem : W.starProjection x ∈ W := W.starProjection_apply_mem x
    have hy_mem : W.starProjection y ∈ W := W.starProjection_apply_mem y
    have h1 : ⟪y - W.starProjection y, W.starProjection x⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero y (W.starProjection x) hx_mem
    have h2 : ⟪x - W.starProjection x, W.starProjection y⟫_ℂ = 0 :=
      Submodule.starProjection_inner_eq_zero x (W.starProjection y) hy_mem
    have h1' : ⟪W.starProjection x, y - W.starProjection y⟫_ℂ = 0 := by
      rw [← inner_conj_symm, h1, map_zero]
    have h1'' : ⟪W.starProjection x, y⟫_ℂ = ⟪W.starProjection x, W.starProjection y⟫_ℂ := by
      rw [inner_sub_right] at h1'
      exact sub_eq_zero.mp h1'
    have h2'' : ⟪x, W.starProjection y⟫_ℂ = ⟪W.starProjection x, W.starProjection y⟫_ℂ := by
      rw [inner_sub_left] at h2
      exact sub_eq_zero.mp h2
    change ⟪x, W.starProjection y⟫_ℂ = ⟪W.starProjection x, y⟫_ℂ
    rw [h2'', h1'']
  have hidem : (orthoProjEnd W).comp (orthoProjEnd W) = orthoProjEnd W := by
    apply LinearMap.ext
    intro x
    change orthoProjEnd W (orthoProjEnd W x) = orthoProjEnd W x
    exact orthoProjEnd_eq_self_of_mem W (W.orthogonalProjectionOnto x).2
  have htr : LinearMap.trace ℂ V (orthoProjEnd W) = (Module.finrank ℂ W : ℂ) := by
    have hcomp :
        LinearMap.trace ℂ V (W.subtype.comp (W.orthogonalProjectionOnto).toLinearMap) =
        LinearMap.trace ℂ W ((W.orthogonalProjectionOnto).toLinearMap.comp W.subtype) :=
      (LinearMap.trace_comp_comm' W.subtype (W.orthogonalProjectionOnto).toLinearMap).symm
    have hproj_id : (W.orthogonalProjectionOnto).toLinearMap.comp W.subtype = LinearMap.id := by
      apply LinearMap.ext
      intro w
      change W.orthogonalProjectionOnto (w : V) = w
      exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self w
    change LinearMap.trace ℂ V (W.subtype.comp (W.orthogonalProjectionOnto).toLinearMap) = _
    rw [hcomp, hproj_id, LinearMap.trace_id]
  have hsq : hilbertSchmidtNormSq (orthoProjEnd W) = (Module.finrank ℂ W : ℝ) := by
    unfold hilbertSchmidtNormSq
    rw [hself, hidem, htr]
    simp
  have hnorm : hilbertSchmidtNorm (orthoProjEnd W) = Real.sqrt (Module.finrank ℂ W : ℝ) := by
    unfold hilbertSchmidtNorm
    rw [hsq]
  have hle : hilbertSchmidtNorm (orthoProjEnd W) ≤ Real.sqrt (Module.finrank ℂ V : ℝ) := by
    rw [hnorm]
    exact Real.sqrt_le_sqrt (Nat.cast_le.mpr (Submodule.finrank_le W))
  exact ⟨hself, hidem, hsq, hnorm, hle⟩

/-- Hypothesis-parametrized deduction of Corollary 1.2 from Theorem 1.1's degree-free bound. -/
theorem corollary1_2_orthogonal_projector_height_bound_of
    (S : StratumHeightBound)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (hThm1 : ∃ C : ℝ, 0 < C ∧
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
          C * (1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B))) :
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
          C' * (1 + h_b + Real.log (L.N : ℝ)) := by
  rcases hThm1 with ⟨C, hC_pos, hC⟩
  set B₀ : ℝ := Real.sqrt (Module.finrank ℂ V : ℝ)
  have hB₀_nonneg : 0 ≤ B₀ := Real.sqrt_nonneg _
  have hlogB₀_nonneg : 0 ≤ Real.log (1 + B₀) :=
    Real.log_nonneg (by linarith)
  refine ⟨C * (1 + Real.log (1 + B₀)), mul_pos hC_pos (by linarith), ?_⟩
  intro E k Sp hSp L hc₁ hc₂ h_int W A hB_proj hc_SNC hKf hKc hCd hCf hCc h_b hhb_nonneg h_stratum
  have hW := cor1_2_orthogonal_projector_hs_norm_proved W
  have hB_le : A.B ≤ B₀ := hB_proj ▸ hW.2.2.2.2
  have h1 : weilHeight E Sp L.tau_fin A.tau_arch ≤
      C * (1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B)) :=
    hC E k Sp hSp L hc₁ hc₂ h_int A hc_SNC hKf hKc hCd hCf hCc h_b hhb_nonneg h_stratum
  have hlog_le : Real.log (1 + A.B) ≤ Real.log (1 + B₀) :=
    Real.log_le_log (by linarith [A.B_nonneg]) (by linarith)
  have hlogN_nonneg : 0 ≤ Real.log (L.N : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast L.N_pos
  have hsum_ge_one : 1 ≤ 1 + h_b + Real.log (L.N : ℝ) := by linarith
  have hstep :
      1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B) ≤
      (1 + Real.log (1 + B₀)) * (1 + h_b + Real.log (L.N : ℝ)) := by
    nlinarith
  calc weilHeight E Sp L.tau_fin A.tau_arch
      ≤ C * (1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B)) := h1
    _ ≤ C * ((1 + Real.log (1 + B₀)) * (1 + h_b + Real.log (L.N : ℝ))) :=
        mul_le_mul_of_nonneg_left hstep (le_of_lt hC_pos)
    _ = C * (1 + Real.log (1 + B₀)) * (1 + h_b + Real.log (L.N : ℝ)) := by ring

end AbsoluteHodgeHeights
