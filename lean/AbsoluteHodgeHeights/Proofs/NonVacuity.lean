import AbsoluteHodgeHeights.Defs.WeilHeight
import AbsoluteHodgeHeights.Defs.HodgeAndTensors
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proofs: Non-Vacuity Witnesses (`nonvacuity_all_packages_proved`)

Constructs explicit unconditional witnesses proving that every structure hypothesis in
`Defs/WeilHeight.lean` and `Defs/HodgeAndTensors.lean` is inhabited — including
`NumberFieldPlaces` of any positive degree `d ≥ 1`.
-/

namespace AbsoluteHodgeHeights

/-- Witness `NumberFieldPlaces` of arbitrary degree `d ≥ 1`. -/
def witnessNumberFieldPlaces (d : ℕ) (hd : 0 < d) : NumberFieldPlaces where
  deg := d
  deg_pos := hd
  VArch := Fin d
  archDeg := fun _ => 1
  sum_archDeg := by simp
  VFin := ℕ × Fin d
  placesOver := fun p => Finset.univ.image (fun i : Fin d => (p, i))
  finDeg := fun _ => 1
  sum_finDeg := fun p _ => by
    rw [Finset.sum_image]
    · simp
    · intro i _ j _ h
      exact (Prod.mk.inj h).2
  disjoint_placesOver := fun p q hpq => by
    rw [Finset.disjoint_left]
    intro x hxp hxq
    rcases Finset.mem_image.mp hxp with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxq with ⟨j, _, h⟩
    exact hpq (Prod.mk.inj h).1.symm

def witnessAbsoluteHodgeRealizations : AbsoluteHodgeRealizations where
  G := Unit
  V_AH := Unit
  V_et := Unit
  V_dR := Unit
  actAH := fun _ x => x
  actEt := fun _ x => x
  actDR := fun _ x => x
  ev_et := id
  ev_dR := id
  ev_et_inj := Function.injective_id
  ev_et_equiv := fun _ _ => rfl
  ev_dR_equiv := fun _ _ => rfl
  inSubfield := fun _ => True
  descent := fun _ _ => trivial

def witnessPolarizedHodgeData : PolarizedHodgeData where
  V := ℂ
  Q := fun x y => x * y
  Q_add_left := fun x y z => add_mul x y z
  Q_smul_left := fun c x y => by simp [mul_assoc]
  Q_add_right := fun x y z => mul_add x y z
  Q_smul_right := fun c x y => by simp [mul_left_comm]
  C_Weil := LinearEquiv.refl ℂ ℂ
  conj := starRingEnd ℂ
  conj_invol := fun x => Complex.conj_conj x
  Q_conj := fun x y => by simp
  H_nonneg := fun x => by
    change 0 ≤ (x * (starRingEnd ℂ) x).re
    simp [Complex.mul_conj, Complex.normSq_nonneg]

noncomputable def witnessRationalComparisonInput : RationalComparisonInput ℚ where
  H_A_et := ℚ
  H_C_et := ℚ
  H_top_et := ℚ
  H_A_dR := ℚ
  H_C_dR := ℚ
  H_top_dR := ℚ
  compA := LinearEquiv.refl ℚ ℚ
  compC := LinearEquiv.refl ℚ ℚ
  compTop := LinearEquiv.refl ℚ ℚ
  j_et := LinearMap.id
  j_dR := LinearMap.id
  push_et := LinearMap.id
  push_dR := LinearMap.id
  L_et := LinearEquiv.refl ℚ ℚ
  L_dR := LinearEquiv.refl ℚ ℚ
  κ := 1
  comp_j := rfl
  comp_push := rfl
  comp_L := rfl
  l := 1
  u_et := LinearMap.id
  u_dR := LinearMap.id
  BaseCycle := Unit
  Pull := Unit
  Push := Unit
  Cup := Unit
  InvL := Unit
  u_expr := .algCycle ()
  algEt := fun _ => LinearMap.id
  algDR := fun _ => LinearMap.id
  pullEt := fun _ x => x
  pullDR := fun _ x => x
  pushEt := fun _ x => x
  pushDR := fun _ x => x
  cupEt := fun _ x _ => x
  cupDR := fun _ x _ => x
  invLEt := fun _ x => x
  invLDR := fun _ x => x
  hAlg := fun _ => rfl
  hPull := fun _ _ _ h => h
  hPush := fun _ _ _ h => h
  hCup := fun _ _ _ _ _ h _ => h
  hInvL := fun _ _ _ h => h
  u_et_eq := rfl
  u_dR_eq := rfl

def witnessStableCurveBKFInput : StableCurveBKFInput where
  K := ℚ
  inR := ⊤
  inOCp := fun _ => True
  K_inter_OCp := fun _ _ => trivial
  d := 1
  EndEt := Unit
  EndXi := Unit
  EndBdR := Unit
  EndBKF := Unit
  EndOCp := Unit
  toBdR_et := id
  toBdR_Xi := id
  u_et := ()
  u_Xi := ()
  compat_BdR := rfl
  bkfLift := fun _ _ _ => ()
  thetaSpec := id
  matrixOfXi := fun _ => 1
  matrixOfOCp := fun _ => 1
  matrixOfOCp_integral := fun _ _ _ => trivial
  thetaSpec_matrix := fun _ _ _ => rfl

def witnessLevel34CoverInput (E : NumberFieldPlaces) : Level34CoverInput E where
  c₁ := 1
  c₁_pos := zero_lt_one
  c₂ := 1
  c₂_pos := zero_lt_one
  N := 1
  N_pos := zero_lt_one
  H_fin := fun _ => 1
  H_fin_ge_one := fun _ => le_rfl
  tau_fin := fun _ => 1
  latticeIntegral := fun _ => True
  x₀ := fun _ _ _ => 1
  scale_c1N := fun _ _ => 1
  clearedNorm := fun _ _ _ => 1
  x₀_pos := fun _ _ _ _ _ _ _ => zero_lt_one
  x₀_mul_H := fun _ _ _ _ _ _ _ => mul_one 1
  scale_pos := fun _ _ _ _ => zero_lt_one
  scale_mul_inv := fun p _ _ _ => by
    unfold padicInvAbsNat
    simp
  scaling_rel := fun _ _ _ _ _ _ _ => by norm_num
  cleared_integral := fun _ _ _ _ _ _ _ _ => le_rfl

def witnessArchimedeanBoundaryInput (E : NumberFieldPlaces) : ArchimedeanBoundaryInput E where
  B := 0
  B_nonneg := le_rfl
  H_arch := fun _ => 1
  H_arch_ge_one := fun _ => le_rfl
  tau_arch := fun _ => 1
  a := fun _ => 0
  t := fun _ i => Fin.elim0 i
  t_pos := fun _ i => Fin.elim0 i
  t_le_half := fun _ i => Fin.elim0 i
  m := fun _ i => Fin.elim0 i
  m_pos := fun _ i => Fin.elim0 i
  c_SNC := 1
  c_SNC_ge_one := le_rfl
  snc_comparable := fun _ => by simp
  K_frame := 0
  K_frame_nonneg := le_rfl
  K_cartan := 0
  K_cartan_nonneg := le_rfl
  C_dist := 0
  C_dist_nonneg := le_rfl
  C_frame := 1
  C_frame_ge_one := le_rfl
  C_cartan := 1
  C_cartan_ge_one := le_rfl
  frameFactor := fun _ => 1
  frameFactor_nonneg := fun _ => zero_le_one
  frame_bound := fun _ => by simp
  siegelDist := fun _ => 0
  siegelDist_bound := fun _ => by simp
  hodgeFactor := fun _ => 1
  hodgeFactor_nonneg := fun _ => zero_le_one
  cartan_bound := fun _ => by simp
  norm_transfer := fun _ => by norm_num

def witnessStratumHeightBound : StratumHeightBound where
  numStrata := 1
  numStrata_pos := zero_lt_one
  c₁ := fun _ => 1
  c₁_pos := fun _ => zero_lt_one
  c₂ := fun _ => 1
  c₂_pos := fun _ => zero_lt_one
  c_SNC := fun _ => 1
  c_SNC_ge_one := fun _ => le_rfl
  K_frame := fun _ => 0
  K_frame_nonneg := fun _ => le_rfl
  K_cartan := fun _ => 0
  K_cartan_nonneg := fun _ => le_rfl
  C_dist := fun _ => 0
  C_dist_nonneg := fun _ => le_rfl
  C_frame := fun _ => 1
  C_frame_ge_one := fun _ => le_rfl
  C_cartan := fun _ => 1
  C_cartan_ge_one := fun _ => le_rfl
  A₁ := fun _ => 1
  A₁_ge_one := fun _ => le_rfl

theorem nonvacuity_all_packages_proved (d : ℕ) (hd : 0 < d) :
    (∃ E : NumberFieldPlaces, E.deg = d) ∧
    Nonempty AbsoluteHodgeRealizations ∧
    Nonempty PolarizedHodgeData ∧
    Nonempty (RationalComparisonInput ℚ) ∧
    Nonempty StableCurveBKFInput ∧
    (∀ E : NumberFieldPlaces, Nonempty (Level34CoverInput E)) ∧
    (∀ E : NumberFieldPlaces, Nonempty (ArchimedeanBoundaryInput E)) ∧
    Nonempty StratumHeightBound :=
  ⟨⟨witnessNumberFieldPlaces d hd, rfl⟩,
    ⟨witnessAbsoluteHodgeRealizations⟩,
    ⟨witnessPolarizedHodgeData⟩,
    ⟨witnessRationalComparisonInput⟩,
    ⟨witnessStableCurveBKFInput⟩,
    fun E => ⟨witnessLevel34CoverInput E⟩,
    fun E => ⟨witnessArchimedeanBoundaryInput E⟩,
    ⟨witnessStratumHeightBound⟩⟩

end AbsoluteHodgeHeights
