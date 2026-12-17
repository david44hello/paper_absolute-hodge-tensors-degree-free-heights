import AbsoluteHodgeHeights.Defs.WeilHeight
import AbsoluteHodgeHeights.Defs.HodgeAndTensors
import AbsoluteHodgeHeights.Proofs.ArchimedeanBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Proofs: Galois Descent, Conjugate Hodge Norm, Finite Weil Height Sum, and Theorem 1.1

Proves (importing only `Defs/` and `Proofs.ArchimedeanBounds`):
- `section2_galois_descent_proved` (Section 2.1; Theorem 1.1)
- `section2_conjugate_hodge_norm_invariance_proved` (Section 2.1)
- `section4_finite_height_sum_proved` (Section 4.2)
- `theorem1_1_universal_degree_free_height_bound_proved` (Theorem 1.1)
-/

namespace AbsoluteHodgeHeights

/-! ### Section 2.1: Galois Descent and Conjugate Hodge Norm Invariance -/

theorem section2_galois_descent_proved
    (R : AbsoluteHodgeRealizations) (τ : R.V_AH)
    (h_et_inv : ∀ g : R.G, R.actEt g (R.ev_et τ) = R.ev_et τ) :
    R.inSubfield (R.ev_dR τ) := by
  apply R.descent
  intro g
  have hAH : R.actAH g τ = τ := by
    apply R.ev_et_inj
    rw [R.ev_et_equiv, h_et_inv g]
  rw [← R.ev_dR_equiv, hAH]

theorem section2_conjugate_hodge_norm_invariance_proved
    (P Pσ : PolarizedHodgeData) (τ : P.V) (τσ : Pσ.V)
    (hτ : P.FixedByConjAndWeil τ) (hτσ : Pσ.FixedByConjAndWeil τσ)
    (hQ : Pσ.Q τσ τσ = P.Q τ τ) :
    Pσ.hodgeNorm τσ = P.hodgeNorm τ := by
  simp only [PolarizedHodgeData.hodgeNorm, PolarizedHodgeData.H,
    hτ.1, hτ.2, hτσ.1, hτσ.2, hQ]

/-! ### Auxiliary Weil Height, Factorization, and Finite-Place Division Lemmas -/

lemma finHeightSum_nonneg (E : NumberFieldPlaces) (S : Finset ℕ) (f : E.VFin → ℝ) :
    0 ≤ finHeightSum E S f := by
  unfold finHeightSum
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro p _
    apply Finset.sum_nonneg
    intro v _
    apply mul_nonneg
    · exact Nat.cast_nonneg _
    · exact Real.log_nonneg (le_max_left 1 (f v))

lemma archHeightSum_nonneg (E : NumberFieldPlaces) (g : E.VArch → ℝ) :
    0 ≤ archHeightSum E g := by
  unfold archHeightSum
  apply mul_nonneg
  · positivity
  · apply Finset.sum_nonneg
    intro v _
    apply mul_nonneg
    · exact Nat.cast_nonneg _
    · exact Real.log_nonneg (le_max_left 1 (g v))

lemma weilHeight_nonneg (E : NumberFieldPlaces) (S : Finset ℕ)
    (f : E.VFin → ℝ) (g : E.VArch → ℝ) :
    0 ≤ weilHeight E S f g :=
  add_nonneg (finHeightSum_nonneg E S f) (archHeightSum_nonneg E g)

lemma padicInvAbsNat_ge_one (p n : ℕ) (hp : Nat.Prime p) :
    1 ≤ padicInvAbsNat p n := by
  unfold padicInvAbsNat
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  exact one_le_pow₀ hp1

lemma level34_prime_coverage_aux (p : ℕ) (hp : Nat.Prime p) :
    ∃ m : ℕ, (m = 3 ∨ m = 4) ∧ Nat.Coprime m p := by
  by_cases h3 : p = 3
  · subst h3
    exact ⟨4, Or.inr rfl, by decide⟩
  · refine ⟨3, Or.inl rfl, ?_⟩
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hdvd
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hdvd
    exact h3 this.symm

/-- Derivation of the local finite-place bound from cleared-coordinate data (Proposition 4.2):
chooses `m ∈ {3, 4}` coprime to `p` and divides by the positive local factors `|c_1 N|_v`
and `|X_0|_v^{c_2}`. -/
lemma finite_bound_from_cleared_data
    (E : NumberFieldPlaces) (L : Level34CoverInput E)
    (p : ℕ) (hp : Nat.Prime p) (v : E.VFin) (hv : v ∈ E.placesOver p)
    (h_int : L.latticeIntegral v) :
    max 1 (L.tau_fin v) ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ := by
  obtain ⟨m, hm, hcop⟩ := level34_prime_coverage_aux p hp
  have hx₀_pos := L.x₀_pos p hp v hv m hm hcop
  have hx₀_mul := L.x₀_mul_H p hp v hv m hm hcop
  have hsc_pos := L.scale_pos p hp v hv
  have hsc_mul := L.scale_mul_inv p hp v hv
  have hrel := L.scaling_rel p hp v hv m hm hcop
  have hclr := L.cleared_integral p hp v hv m hm hcop h_int
  have htau_le : L.tau_fin v ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ := by
    have hstep : L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂ * L.tau_fin v ≤ 1 :=
      le_trans hrel hclr
    have hpow_mul : (L.x₀ p v m) ^ L.c₂ * (L.H_fin v) ^ L.c₂ = 1 := by
      rw [← mul_pow, hx₀_mul, one_pow]
    have hfactor_nonneg : 0 ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ := by
      have hp1 := padicInvAbsNat_ge_one p (L.c₁ * L.N) hp
      have hH1 : 1 ≤ (L.H_fin v) ^ L.c₂ := one_le_pow₀ (L.H_fin_ge_one v)
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep hfactor_nonneg
    have hcancel :
        (padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂) *
            (L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂ * L.tau_fin v) =
          L.tau_fin v := by
      calc
        (padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂) *
            (L.scale_c1N p v * (L.x₀ p v m) ^ L.c₂ * L.tau_fin v)
          = (L.scale_c1N p v * padicInvAbsNat p (L.c₁ * L.N)) *
              ((L.x₀ p v m) ^ L.c₂ * (L.H_fin v) ^ L.c₂) * L.tau_fin v := by ring
        _ = 1 * 1 * L.tau_fin v := by rw [hsc_mul, hpow_mul]
        _ = L.tau_fin v := by ring
    rw [hcancel, mul_one] at hmul
    exact hmul
  have h1 : 1 ≤ padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂ := by
    have hp1 := padicInvAbsNat_ge_one p (L.c₁ * L.N) hp
    have hH1 : 1 ≤ (L.H_fin v) ^ L.c₂ := one_le_pow₀ (L.H_fin_ge_one v)
    nlinarith
  exact max_le h1 htau_le

/-- Key factorization log inequality: for any finite set `S` of primes and `M ≥ 1`,
`∑_{p ∈ S} v_p(M) log p ≤ log M`. -/
lemma sum_factorization_log_le (S : Finset ℕ) (M : ℕ) (hM : 0 < M) :
    ∑ p ∈ S, (M.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (M : ℝ) := by
  have hM_ne : M ≠ 0 := Nat.ne_of_gt hM
  have h_sub :
      ∑ p ∈ S, (M.factorization p : ℝ) * Real.log (p : ℝ) =
        ∑ p ∈ S ∩ M.primeFactors, (M.factorization p : ℝ) * Real.log (p : ℝ) := by
    rw [← Finset.sum_subset Finset.inter_subset_left]
    intro p hpS hp_not_inter
    have hp_not : p ∉ M.primeFactors := fun h => hp_not_inter (Finset.mem_inter.mpr ⟨hpS, h⟩)
    have hzero : M.factorization p = 0 := by
      by_contra hne
      apply hp_not
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors (by
        rw [← Nat.support_factorization]
        exact Finsupp.mem_support_iff.mpr hne),
        Nat.dvd_of_factorization_pos hne, hM_ne⟩
    simp [hzero]
  rw [h_sub]
  have h_le_all :
      ∑ p ∈ S ∩ M.primeFactors, (M.factorization p : ℝ) * Real.log (p : ℝ) ≤
        ∑ p ∈ M.primeFactors, (M.factorization p : ℝ) * Real.log (p : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    intro p hp _
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.one_le
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hp1)
  refine h_le_all.trans_eq ?_
  have hprod_nat : ∏ p ∈ M.primeFactors, p ^ M.factorization p = M := by
    simpa [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hM_ne
  have hprod_real : (∏ p ∈ M.primeFactors, ((p : ℝ) ^ M.factorization p)) = (M : ℝ) := by
    exact_mod_cast hprod_nat
  rw [← hprod_real, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Real.log_pow]
  · intro p hp
    have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)

/-! ### Section 4.2: Finite-Place Weighted Weil Height Sum -/

theorem section4_finite_height_sum_proved
    (E : NumberFieldPlaces) (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p)
    (L : Level34CoverInput E) (H_arch : E.VArch → ℝ)
    (h_int : ∀ p ∈ S, ∀ v ∈ E.placesOver p, L.latticeIntegral v) :
    finHeightSum E S L.tau_fin ≤
      Real.log ((L.c₁ * L.N : ℕ) : ℝ) + (L.c₂ : ℝ) * weilHeight E S L.H_fin H_arch := by
  have hM_pos : 0 < L.c₁ * L.N := Nat.mul_pos L.c₁_pos L.N_pos
  have hdeg_pos : (0 : ℝ) < (E.deg : ℝ) := by exact_mod_cast E.deg_pos
  have h_fin_bound :
      finHeightSum E S L.tau_fin ≤
        Real.log ((L.c₁ * L.N : ℕ) : ℝ) + (L.c₂ : ℝ) * finHeightSum E S L.H_fin := by
    unfold finHeightSum
    have h_inner :
        ∑ p ∈ S, ∑ v ∈ E.placesOver p, (E.finDeg v : ℝ) * Real.log (max 1 (L.tau_fin v)) ≤
          ∑ p ∈ S, ∑ v ∈ E.placesOver p,
            (E.finDeg v : ℝ) *
              (((L.c₁ * L.N).factorization p : ℝ) * Real.log (p : ℝ) +
                (L.c₂ : ℝ) * Real.log (max 1 (L.H_fin v))) := by
      apply Finset.sum_le_sum
      intro p hpS
      have hp : Nat.Prime p := hS p hpS
      apply Finset.sum_le_sum
      intro v hv
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hmax := finite_bound_from_cleared_data E L p hp v hv (h_int p hpS v hv)
      have hlog : Real.log (max 1 (L.tau_fin v)) ≤
          Real.log (padicInvAbsNat p (L.c₁ * L.N) * (L.H_fin v) ^ L.c₂) :=
        Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) hmax
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hH_pos : (0 : ℝ) < L.H_fin v := lt_of_lt_of_le zero_lt_one (L.H_fin_ge_one v)
      have hpadic_pos : 0 < padicInvAbsNat p (L.c₁ * L.N) := by
        unfold padicInvAbsNat; positivity
      have hpow_pos : 0 < (L.H_fin v) ^ L.c₂ := pow_pos hH_pos _
      rw [Real.log_mul (ne_of_gt hpadic_pos) (ne_of_gt hpow_pos)] at hlog
      unfold padicInvAbsNat at hlog
      rw [Real.log_pow, Real.log_pow] at hlog
      have hmaxH : max 1 (L.H_fin v) = L.H_fin v := max_eq_right (L.H_fin_ge_one v)
      rwa [hmaxH]
    have h_split :
        ∑ p ∈ S, ∑ v ∈ E.placesOver p,
            (E.finDeg v : ℝ) *
              (((L.c₁ * L.N).factorization p : ℝ) * Real.log (p : ℝ) +
                (L.c₂ : ℝ) * Real.log (max 1 (L.H_fin v))) =
          (E.deg : ℝ) * (∑ p ∈ S, ((L.c₁ * L.N).factorization p : ℝ) * Real.log (p : ℝ)) +
            (L.c₂ : ℝ) *
              (∑ p ∈ S, ∑ v ∈ E.placesOver p, (E.finDeg v : ℝ) * Real.log (max 1 (L.H_fin v))) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hpS
        rw [← Finset.sum_mul]
        have hdeg_p : ∑ v ∈ E.placesOver p, (E.finDeg v : ℝ) = (E.deg : ℝ) := by
          exact_mod_cast E.sum_finDeg p (hS p hpS)
        rw [hdeg_p]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        ring
    calc
      (1 / (E.deg : ℝ)) *
          ∑ p ∈ S, ∑ v ∈ E.placesOver p, (E.finDeg v : ℝ) * Real.log (max 1 (L.tau_fin v))
        ≤ (1 / (E.deg : ℝ)) *
            ((E.deg : ℝ) * (∑ p ∈ S, ((L.c₁ * L.N).factorization p : ℝ) * Real.log (p : ℝ)) +
              (L.c₂ : ℝ) *
                (∑ p ∈ S, ∑ v ∈ E.placesOver p,
                  (E.finDeg v : ℝ) * Real.log (max 1 (L.H_fin v)))) := by
          rw [← h_split]
          exact mul_le_mul_of_nonneg_left h_inner (by positivity)
      _ = (∑ p ∈ S, ((L.c₁ * L.N).factorization p : ℝ) * Real.log (p : ℝ)) +
            (L.c₂ : ℝ) *
              ((1 / (E.deg : ℝ)) *
                ∑ p ∈ S, ∑ v ∈ E.placesOver p,
                  (E.finDeg v : ℝ) * Real.log (max 1 (L.H_fin v))) := by
          field_simp [ne_of_gt hdeg_pos]
      _ ≤ Real.log ((L.c₁ * L.N : ℕ) : ℝ) +
            (L.c₂ : ℝ) *
              ((1 / (E.deg : ℝ)) *
                ∑ p ∈ S, ∑ v ∈ E.placesOver p,
                  (E.finDeg v : ℝ) * Real.log (max 1 (L.H_fin v))) := by
          linarith [sum_factorization_log_le S (L.c₁ * L.N) hM_pos]
  have harch_nonneg : 0 ≤ archHeightSum E H_arch := archHeightSum_nonneg E H_arch
  have hle_weil : finHeightSum E S L.H_fin ≤ weilHeight E S L.H_fin H_arch := by
    unfold weilHeight; linarith
  have hc2_nonneg : (0 : ℝ) ≤ (L.c₂ : ℝ) := Nat.cast_nonneg _
  nlinarith

/-! ### Section 5: Archimedean Sum and Proof of Theorem 1.1 -/

lemma arch_height_sum_bound
    (E : NumberFieldPlaces) (C_inf B : ℝ) (hC : 1 ≤ C_inf) (hB : 0 ≤ B)
    (H_arch tau_arch : E.VArch → ℝ)
    (hH_arch : ∀ v : E.VArch, 1 ≤ H_arch v)
    (hArch : ∀ v : E.VArch, max 1 (tau_arch v) ≤ C_inf * (1 + B) * (H_arch v) ^ C_inf) :
    archHeightSum E tau_arch ≤
      Real.log C_inf + Real.log (1 + B) + C_inf * archHeightSum E H_arch := by
  have hdeg_pos : (0 : ℝ) < (E.deg : ℝ) := by exact_mod_cast E.deg_pos
  have hC_pos : 0 < C_inf := lt_of_lt_of_le zero_lt_one hC
  have hB1_pos : 0 < 1 + B := by linarith
  unfold archHeightSum
  have h_sum :
      ∑ v : E.VArch, (E.archDeg v : ℝ) * Real.log (max 1 (tau_arch v)) ≤
        ∑ v : E.VArch, (E.archDeg v : ℝ) *
          (Real.log C_inf + Real.log (1 + B) + C_inf * Real.log (max 1 (H_arch v))) := by
    apply Finset.sum_le_sum
    intro v _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hHv_pos : 0 < H_arch v := lt_of_lt_of_le zero_lt_one (hH_arch v)
    have hlog : Real.log (max 1 (tau_arch v)) ≤
        Real.log (C_inf * (1 + B) * (H_arch v) ^ C_inf) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left 1 _)) (hArch v)
    have hrpow_pos : 0 < (H_arch v) ^ C_inf := Real.rpow_pos_of_pos hHv_pos C_inf
    rw [Real.log_mul (ne_of_gt (mul_pos hC_pos hB1_pos)) (ne_of_gt hrpow_pos),
        Real.log_mul (ne_of_gt hC_pos) (ne_of_gt hB1_pos),
        Real.log_rpow hHv_pos] at hlog
    have hmaxH : max 1 (H_arch v) = H_arch v := max_eq_right (hH_arch v)
    rw [hmaxH]
    linarith
  have h_split :
      ∑ v : E.VArch, (E.archDeg v : ℝ) *
          (Real.log C_inf + Real.log (1 + B) + C_inf * Real.log (max 1 (H_arch v))) =
        (E.deg : ℝ) * (Real.log C_inf + Real.log (1 + B)) +
          C_inf * ∑ v : E.VArch, (E.archDeg v : ℝ) * Real.log (max 1 (H_arch v)) := by
    have hdeg_arch : ∑ v : E.VArch, (E.archDeg v : ℝ) = (E.deg : ℝ) := by
      exact_mod_cast E.sum_archDeg
    calc
      ∑ v : E.VArch, (E.archDeg v : ℝ) *
          (Real.log C_inf + Real.log (1 + B) + C_inf * Real.log (max 1 (H_arch v)))
        = (∑ v : E.VArch, (E.archDeg v : ℝ) * (Real.log C_inf + Real.log (1 + B))) +
            ∑ v : E.VArch, (E.archDeg v : ℝ) * (C_inf * Real.log (max 1 (H_arch v))) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ = (∑ v : E.VArch, (E.archDeg v : ℝ)) * (Real.log C_inf + Real.log (1 + B)) +
            C_inf * ∑ v : E.VArch, (E.archDeg v : ℝ) * Real.log (max 1 (H_arch v)) := by
          rw [← Finset.sum_mul, Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro v _
          ring
      _ = (E.deg : ℝ) * (Real.log C_inf + Real.log (1 + B)) +
            C_inf * ∑ v : E.VArch, (E.archDeg v : ℝ) * Real.log (max 1 (H_arch v)) := by
          rw [hdeg_arch]
  calc
    (1 / (E.deg : ℝ)) * ∑ v : E.VArch, (E.archDeg v : ℝ) * Real.log (max 1 (tau_arch v))
      ≤ (1 / (E.deg : ℝ)) *
          ((E.deg : ℝ) * (Real.log C_inf + Real.log (1 + B)) +
            C_inf * ∑ v : E.VArch, (E.archDeg v : ℝ) * Real.log (max 1 (H_arch v))) := by
        rw [← h_split]
        exact mul_le_mul_of_nonneg_left h_sum (by positivity)
    _ = Real.log C_inf + Real.log (1 + B) +
          C_inf * ((1 / (E.deg : ℝ)) *
            ∑ v : E.VArch, (E.archDeg v : ℝ) * Real.log (max 1 (H_arch v))) := by
        field_simp [ne_of_gt hdeg_pos]

theorem theorem1_1_universal_degree_free_height_bound_proved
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
      (∀ g : R.G, R.actEt g (R.ev_et τ) = R.ev_et τ) → R.inSubfield (R.ev_dR τ)) := by
  constructor
  · have hne : (Finset.univ : Finset (Fin S.numStrata)).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp S.numStrata_pos)
    refine ⟨globalConstant S, ?_, ?_⟩
    · obtain ⟨k₀, hk₀⟩ := hne
      have h1 : 1 ≤ stratumConstant (S.c₁ k₀) (S.c₂ k₀) (S.C_inf k₀) := by
        unfold stratumConstant
        exact le_trans (le_max_right _ _) (le_max_right _ _)
      have hA : 1 ≤ S.A₁ k₀ := S.A₁_ge_one k₀
      have hle : stratumConstant (S.c₁ k₀) (S.c₂ k₀) (S.C_inf k₀) * (1 + S.A₁ k₀) ≤
          globalConstant S := by
        unfold globalConstant
        exact Finset.le_sup' (fun k => stratumConstant (S.c₁ k) (S.c₂ k) (S.C_inf k) * (1 + S.A₁ k)) hk₀
      nlinarith
    · intro E k Sp hSp L hc₁ hc₂ h_int A hc_SNC hKf hKc hCd hCf hCc h_b hhb h_stratum
      -- Chain Proposition 5.1 directly on A
      have hprop51 := prop5_1_uniform_archimedean_bound_proved
        (S.c_SNC k) (S.K_frame k) (S.K_cartan k) (S.C_dist k) (S.C_frame k) (S.C_cartan k)
        (S.c_SNC_ge_one k) (S.K_frame_nonneg k) (S.K_cartan_nonneg k) (S.C_dist_nonneg k)
        (S.C_frame_ge_one k) (S.C_cartan_ge_one k)
      have hCinf_ge1 : 1 ≤ S.C_inf k := hprop51.1
      have hArch : ∀ v : E.VArch,
          max 1 (A.tau_arch v) ≤ S.C_inf k * (1 + A.B) * (A.H_arch v) ^ (S.C_inf k) :=
        hprop51.2 E A hc_SNC hKf hKc hCd hCf hCc
      -- Chain Section 4.2 finite sum directly on L
      have hfin := section4_finite_height_sum_proved E Sp hSp L A.H_arch h_int
      have harch := arch_height_sum_bound E (S.C_inf k) A.B hCinf_ge1 A.B_nonneg
        A.H_arch A.tau_arch A.H_arch_ge_one hArch
      have hfinH_nonneg : 0 ≤ finHeightSum E Sp L.H_fin := finHeightSum_nonneg E Sp L.H_fin
      have harch_le_hb' : archHeightSum E A.H_arch ≤ weilHeight E Sp L.H_fin A.H_arch := by
        unfold weilHeight; linarith
      have hCinf_nonneg : 0 ≤ S.C_inf k := le_trans zero_le_one hCinf_ge1
      have hc1_pos : (0 : ℝ) < (L.c₁ : ℝ) := by exact_mod_cast L.c₁_pos
      have hN_pos : (0 : ℝ) < (L.N : ℝ) := by exact_mod_cast L.N_pos
      have hN_ge1 : (1 : ℝ) ≤ (L.N : ℝ) := by exact_mod_cast L.N_pos
      have hlogN_nonneg : 0 ≤ Real.log (L.N : ℝ) := Real.log_nonneg hN_ge1
      have hlogB_nonneg : 0 ≤ Real.log (1 + A.B) := Real.log_nonneg (by linarith [A.B_nonneg])
      have hhb'_nonneg : 0 ≤ weilHeight E Sp L.H_fin A.H_arch :=
        weilHeight_nonneg E Sp L.H_fin A.H_arch
      have hlog_mul_c1N :
          Real.log ((L.c₁ * L.N : ℕ) : ℝ) = Real.log (S.c₁ k : ℝ) + Real.log (L.N : ℝ) := by
        rw [Nat.cast_mul, Real.log_mul (ne_of_gt hc1_pos) (ne_of_gt hN_pos), hc₁]
      have hSc1_pos : (0 : ℝ) < (S.c₁ k : ℝ) := by exact_mod_cast S.c₁_pos k
      have hCinf_pos : 0 < S.C_inf k := lt_of_lt_of_le zero_lt_one hCinf_ge1
      have hlog_c1Cinf :
          Real.log (S.c₁ k : ℝ) + Real.log (S.C_inf k) =
            Real.log ((S.c₁ k : ℝ) * S.C_inf k) := by
        rw [Real.log_mul (ne_of_gt hSc1_pos) (ne_of_gt hCinf_pos)]
      have h_sum_raw :
          weilHeight E Sp L.tau_fin A.tau_arch ≤
            Real.log ((S.c₁ k : ℝ) * S.C_inf k) +
              ((S.c₂ k : ℝ) + S.C_inf k) * weilHeight E Sp L.H_fin A.H_arch +
              Real.log (L.N : ℝ) + Real.log (1 + A.B) := by
        rw [hlog_mul_c1N, hc₂] at hfin
        have harch' : archHeightSum E A.tau_arch ≤
            Real.log (S.C_inf k) + Real.log (1 + A.B) +
              S.C_inf k * weilHeight E Sp L.H_fin A.H_arch := by
          nlinarith
        unfold weilHeight at hfin harch' ⊢
        rw [← hlog_c1Cinf]
        linarith
      let C_U := stratumConstant (S.c₁ k) (S.c₂ k) (S.C_inf k)
      have hCU_log : Real.log ((S.c₁ k : ℝ) * S.C_inf k) ≤ C_U := by
        have : Real.log ((S.c₁ k : ℝ) * S.C_inf k) + 1 ≤ C_U := le_max_left _ _
        linarith
      have hCU_hb : (S.c₂ k : ℝ) + S.C_inf k ≤ C_U :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hCU_one : 1 ≤ C_U :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hCU_pos : 0 ≤ C_U := le_trans zero_le_one hCU_one
      have h_step1 :
          weilHeight E Sp L.tau_fin A.tau_arch ≤
            C_U * (1 + weilHeight E Sp L.H_fin A.H_arch +
              Real.log (L.N : ℝ) + Real.log (1 + A.B)) := by
        nlinarith
      have hA1 : 1 ≤ S.A₁ k := S.A₁_ge_one k
      have h_step2 :
          1 + weilHeight E Sp L.H_fin A.H_arch + Real.log (L.N : ℝ) + Real.log (1 + A.B) ≤
            (1 + S.A₁ k) * (1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B)) := by
        nlinarith
      have h_step3 : C_U * (1 + S.A₁ k) ≤ globalConstant S := by
        unfold globalConstant
        exact Finset.le_sup' (fun j => stratumConstant (S.c₁ j) (S.c₂ j) (S.C_inf j) * (1 + S.A₁ j))
          (Finset.mem_univ k)
      have h_rhs_nonneg : 0 ≤ 1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B) := by
        linarith
      calc
        weilHeight E Sp L.tau_fin A.tau_arch
          ≤ C_U * (1 + weilHeight E Sp L.H_fin A.H_arch +
              Real.log (L.N : ℝ) + Real.log (1 + A.B)) := h_step1
        _ ≤ C_U * ((1 + S.A₁ k) * (1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B))) :=
            mul_le_mul_of_nonneg_left h_step2 hCU_pos
        _ = (C_U * (1 + S.A₁ k)) * (1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B)) := by
            ring
        _ ≤ globalConstant S * (1 + h_b + Real.log (L.N : ℝ) + Real.log (1 + A.B)) :=
            mul_le_mul_of_nonneg_right h_step3 h_rhs_nonneg
  · exact section2_galois_descent_proved

end AbsoluteHodgeHeights
