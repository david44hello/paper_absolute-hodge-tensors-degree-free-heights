import AbsoluteHodgeHeights.Defs.WeilHeight
import AbsoluteHodgeHeights.Defs.HodgeAndTensors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Proofs: Archimedean Boundary Growth and Siegel-Space Schwarz Contraction (Section 5)

Proves (importing only `Defs/`):
- `prop5_1_radial_gronwall_poly_proved`
- `prop5_1_log_to_poly_bound_proved`
- `prop5_1_siegel_poincare_distance_proved`
- `prop5_1_uniform_archimedean_bound_proved`
-/

namespace AbsoluteHodgeHeights

private lemma finset_prod_le_prod_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hih : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    have hga : 0 ≤ g a := le_trans hfa hfga
    calc
      f a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, f i := mul_le_mul_of_nonneg_right hfga hfs
      _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left hih hga

theorem prop5_1_radial_gronwall_poly_proved (r K : ℝ) (hr₀ : 0 < r) (hr₁ : r ≤ (1 : ℝ) / 2)
    (hK : 0 ≤ K) :
    Real.exp (K * Real.log (1 / (2 * r))) ≤ r ^ (-K) := by
  have h2r_pos : 0 < 2 * r := by linarith
  have hdiv_pos : 0 < 1 / (2 * r) := div_pos one_pos h2r_pos
  have hdiv_le : 1 / (2 * r) ≤ r⁻¹ := by
    rw [one_div]
    exact inv_anti₀ hr₀ (by linarith)
  have hlog_le : Real.log (1 / (2 * r)) ≤ -Real.log r := by
    calc
      Real.log (1 / (2 * r)) ≤ Real.log (r⁻¹) := Real.log_le_log hdiv_pos hdiv_le
      _ = -Real.log r := Real.log_inv r
  have hmul_le : K * Real.log (1 / (2 * r)) ≤ Real.log r * (-K) := by
    nlinarith
  rw [Real.rpow_def_of_pos hr₀]
  exact Real.exp_le_exp.mpr hmul_le

theorem prop5_1_log_to_poly_bound_proved :
    (∀ r : ℝ, 0 < r → r ≤ 1 → 1 + |Real.log r| ≤ r⁻¹) ∧
    (∀ (a : ℕ) (t : Fin a → ℝ) (m : Fin a → ℕ),
      (∀ i, 0 < t i) → (∀ i, t i ≤ 1) → (∀ i, 1 ≤ m i) →
      (∏ i : Fin a, (t i)⁻¹) ≤ (∏ i : Fin a, (t i) ^ (m i))⁻¹) := by
  constructor
  · intro r hr₀ hr₁
    have hlog_nonpos : Real.log r ≤ 0 := Real.log_nonpos (le_of_lt hr₀) hr₁
    rw [abs_of_nonpos hlog_nonpos, ← Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hr₀)
    linarith
  · intro a t m ht₀ ht₁ hm
    have hprod_pos : 0 < ∏ i : Fin a, (t i) ^ (m i) :=
      Finset.prod_pos (fun i _ => pow_pos (ht₀ i) (m i))
    have hprod_le : ∏ i : Fin a, (t i) ^ (m i) ≤ ∏ i : Fin a, t i := by
      apply finset_prod_le_prod_real
      · intro i _
        exact pow_nonneg (le_of_lt (ht₀ i)) (m i)
      · intro i _
        calc
          (t i) ^ (m i) ≤ (t i) ^ 1 := pow_le_pow_of_le_one (le_of_lt (ht₀ i)) (ht₁ i) (hm i)
          _ = t i := pow_one (t i)
    calc
      (∏ i : Fin a, (t i)⁻¹) = (∏ i : Fin a, t i)⁻¹ := by rw [Finset.prod_inv_distrib]
      _ ≤ (∏ i : Fin a, (t i) ^ (m i))⁻¹ := inv_anti₀ hprod_pos hprod_le

theorem prop5_1_siegel_poincare_distance_proved
    (a : ℕ) (x₀ y₀ : Fin a → ℝ) (hy₀ : ∀ i, 0 < y₀ i)
    (M D_compact L_S : ℝ) (hM : 0 ≤ M) (hD : 0 ≤ D_compact) (hL : 0 ≤ L_S) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (x t : Fin a → ℝ),
        (∀ i, |x i - x₀ i| ≤ M) →
        (∀ i, 0 < t i) →
        (∀ i, t i ≤ (1 : ℝ) / 2) →
        L_S * (D_compact + ∑ i : Fin a,
          poincareUpperBound (x i) ((1 / (2 * Real.pi)) * Real.log (1 / t i)) (x₀ i) (y₀ i)) ≤
        C₁ * (1 + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|)) := by
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let y_min : ℝ := (1 / (2 * Real.pi)) * Real.log 2
  have hy_min_pos : 0 < y_min := by positivity
  let c_min : Fin a → ℝ := fun i => min y_min (y₀ i)
  have hc_min_pos : ∀ i, 0 < c_min i := fun i => lt_min hy_min_pos (hy₀ i)
  let K_i : Fin a → ℝ := fun i =>
    max |Real.log (2 * Real.pi * y₀ i)| |Real.log (y₀ i / y_min)| + M / c_min i
  have hK_i_nonneg : ∀ i, 0 ≤ K_i i := fun i =>
    add_nonneg (le_trans (abs_nonneg _) (le_max_left _ _)) (div_nonneg hM (le_of_lt (hc_min_pos i)))
  let K_const : ℝ := D_compact + ∑ i : Fin a, K_i i
  have hK_nonneg : 0 ≤ K_const := add_nonneg hD (Finset.sum_nonneg (fun i _ => hK_i_nonneg i))
  let C₁ : ℝ := L_S * (1 + K_const) + 1
  refine ⟨C₁, by positivity, ?_⟩
  intro x t hx ht₀ ht_half
  have hterm : ∀ i : Fin a,
      poincareUpperBound (x i) ((1 / (2 * Real.pi)) * Real.log (1 / t i)) (x₀ i) (y₀ i) ≤
      Real.log (1 + |Real.log (t i)|) + K_i i := by
    intro i
    unfold poincareUpperBound
    have hti_le1 : t i ≤ 1 := le_trans (ht_half i) (by norm_num)
    have hlog_neg : Real.log (t i) ≤ 0 := Real.log_nonpos (le_of_lt (ht₀ i)) hti_le1
    have hlog_inv : Real.log (1 / t i) = |Real.log (t i)| := by
      rw [one_div, Real.log_inv, abs_of_nonpos hlog_neg]
    have h2_le_inv : (2 : ℝ) ≤ 1 / t i := by
      rw [le_div_iff₀ (ht₀ i)]
      linarith [ht_half i]
    have hlog2_le : Real.log 2 ≤ Real.log (1 / t i) :=
      Real.log_le_log (by norm_num) h2_le_inv
    let y : ℝ := (1 / (2 * Real.pi)) * Real.log (1 / t i)
    have hy_ge : y_min ≤ y :=
      mul_le_mul_of_nonneg_left hlog2_le (by positivity)
    have hy_pos : 0 < y := lt_of_lt_of_le hy_min_pos hy_ge
    have hmin_ge : c_min i ≤ min y (y₀ i) := min_le_min hy_ge le_rfl
    have hfrac_le : |x i - x₀ i| / min y (y₀ i) ≤ M / c_min i := by
      calc
        |x i - x₀ i| / min y (y₀ i) ≤ M / min y (y₀ i) :=
          div_le_div_of_nonneg_right (hx i) (le_of_lt (lt_of_lt_of_le (hc_min_pos i) hmin_ge))
        _ ≤ M / c_min i := div_le_div_of_nonneg_left hM (hc_min_pos i) hmin_ge
    have hlog_upper : Real.log (y / y₀ i) ≤
        Real.log (1 + |Real.log (t i)|) + |Real.log (2 * Real.pi * y₀ i)| := by
      have hy_div_eq : y / y₀ i = |Real.log (t i)| / (2 * Real.pi * y₀ i) := by
        dsimp only [y]
        rw [hlog_inv]
        ring
      have hdenom_pos : 0 < 2 * Real.pi * y₀ i := mul_pos hpi_pos (hy₀ i)
      have habs_pos : 0 < |Real.log (t i)| := by
        rw [← hlog_inv]; exact lt_of_lt_of_le hlog2_pos hlog2_le
      have hle1 : y / y₀ i ≤ (1 + |Real.log (t i)|) / (2 * Real.pi * y₀ i) := by
        rw [hy_div_eq]
        exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hdenom_pos)
      calc
        Real.log (y / y₀ i)
          ≤ Real.log ((1 + |Real.log (t i)|) / (2 * Real.pi * y₀ i)) :=
            Real.log_le_log (div_pos hy_pos (hy₀ i)) hle1
        _ = Real.log (1 + |Real.log (t i)|) - Real.log (2 * Real.pi * y₀ i) :=
            Real.log_div (by positivity) (ne_of_gt hdenom_pos)
        _ ≤ Real.log (1 + |Real.log (t i)|) + |Real.log (2 * Real.pi * y₀ i)| := by
            linarith [neg_abs_le (Real.log (2 * Real.pi * y₀ i))]
    have hlog_lower : -Real.log (y / y₀ i) ≤
        Real.log (1 + |Real.log (t i)|) + |Real.log (y₀ i / y_min)| := by
      have hlog1_nonneg : 0 ≤ Real.log (1 + |Real.log (t i)|) :=
        Real.log_nonneg (by linarith [abs_nonneg (Real.log (t i))])
      have hneg_eq : -Real.log (y / y₀ i) = Real.log (y₀ i / y) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg_eq]
      have hle : y₀ i / y ≤ y₀ i / y_min :=
        div_le_div_of_nonneg_left (le_of_lt (hy₀ i)) hy_min_pos hy_ge
      calc
        Real.log (y₀ i / y) ≤ Real.log (y₀ i / y_min) :=
          Real.log_le_log (div_pos (hy₀ i) hy_pos) hle
        _ ≤ |Real.log (y₀ i / y_min)| := le_abs_self _
        _ ≤ Real.log (1 + |Real.log (t i)|) + |Real.log (y₀ i / y_min)| := by linarith
    have habs_log : |Real.log (y / y₀ i)| ≤
        Real.log (1 + |Real.log (t i)|) +
          max |Real.log (2 * Real.pi * y₀ i)| |Real.log (y₀ i / y_min)| := by
      rw [abs_le]
      constructor
      · have h1 := le_max_right |Real.log (2 * Real.pi * y₀ i)| |Real.log (y₀ i / y_min)|
        linarith
      · have h2 := le_max_left |Real.log (2 * Real.pi * y₀ i)| |Real.log (y₀ i / y_min)|
        linarith
    dsimp only [K_i]
    linarith
  have hsum_le :
      D_compact + ∑ i : Fin a,
          poincareUpperBound (x i) ((1 / (2 * Real.pi)) * Real.log (1 / t i)) (x₀ i) (y₀ i) ≤
        K_const + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|) := by
    have h1 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hterm i)
    have hsplit : ∑ i : Fin a, (Real.log (1 + |Real.log (t i)|) + K_i i) =
        (∑ i : Fin a, Real.log (1 + |Real.log (t i)|)) + ∑ i : Fin a, K_i i :=
      Finset.sum_add_distrib
    dsimp only [K_const]
    linarith
  have hlogsum_nonneg : 0 ≤ ∑ i : Fin a, Real.log (1 + |Real.log (t i)|) :=
    Finset.sum_nonneg (fun i _ => Real.log_nonneg (by linarith [abs_nonneg (Real.log (t i))]))
  have h2 : K_const + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|) ≤
      (1 + K_const) * (1 + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|)) := by
    nlinarith
  have h3 : L_S * (1 + K_const) ≤ C₁ := by dsimp only [C₁]; linarith
  calc
    L_S * (D_compact + ∑ i : Fin a,
        poincareUpperBound (x i) ((1 / (2 * Real.pi)) * Real.log (1 / t i)) (x₀ i) (y₀ i))
      ≤ L_S * (K_const + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|)) :=
        mul_le_mul_of_nonneg_left hsum_le hL
    _ ≤ L_S * ((1 + K_const) * (1 + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|))) :=
        mul_le_mul_of_nonneg_left h2 hL
    _ = (L_S * (1 + K_const)) * (1 + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|)) := by ring
    _ ≤ C₁ * (1 + ∑ i : Fin a, Real.log (1 + |Real.log (t i)|)) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)

theorem prop5_1_uniform_archimedean_bound_proved
    (c_SNC K_frame K_cartan C_dist C_frame C_cartan : ℝ)
    (hc : 1 ≤ c_SNC) (hKf : 0 ≤ K_frame) (hKc : 0 ≤ K_cartan) (hCd : 0 ≤ C_dist)
    (hCf : 1 ≤ C_frame) (hCc : 1 ≤ C_cartan) :
    let C_inf := archConstant c_SNC K_frame K_cartan C_dist C_frame C_cartan
    1 ≤ C_inf ∧
      ∀ (E : NumberFieldPlaces) (A : ArchimedeanBoundaryInput E),
        A.c_SNC = c_SNC → A.K_frame = K_frame → A.K_cartan = K_cartan →
        A.C_dist = C_dist → A.C_frame = C_frame → A.C_cartan = C_cartan →
        ∀ v : E.VArch,
          max 1 (A.tau_arch v) ≤ C_inf * (1 + A.B) * (A.H_arch v) ^ C_inf := by
  intro C_inf
  let K_hodge : ℝ := K_cartan * C_dist
  let K_tot : ℝ := K_frame + K_hodge
  let pref : ℝ := C_frame * C_cartan * Real.exp K_hodge * c_SNC ^ K_tot
  have hKh : 0 ≤ K_hodge := mul_nonneg hKc hCd
  have hC_ge1 : 1 ≤ C_inf := by
    dsimp only [C_inf, archConstant]
    exact le_max_left _ _
  have hC_pref : pref ≤ C_inf := by
    dsimp only [C_inf, archConstant, pref, K_tot, K_hodge]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hC_exp : K_tot ≤ C_inf := by
    dsimp only [C_inf, archConstant, K_tot, K_hodge]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨hC_ge1, ?_⟩
  intro E A hc_eq hKf_eq hKc_eq hCd_eq hCf_eq hCc_eq v
  have hHv : 1 ≤ A.H_arch v := A.H_arch_ge_one v
  have hHv_pos : 0 < A.H_arch v := lt_of_lt_of_le zero_lt_one hHv
  have hB1 : 1 ≤ 1 + A.B := by linarith [A.B_nonneg]
  have h1_le_rhs : 1 ≤ C_inf * (1 + A.B) * (A.H_arch v) ^ C_inf := by
    have hpow1 : 1 ≤ (A.H_arch v) ^ C_inf :=
      Real.one_le_rpow hHv (le_trans zero_le_one hC_ge1)
    have h12 : 1 ≤ C_inf * (1 + A.B) := by nlinarith
    nlinarith
  refine max_le h1_le_rhs ?_
  have hlog_poly := prop5_1_log_to_poly_bound_proved
  have hprod_tinv_pos : 0 < ∏ i : Fin (A.a v), (A.t v i)⁻¹ :=
    Finset.prod_pos (fun i _ => inv_pos.mpr (A.t_pos v i))
  have hprod_log_pos : 0 < ∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|) :=
    Finset.prod_pos (fun i _ => by linarith [abs_nonneg (Real.log (A.t v i))])
  have hprod_log_le :
      ∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|) ≤ ∏ i : Fin (A.a v), (A.t v i)⁻¹ := by
    apply finset_prod_le_prod_real
    · intro i _
      linarith [abs_nonneg (Real.log (A.t v i))]
    · intro i _
      exact hlog_poly.1 (A.t v i) (A.t_pos v i) (le_trans (A.t_le_half v i) (by norm_num))
  have hprod_tinv_le_snc :
      ∏ i : Fin (A.a v), (A.t v i)⁻¹ ≤ c_SNC * A.H_arch v := by
    have h1 := hlog_poly.2 (A.a v) (A.t v) (A.m v) (A.t_pos v)
      (fun i => le_trans (A.t_le_half v i) (by norm_num)) (A.m_pos v)
    have h2 := A.snc_comparable v
    rw [hc_eq] at h2
    exact le_trans h1 h2
  -- Step 1: Collapse exp(K_cartan * siegelDist) into exp(K_hodge) * (∏ (1 + |log t_i|))^K_hodge
  have hsum_log_eq :
      ∑ i : Fin (A.a v), Real.log (1 + |Real.log (A.t v i)|) =
        Real.log (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) := by
    rw [Real.log_prod]
    intro i _
    linarith [abs_nonneg (Real.log (A.t v i))]
  have hdist := A.siegelDist_bound v
  rw [hCd_eq] at hdist
  have hexp_bound :
      Real.exp (K_cartan * A.siegelDist v) ≤
        Real.exp K_hodge * (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) ^ K_hodge := by
    have h1 : K_cartan * A.siegelDist v ≤
        K_hodge + Real.log (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) * K_hodge := by
      have hm := mul_le_mul_of_nonneg_left hdist hKc
      rw [hsum_log_eq] at hm
      dsimp only [K_hodge]
      linarith
    calc
      Real.exp (K_cartan * A.siegelDist v)
        ≤ Real.exp (K_hodge +
            Real.log (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) * K_hodge) :=
          Real.exp_le_exp.mpr h1
      _ = Real.exp K_hodge *
            Real.exp (Real.log (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) * K_hodge) :=
          Real.exp_add _ _
      _ = Real.exp K_hodge * (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) ^ K_hodge := by
          rw [Real.rpow_def_of_pos hprod_log_pos]
  -- Step 2: Combine frame_bound, cartan_bound, and norm_transfer
  have hframe := A.frame_bound v
  rw [hCf_eq, hKf_eq] at hframe
  have hcartan := A.cartan_bound v
  rw [hCc_eq, hKc_eq] at hcartan
  have hhodge_bound :
      A.hodgeFactor v ≤
        C_cartan * Real.exp K_hodge * (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_hodge := by
    have hrpow_log_le :
        (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) ^ K_hodge ≤
          (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_hodge :=
      Real.rpow_le_rpow (le_of_lt hprod_log_pos) hprod_log_le hKh
    have hCc_nonneg : 0 ≤ C_cartan := le_trans zero_le_one hCc
    calc
      A.hodgeFactor v ≤ C_cartan * Real.exp (K_cartan * A.siegelDist v) := hcartan
      _ ≤ C_cartan * (Real.exp K_hodge *
            (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) ^ K_hodge) :=
          mul_le_mul_of_nonneg_left hexp_bound hCc_nonneg
      _ = (C_cartan * Real.exp K_hodge) *
            (∏ i : Fin (A.a v), (1 + |Real.log (A.t v i)|)) ^ K_hodge := by ring
      _ ≤ (C_cartan * Real.exp K_hodge) *
            (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_hodge :=
          mul_le_mul_of_nonneg_left hrpow_log_le (mul_nonneg hCc_nonneg (le_of_lt (Real.exp_pos _)))
  have hprod_fh :
      A.frameFactor v * A.hodgeFactor v ≤
        (C_frame * C_cartan * Real.exp K_hodge) *
          (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_tot := by
    have hrhs_frame_nonneg : 0 ≤ C_frame * (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_frame :=
      mul_nonneg (le_trans zero_le_one hCf) (Real.rpow_nonneg (le_of_lt hprod_tinv_pos) _)
    calc
      A.frameFactor v * A.hodgeFactor v
        ≤ (C_frame * (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_frame) * A.hodgeFactor v :=
          mul_le_mul_of_nonneg_right hframe (A.hodgeFactor_nonneg v)
      _ ≤ (C_frame * (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_frame) *
            (C_cartan * Real.exp K_hodge * (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_hodge) :=
          mul_le_mul_of_nonneg_left hhodge_bound hrhs_frame_nonneg
      _ = (C_frame * C_cartan * Real.exp K_hodge) *
            ((∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_frame *
              (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_hodge) := by ring
      _ = (C_frame * C_cartan * Real.exp K_hodge) *
            (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_tot := by
          rw [← Real.rpow_add hprod_tinv_pos K_frame K_hodge]
  -- Step 3: Substitute SNC comparability and lift exponent K_tot ≤ C_inf
  have hc_pos : 0 < c_SNC := lt_of_lt_of_le zero_lt_one hc
  have hKtot_nonneg : 0 ≤ K_tot := add_nonneg hKf hKh
  have hrpow_snc :
      (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_tot ≤ (c_SNC * A.H_arch v) ^ K_tot :=
    Real.rpow_le_rpow (le_of_lt hprod_tinv_pos) hprod_tinv_le_snc hKtot_nonneg
  have hrpow_mul :
      (c_SNC * A.H_arch v) ^ K_tot = c_SNC ^ K_tot * (A.H_arch v) ^ K_tot :=
    Real.mul_rpow (le_of_lt hc_pos) (le_of_lt hHv_pos)
  have hrpow_exp : (A.H_arch v) ^ K_tot ≤ (A.H_arch v) ^ C_inf :=
    Real.rpow_le_rpow_of_exponent_le hHv hC_exp
  have hCfc_nonneg : 0 ≤ C_frame * C_cartan * Real.exp K_hodge := by
    have hCf0 : 0 ≤ C_frame := le_trans zero_le_one hCf
    have hCc0 : 0 ≤ C_cartan := le_trans zero_le_one hCc
    exact mul_nonneg (mul_nonneg hCf0 hCc0) (le_of_lt (Real.exp_pos _))
  calc
    A.tau_arch v
      ≤ A.frameFactor v * A.hodgeFactor v * (1 + A.B) := A.norm_transfer v
    _ ≤ ((C_frame * C_cartan * Real.exp K_hodge) *
          (∏ i : Fin (A.a v), (A.t v i)⁻¹) ^ K_tot) * (1 + A.B) :=
        mul_le_mul_of_nonneg_right hprod_fh (by linarith)
    _ ≤ ((C_frame * C_cartan * Real.exp K_hodge) *
          (c_SNC * A.H_arch v) ^ K_tot) * (1 + A.B) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith)
        exact mul_le_mul_of_nonneg_left hrpow_snc hCfc_nonneg
    _ = pref * (1 + A.B) * (A.H_arch v) ^ K_tot := by
        rw [hrpow_mul]; dsimp only [pref]; ring
    _ ≤ C_inf * (1 + A.B) * (A.H_arch v) ^ K_tot := by
        have h1 : pref * (1 + A.B) ≤ C_inf * (1 + A.B) :=
          mul_le_mul_of_nonneg_right hC_pref (by linarith)
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (le_of_lt hHv_pos) _)
    _ ≤ C_inf * (1 + A.B) * (A.H_arch v) ^ C_inf :=
        mul_le_mul_of_nonneg_left hrpow_exp (by nlinarith)

end AbsoluteHodgeHeights
