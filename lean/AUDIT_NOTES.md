# Audit Notes — `AbsoluteHodgeHeights`

## 1. Formalization Scope & Paper Coverage

This Lean 4 (`v4.35.0`) library formalizes the main quantitative, algebraic, and structural
deductions associated with *Absolute Hodge Tensors on Abelian Varieties Satisfy Degree-Free
Height Bounds* (Dave Goel, posted edition `v1.02`, Zenodo `10.5281/zenodo.25151866`, Concept
`10.5281/zenodo.25151865`, Hexagon `2612.01666`), covering associated conditional deductions
for all 6 numbered results (Theorem 1.1, Corollary 1.2, Lemma 3.1, Lemma 4.1, Proposition 4.2,
Proposition 5.1) together with 16 standalone algebraic, linear-algebraic, and numerical proof-step
lemmas across Sections 2–5 and a non-vacuity witness declaration (`26` declarations in
`AbsoluteHodgeHeights/Paper/Statements.lean`).

- **Zero custom `axiom` declarations** appear anywhere in the Lean tree. Every theorem depends
  strictly on subsets of Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
- **Zero unrefereed external literature inputs** are used in any proof. All cited mathematical
  foundations (`Del70`, `Del82`, `Bla94`, `And96`, `Sch13`, `BMS18`, `CK19`, `PdJ95`) are
  published refereed works.
- **Alignment with posted `v1.02`:** During pre-proof and statement alignment against posted
  `v1.02`, no formalization-blocking discrepancy was identified between the formalized statements
  and the paper. This formalization does not constitute a line-by-line referee certification of
  the unformalized geometric proofs. (Remark 3.2, discussing the alternative semistable comparison
  route via `Gil23`/`Niz20`, and the two Open Questions in Section 6 are non-dependency discussion
  items outside the main proof.)

## 2. Classification of the 26 Declarations

- **`16` standalone algebraic, linear-algebraic, and numerical lemmas under their displayed hypotheses (`PROVED`):**
  `section2_weight_zero_balancing` (pure weight-0 arithmetic),
  `section2_bertini_pairing_retraction` (given pairing proportionality and `κ ≠ 0`),
  `section2_bertini_tensor_recovery` (given `q ∘ₗ j = id`),
  `section2_bertini_denominator_tracking` (given lattice preservation bounds on `j`, `q`, `u`),
  `lemma3_1_top_trace_unique` (given a 1D generator),
  `lemma3_1_pushforward_adjunction` (given pullback/pairing compatibility and nondegeneracy),
  `lemma3_1_inv_lefschetz_comm` (given Lefschetz commutation),
  `lemma3_1_motivated_closure` (structural induction over `MotivatedExpr`),
  `lemma4_1_e1_degeneration_integral` (the injective-vanishing step only: `ι ∘ d = 0` with `ι` injective implies `d = 0`),
  `lemma4_1_lattice_descent_OCp` (entrywise descent via `K ∩ 𝒪_{C_p} = R`),
  `prop4_2_level34_prime_coverage` (for each prime `p`, some `m ∈ {3, 4}` is coprime to `p`),
  `prop5_1_radial_gronwall_poly`,
  `prop5_1_siegel_poincare_distance`,
  `prop5_1_log_to_poly_bound`,
  `cor1_2_orthogonal_complement_coincidence` (given forward and inverse `C_Weil`-stability plus `conj`-stability),
  `cor1_2_orthogonal_projector_hs_norm` (for every finite-dimensional complex `InnerProductSpace ℂ V` and every `W : Submodule ℂ V`, `e_W^* = e_W`, `e_W^2 = e_W`, `‖e_W‖_HS^2 = finrank W`, `‖e_W‖_HS = √(finrank W) ≤ √(finrank V)`).
- **`9` associated conditional deductions (`PROVED_GIVEN`):**
  `section2_galois_descent`, `section2_conjugate_hodge_norm_invariance`,
  `lemma3_1_rational_comparison`, `lemma4_1_integral_log_dR_preservation`,
  `prop4_2_uniform_finite_bound`, `section4_finite_height_sum`,
  `prop5_1_uniform_archimedean_bound`, `theorem1_1_universal_degree_free_height_bound`,
  `corollary1_2_orthogonal_projector_height_bound`.
- **`1` non-vacuity witness theorem (`PROVED`):**
  `nonvacuity_all_packages`, inhabiting `NumberFieldPlaces` for any positive degree `d ≥ 1`
  and each interface structure separately (without asserting a joint geometric abelian-scheme model).

## 3. Route Difference Note
- `theorem1_1_universal_degree_free_height_bound` (`C01`) invokes `section4_finite_height_sum_proved`
  in `Proofs/WeilHeightSum.lean`, which uses the equivalent internal finite-place helper
  `finite_bound_from_cleared_data` in `Proofs/WeilHeightSum.lean` rather than importing
  `prop4_2_uniform_finite_bound_proved` from `Proofs/CurveAndComparison.lean`. Both prove the
  exact same local inequality from the same `Level34CoverInput` fields.

## 4. Precise Boundary Between Published External Facts and Open In-Paper Geometric Bridges

Every structure hypothesis below is separately inhabited (`nonvacuity_all_packages`). Below we
separate published refereed facts from unformalized geometric or analytic bridges:

1. **`AbsoluteHodgeRealizations` (Section 2.1; Theorem 1.1 descent clause):**
   - *Published refereed input:* Deligne (`Del82`, Prop. 2.9 including proof (b)(ii), Rem. 2.10, Thm. 2.11).
   - *Formalized in Lean:* Single-prime `ℓ`-adic `Gal(ℚ̄/F)`-invariance implies `τ_dR` descends to `F` via equivariance and injectivity.
   - *Unformalized geometric bridge:* Constructing the abelian fiber, algebraicity of `τ_dR`, and actual Galois actions on cohomology. The descent clause in `theorem1_1_universal_degree_free_height_bound` is a separate conjunct from the numerical height bound.
2. **`PolarizedHodgeData` (Section 2.1; Corollary 1.2):**
   - *Formalized in Lean:* Equality `‖τ^σ‖_Hod = ‖τ‖_Hod` from `FixedByConjAndWeil` (`conj x = x ∧ C_Weil x = x`) and matching polarization contractions `Q(τ^σ, τ^σ) = Q(τ, τ)`; and `W^{⊥_Q} = W^{⊥_H}` for any subset `W` stable under `C_Weil`, `C_Weil.symm`, and `conj`.
   - *Scope notes:* `FixedByConjAndWeil` records only the two identities used in the norm calculation (not the full Hodge decomposition; e.g., real combinations of conjugate types `(2, -2)` and `(-2, 2)` are also fixed by `C_Weil`). `H_nonneg` records diagonal positive semidefiniteness `0 ≤ (H x x).re` (sufficient for `Real.sqrt` well-definedness, without constructing a full Hermitian inner product space). `cor1_2_orthogonal_complement_coincidence` concludes only the set equality `W^{⊥_Q} = W^{⊥_H}`.
3. **`RationalComparisonInput` (Lemma 3.1):**
   - *Published refereed input:* Scholze (`Sch13`, Thms. 7.11 & 8.4; identified with `CK19 (6.7.2)`) for proper smooth `B_dR`-comparison; André (`And96`, Thm. 0.6.2) for motivated cycles on complex abelian varieties. Blasius (`Bla94`, (0.3)) uses Faltings's comparison and serves as background for the paper's direct verification of Scholze's comparison.
   - *Formalized in Lean:* 1D top-trace uniqueness, Poincaré adjunction for pushforward, inverse Lefschetz commutation, structural induction over `MotivatedExpr` (including `ℚ`-linear combinations `add`, `smul`), derivation of `compA^{⊗ l}`-intertwining of `u` from `u_expr`, derivation of `q`-compatibility from `κ⁻¹ • L⁻¹ ∘ push`, and tensor-power intertwining for `ũ = j^{⊗ l} ∘ u ∘ q^{⊗ l}`.
   - *Unformalized geometric bridge:* `MotivatedExpr` evaluates every intermediate expression in a single endomorphism space `End(H_A^{⊗ l})`; constructing this presentation from varying auxiliary smooth projective varieties over `ℂ`, spreading to `ℚ̄`, Künneth/Poincaré embedding with canceling Tate twists, and verifying generator compatibility (`hAlg`, `hPull`, `hPush`, `hCup`, `hInvL`), `comp_push`, and `comp_L` for Scholze's comparison remain open in-paper geometric inputs.
4. **`StableCurveBKFInput` (Lemma 4.1):**
   - *Published refereed input:* Bhatt–Morrow–Scholze (`BMS18`, Thm. 4.28 & Rem. 4.29) and Česnavičius–Koshikawa (`CK19`, §§8.2–8.5) for plain BKF full faithfulness on compatible pairs `(T_p, Ξ)` (no Galois equivariance assumed); `CK19` Prop. 6.8 and Thm. 8.7 (with local chart condition `(8.7.1)` allowing arbitrary nonzero nonunits and freeness of `H^1, H^2`) for literal `θ`-specialization with zero `(ζ_p - 1)` loss.
   - *Formalized in Lean:* The injective-vanishing step for integral `E_1`-degeneration (`lemma4_1_e1_degeneration_integral`), BKF lift + literal `θ`-specialization to entrywise `𝒪_{C_p}`-integrality, and descent via `K ∩ 𝒪_{C_p} = R` to an integral `R`-matrix (`lemma4_1_integral_log_dR_preservation`).
   - *Scope note:* Because `matrixOfXi` and `matrixOfOCp` take values in `K`, `EndXi` indexes `K`-defined period-lattice endomorphisms, `EndBKF` their corresponding BKF lifts, and `EndOCp` their `K`-defined specializations (an arbitrary integral endomorphism over `𝒪_{C_p}` can have entries outside `K`; identification for these restricted maps uses functorial base change plus `CK19`'s lattice equality). Existence of the stable model, freeness of `L_𝒳`, scaled étale/period-lattice preservation, tensor BKF functoriality, and the typed bridge linking the resulting integral `R`-matrix to `Level34CoverInput.latticeIntegral` remain open in-paper bridges.
5. **`Level34CoverInput` (Proposition 4.2 & Section 4.2 finite sum):**
   - *Published refereed input:* Pikaart–de Jong (`PdJ95`, §§2.3.3–2.3.7) for proper representable abelian level-`m` (`m ≥ 3`) scheme covers of `ℳ̄_{a_C}` carrying universal stable curves over `ℤ[1/m]`.
   - *Formalized in Lean:* For each prime `p`, some `m ∈ {3, 4}` is coprime to `p` (`prop4_2_level34_prime_coverage`); deduction of `max(1, ‖τ_dR‖_v) ≤ |c_1 N|_v⁻¹ · H_v(b)^{c_2}` given `L.latticeIntegral v` and positive-factor division (`|X_0|_v · H_v(b) = 1`, `|c_1 N|_v · |c_1 N|_v⁻¹ = 1`); and exact `[E : ℚ]` cancellation in `section4_finite_height_sum` (given `L.latticeIntegral` over `Sp`) via `Nat.prod_factorization_pow_eq_self`.
   - *Unformalized geometric bridge:* Construction of the graph closure `Y_m`, clearing `c_1` and `X_0^{c_2}` on affine trivializing charts, and connecting Lemma 4.1's `R`-matrix to the `L.latticeIntegral` predicate.
6. **`ArchimedeanBoundaryInput` (Proposition 5.1):**
   - *Published refereed input:* Deligne (`Del70`, II Prop. 5.4 & Thm. 7.9) for regularity and logarithmic extension of the Gauss–Manin connection.
   - *Formalized in Lean:* Radial Gronwall polynomial bound (`prop5_1_radial_gronwall_poly`), upper-half-plane Poincaré path majorant (`prop5_1_siegel_poincare_distance`), `1 + |log r| ≤ r⁻¹` and SNC vanishing-order domination (`prop5_1_log_to_poly_bound`), exponential-of-Siegel-distance collapse `exp(K_cartan * siegelDist) ≤ exp(K_hodge) * (∏ t_i⁻¹)^{K_hodge}`, and uniform archimedean bound `prop5_1_uniform_archimedean_bound` with explicit chart-only `archConstant`.
   - *Unformalized analytic/geometric bridge:* `siegelDist_bound` enters as an explicit hypothesis of `ArchimedeanBoundaryInput` (separate from the standalone path majorant `prop5_1_siegel_poincare_distance`); constructing the Hironaka SNC resolution, period map, invariant Siegel metric Schwarz contraction, Cartan decomposition bound, and frame transition remain outside Lean.
7. **`StratumHeightBound`, Theorem 1.1, and Corollary 1.2:**
   - *Formalized in Lean:* End-to-end assembly chaining `section4_finite_height_sum`, `prop5_1_uniform_archimedean_bound`, exact `[E : ℚ]` cancellation, `stratumConstant`, the assumed stratum height inequality `h(b') ≤ A_1(k)(1 + h(b))`, and finite-stratum maximum `globalConstant S` with `∃ C > 0` quantified outside arbitrary `NumberFieldPlaces E` (requiring `L.latticeIntegral` over `Sp` and matching per-stratum parameters). Corollary 1.2 chains Theorem 1.1 with `cor1_2_orthogonal_projector_hs_norm` (`‖e_W‖_HS = √(finrank W) ≤ √(finrank V)`), quantifying `∃ C' > 0` outside both `E` and arbitrary `W : Submodule ℂ V` (requiring `A.B = hilbertSchmidtNorm (orthoProjEnd W)`).
   - *Scope notes:* `StratumHeightBound` is assumed as an input rather than constructed via Noetherian induction inside Lean. `finHeightSum` and `weilHeight` are numerical sums over a supplied finite prime set `Sp`; on sufficient prime support covering all nontrivial valuations of coordinates and clearing factors, `finHeightSum` equals the finite-place contribution and `weilHeight` equals the full absolute logarithmic Weil height. Realizing a geometric family of abelian schemes and identifying the numerical local norms with coordinates of the same tensor or projector are outside Lean. `nonvacuity_all_packages` provides separate witnesses for each structure (plus arbitrary-degree `NumberFieldPlaces`) without asserting a joint geometric abelian-scheme model.
