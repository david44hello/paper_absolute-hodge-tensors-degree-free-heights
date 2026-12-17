# What to Read — Verification Guide for `AbsoluteHodgeHeightsLean`

This guide gives a self-contained reading order for checking the Lean 4 (`v4.35.0`, Mathlib `v4.35.0`)
formalization of *Absolute Hodge Tensors on Abelian Varieties Satisfy Degree-Free Height Bounds*
(posted edition `v1.02`, Zenodo `10.5281/zenodo.25151866`, Concept `10.5281/zenodo.25151865`,
Hexagon `2612.01666`).

## 1. Reading Order (Trust Surface First)
1. **`AbsoluteHodgeHeights/Defs/WeilHeight.lean`** — Defines `NumberFieldPlaces` (number field degree
   `deg = [E : ℚ] > 0`, archimedean local degrees summing to `deg`, finite places above each rational
   prime `p` with local degrees summing to `deg`), `padicInvAbsNat` (`|n|_v⁻¹ = p^{v_p(n)}`),
   `finHeightSum`, `archHeightSum`, `weilHeight`, `coordMaxNorm`, and `poincareUpperBound`.
   Note: `finHeightSum` and `weilHeight` are numerical sums over a supplied finite prime set `S`;
   on sufficient prime support covering all nontrivial valuations of coordinates and clearing factors,
   `finHeightSum` equals the finite-place contribution and `weilHeight` equals the full absolute
   logarithmic Weil height.
2. **`AbsoluteHodgeHeights/Defs/HodgeAndTensors.lean`** — Defines:
   - `AbsoluteHodgeRealizations` (Section 2.1 Galois descent interface; `Del82`),
   - `PolarizedHodgeData` (`H(x, y) := Q(C_Weil x, conj y)`, `FixedByConjAndWeil`, `orthoQ`, `orthoH`),
   - `TensorWord` (`weight`, `balancedDegree`), `TensorPow` (`PiTensorProduct`), `tensorPowMap`,
     `pairingAdjoint`, `liftBalancedEnd`, `latticeTensorPow`,
   - `MotivatedExpr` (including `ℚ`-linear combinations `add`, `smul`) & `RationalComparisonInput`
     (`Sch13`/`CK19` + `And96` + open motivated-presentation bridge),
   - `StableCurveBKFInput` (`BMS18` Thm. 4.28, `CK19` Prop. 6.8 / §8.2 / Thm. 8.7 + `K ∩ 𝒪_{C_p} = R`),
   - `Level34CoverInput` (`PdJ95` §2.3, `m ≥ 3` + cleared-coordinate data `x₀`, `scale_c1N`, `clearedNorm`),
   - `ArchimedeanBoundaryInput` (`Del70` II.5.4/II.7.9 + separated `frameFactor`, `siegelDist`,
     `hodgeFactor`, `snc_comparable`, `norm_transfer`) & `archConstant`,
   - `StratumHeightBound` (assumed as an input, not constructed via Noetherian induction inside Lean),
     `stratumConstant`, `globalConstant`, and concrete Mathlib `hilbertSchmidtNormSq`,
     `hilbertSchmidtNorm`, `orthoProjEnd` on any finite-dimensional complex `InnerProductSpace ℂ V`.
3. **`AbsoluteHodgeHeights/Paper/Statements.lean`** — All **26** top-level theorem statements
   (matching the frozen Comparator challenge `comparator/Challenge/Statements.lean` verbatim, which
   imports `AbsoluteHodgeHeights.Defs.*` plus `Mathlib.Analysis.SpecialFunctions.Pow.Real` and
   `Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic`):
   - **16 standalone algebraic, linear-algebraic, and numerical lemmas under their displayed hypotheses** (`PROVED`),
   - **9 associated conditional deductions** (`PROVED_GIVEN`) with explicit typed hypotheses,
   - **1 non-vacuity witness theorem** (`nonvacuity_all_packages`), separately inhabiting
     `NumberFieldPlaces` for every positive degree `d ≥ 1` and each interface structure (without
     asserting a joint geometric abelian-scheme model).
4. **Proof modules (`AbsoluteHodgeHeights/Proofs/`, importing `Defs/` and Mathlib — never `Paper/Statements`;
   note `Proofs/WeilHeightSum.lean` also imports `Proofs/ArchimedeanBounds.lean`):**
   - `Proofs/WeilHeightSum.lean` — Galois descent, conjugate Hodge norm invariance, equivalent
     finite-place division helper (`finite_bound_from_cleared_data`), exact `[E : ℚ]` cancellation
     in `section4_finite_height_sum` via `Nat.prod_factorization_pow_eq_self`, and Theorem 1.1
     assembly chaining Proposition 5.1.
   - `Proofs/ArchimedeanBounds.lean` — Radial Gronwall polynomial bound, upper-half-plane Poincaré
     distance bound, `1 + |log r| ≤ r⁻¹` and SNC vanishing-order domination, exponential-of-Siegel-distance
     collapse, and Proposition 5.1 assembly (`archConstant`).
   - `Proofs/ProjectorHodgeNorm.lean` — `W^{⊥_Q} = W^{⊥_H}`, complex `InnerProductSpace ℂ`
     Hilbert–Schmidt theorem `‖e_W‖_HS = √(finrank W) ≤ √(finrank V)` (`Submodule.starProjection_inner_eq_zero`,
     `LinearMap.trace_comp_comm'`, `LinearMap.trace_id`), and Corollary 1.2 assembly chaining Theorem 1.1.
   - `Proofs/CurveAndComparison.lean` — Weight-0 tensor balancing, Bertini pairing retraction,
     tensor-power recovery and denominator tracking, 1D trace uniqueness, Poincaré adjunction,
     inverse Lefschetz commutation, motivated-cycle structural induction, Lemma 3.1, the
     injective-vanishing step for integral `E_1`-degeneration, `K ∩ 𝒪_{C_p} = R` descent, Lemma 4.1,
     level-3/4 prime coverage, and Proposition 4.2.
   - `Proofs/NonVacuity.lean` — Explicit separate witnesses inhabiting `NumberFieldPlaces` (any
     degree `d ≥ 1`) and every interface structure.

## 2. Quantifier Order & What Is vs. Is Not Formalized
- **Degree independence (`theorem1_1_universal_degree_free_height_bound`):** `∃ C > 0` (`globalConstant S`)
  is quantified *outside* `∀ (E : NumberFieldPlaces)`, so `C` cannot depend on `[E : ℚ] = E.deg`,
  the stratum `k`, the prime set `Sp`, `N`, or `A.B` (requiring `L.latticeIntegral` over `Sp`,
  matching stratum parameters, and the stratum height inequality `h(b') ≤ A_1(k)(1 + h(b))`;
  Galois descent enters as a separate conjunct).
- **Subspace & degree independence (`corollary1_2_orthogonal_projector_height_bound`):** `∃ C' > 0`
  (`C * (1 + log(1 + √(finrank V)))`) is quantified *outside* both `∀ (E : NumberFieldPlaces)` and
  `∀ (W : Submodule ℂ V)` (requiring `A.B = hilbertSchmidtNorm (orthoProjEnd W)` in addition to
  Theorem 1.1's matched inputs).
- **Zero unrefereed literature inputs:** All cited foundations (`Del70`, `Del82`, `Bla94`, `And96`,
  `Sch13`, `BMS18`, `CK19`, `PdJ95`) are published refereed works.
- **Unformalized geometric/analytic bridges:** Instantiating an actual abelian scheme family into
  the abstract interfaces (algebraicity of `τ_dR`, auxiliary-variety motivated presentations,
  stable models and freeness, cleared bundle comparison on `Y_m`, SNC resolution, period map,
  Siegel Schwarz contraction, `StratumHeightBound` construction, and identifying numerical local
  norms with coordinates of the same tensor or projector) remains outside Lean. See
  [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for the exact per-structure breakdown.

## 3. Reproducing the Build & Independent Verification Summary
From `lean/`:
```bash
lake build && lake env lean PrintAxioms.lean
```
All 26 declarations check cleanly with zero `sorry`, zero custom `axiom` declarations, and only
subsets of Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
`18` targets use all three standard axioms, `6` use `propext` and `Quot.sound`, and `2`
(`section2_galois_descent` and `lemma3_1_motivated_closure`) use zero axioms.

**Independent verification summary (Lean `v4.35.0` / Mathlib `v4.35.0`):**
- **Cold build & axiom probes:** `2,533` jobs passed in `41.41 s` (exit `0`, `0` errors, `18` Lean 4.35 module-mode import warnings).
- **Whole-library native replay & export:** `8/8` nonempty library modules passed native replay (`AbsoluteHodgeHeights.lean` has imports only); all `564` safe declarations exported (`28,435` records; `evalMotivated._unsafe_rec` kept in native replay scope only). All `7/7` whole-export checker runs passed type-checking: Lean default (`31.39 s`), Lean paranoid (`38.91 s`), `Lean4Lean` (`35.08 s`, `28,432` decls), `con-leche` verified (`15.91 s`, `28,435` decls), `con-ron` verified (`8.71 s`, `28,435` decls), bundled `NanoDa` (`10.06 s`, `30,054` decls, `0` type-checking errors), and standalone `NanoDa 0.4.32` (`8.76 s`, `30,054` decls, `0` type-checking errors). (Both `NanoDa` runs are one implementation and reported one axiom pretty-printer error each; axioms were independently confirmed by Lean probes and export inventory.)
- **Comparator (`26/26` targets, exit `0`, `Your solution is okay!`):** `lake comparator` (`76.57 s`, Lean default) and `lake comparator --paranoid` (`180.16 s`, accepted by Lean paranoid, `Lean4Lean` `28,221`, bundled `NanoDa`, `con-leche` `28,224` verified, `con-ron` `28,224` verified, and Lean default).
