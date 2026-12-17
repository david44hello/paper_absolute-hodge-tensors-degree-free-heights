# AbsoluteHodgeHeightsLean

Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization accompanying *Absolute Hodge Tensors on Abelian Varieties Satisfy Degree-Free Height Bounds* (`v1.02`, Zenodo `10.5281/zenodo.25151866`, Hexagon `2612.01666`).

This library verifies **26 declarations** in `AbsoluteHodgeHeights.Paper.Statements` with zero `sorry`, zero custom `axiom` declarations, and only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`):
- **16 standalone algebraic, linear-algebraic, and numerical lemmas under their displayed hypotheses**, including `cor1_2_orthogonal_projector_hs_norm` (`‖e_W‖_HS = √(finrank W) ≤ √(finrank V)` for any finite-dimensional complex `InnerProductSpace` and any `W : Submodule ℂ V`);
- **9 associated conditional deductions** (explicit typed interfaces separating published refereed facts from open in-paper geometric/analytic bridges), covering Galois descent, conjugate Hodge norm invariance, Lemma 3.1, Lemma 4.1, Proposition 4.2 (`L.latticeIntegral v`), Section 4.2 finite-place sum (`L.latticeIntegral` over `Sp`), Proposition 5.1, Theorem 1.1 (degree-free `C` under matching stratum parameters, `L.latticeIntegral`, and `h(b') ≤ A_1(k)(1 + h(b))`, plus separate Galois descent), and Corollary 1.2 (degree- and subspace-free `C'` under `A.B = hilbertSchmidtNorm (orthoProjEnd W)`);
- **1 non-vacuity witness theorem** (`nonvacuity_all_packages`), separately inhabiting `NumberFieldPlaces` of every positive degree `d ≥ 1` and each interface structure (without asserting a joint geometric abelian-scheme model).

See [`WHAT_TO_READ.md`](WHAT_TO_READ.md) for the module-by-module guide and checker summary, [`CLAIM_MAP.tsv`](CLAIM_MAP.tsv) for the full claim-to-declaration map, and [`AUDIT_NOTES.md`](AUDIT_NOTES.md) for the exact boundary between published external facts and unformalized geometric/analytic bridges.

## How to Verify
Install Lean 4 (`leanprover/lean4:v4.35.0`, e.g. via `elan`), then run from `lean/`:

```bash
lake build && lake env lean PrintAxioms.lean
```

The command exits with code `0` (emitting Lean 4.35 module-mode import warnings, with zero errors) and prints all 26 `#check` / `#print axioms` entries ending with:

```text
'AbsoluteHodgeHeights.nonvacuity_all_packages' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Licensed under the Apache License 2.0 (see [`../LICENSE`](../LICENSE)).
