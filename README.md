# Absolute Hodge Tensors on Abelian Varieties Satisfy Degree-Free Height Bounds

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (December 17, 2026; first version December 13, 2026)  
**Preprint:** [Zenodo DOI 10.5281/zenodo.25151865](https://doi.org/10.5281/zenodo.25151865) (latest version) | [Hexagon 2612.01666](https://hexagonmath.org/2612.01666)  
**Companion preprint (Grothendieck–André period conjecture for abelian varieties):** [Hexagon 2612.01686](https://hexagonmath.org/2612.01686) | [Zenodo 10.5281/zenodo.25154448](https://doi.org/10.5281/zenodo.25154448)

## Summary

We prove a completely degree-free Betti-to-de Rham height bound for arbitrary fixed-degree rational Hodge tensors on smooth polarized abelian schemes over number fields. In any fixed algebraic de Rham frame, every rational Hodge tensor of type $(0,0)$ over an algebraic point has algebraic de Rham coordinates whose logarithmic Weil height is bounded linearly by the base-point height, the logarithm of its Betti denominator, and the logarithm of one plus its polarized Hodge norm—with zero dependence on the field degree and no ramification, bad-reduction, or small-prime exclusions. Consequently, orthogonal projectors onto varying rational sub-Hodge structures in any fixed polarizable pure tensor construction satisfy a degree-free bound whose constant is independent of both the field degree and the varying subspace (entering only through its Betti denominator). The proof passes to a fixed Bertini curve family and combines André's motivated-cycle theorem, Scholze's comparison, and Česnavičius–Koshikawa integral log-de Rham comparison over level-3/4 covers with Siegel-space Schwarz contraction. Elementary steps of the proofs are verified in Lean.

## Repository Contents

- [`paper/Absolute_Hodge_Tensors_Degree_Free_Height_Bounds_v2.pdf`](paper/Absolute_Hodge_Tensors_Degree_Free_Height_Bounds_v2.pdf) — Preprint (`v2`, 15 pages, standalone; MD5 `6692345bfb4b9c51b354188bd12494b7`)
- [`paper/Absolute_Hodge_Tensors_Degree_Free_Height_Bounds_v2.tex`](paper/Absolute_Hodge_Tensors_Degree_Free_Height_Bounds_v2.tex) — Standalone public LaTeX source, figures inlined (MD5 `a4355db21061927127a13ffff23c82e7`)
- The first version (`v1.02`, December 13, 2026) remains available at tag [`v1.02`](https://github.com/david44hello/paper_absolute-hodge-tensors-degree-free-heights/tree/v1.02).
- [`lean/`](lean/README.md) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization; start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)
- [`comparator/`](comparator/README.md) — Frozen Comparator challenge statements and configuration

## Formal Verification Companion

Elementary steps of the proofs are formalized in Lean 4 (zero custom axioms; checked with `lake comparator` and `nanoda 0.4.32`). The 26 compared statements comprise 16 standalone algebraic, linear-algebraic and numerical steps, 9 deductions of the paper's lemmas, propositions, Theorem 1.1 and Corollary 1.2 from explicit hypotheses packaging the cited geometric and p-adic inputs (with the constants chosen before the number field, so they cannot depend on the field degree), and 1 statement showing that each hypothesis package is satisfiable. The geometric and analytic realization of these inputs for actual abelian schemes is not formalized. Build from `lean/` with `lake build && lake env lean PrintAxioms.lean`.

## Rights

- Manuscript (`paper/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (`lean/` and `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE` and `LICENSE-APACHE`).
