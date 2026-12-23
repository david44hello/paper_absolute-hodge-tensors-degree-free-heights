# Absolute Hodge Tensors on Abelian Varieties Satisfy Degree-Free Height Bounds

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (first version December 13, 2026)  
**Preprint:** [Zenodo DOI 10.5281/zenodo.25151865](https://doi.org/10.5281/zenodo.25151865) (latest version) | [Hexagon 2612.01666](https://hexagonmath.org/2612.01666) | [MathPreprints](https://mathpreprints.org/JWAKY.FSTAD)  
**Companion preprint (Grothendieck–André period conjecture for abelian varieties):** [Hexagon 2612.01686](https://hexagonmath.org/2612.01686) | [Zenodo 10.5281/zenodo.25154448](https://doi.org/10.5281/zenodo.25154448)

## Summary

We prove a completely degree-free Betti-to-de Rham height bound for arbitrary fixed-degree rational Hodge tensors on smooth polarized abelian schemes over number fields. In any fixed algebraic de Rham frame, every rational Hodge tensor of type (0,0) over an algebraic point has algebraic de Rham coordinates whose logarithmic Weil height is bounded linearly by the base-point height, the logarithm of its Betti denominator, and the logarithm of one plus its polarized Hodge norm—with zero dependence on the field degree and no ramification, bad-reduction, or small-prime exclusions. Consequently, orthogonal projectors onto varying rational sub-Hodge structures in any fixed polarizable pure tensor construction satisfy a degree-free bound whose constant is independent of both the field degree and the varying subspace (entering only through its Betti denominator). The proof passes to a fixed Bertini curve family and combines André's motivated-cycle theorem, Scholze's comparison, and Česnavičius–Koshikawa integral log-de Rham comparison over level-3/4 covers with Siegel-space Schwarz contraction.

## Repository Contents

- [`paper/Absolute_Hodge_Tensors_Degree_Free_Height_Bounds_v3.pdf`](paper/Absolute_Hodge_Tensors_Degree_Free_Height_Bounds_v3.pdf) — Preprint (`v3`, 15 pages, standalone)
- [`paper/Absolute_Hodge_Tensors_Degree_Free_Height_Bounds_v3.tex`](paper/Absolute_Hodge_Tensors_Degree_Free_Height_Bounds_v3.tex) — Standalone public LaTeX source with figures inlined
- Earlier versions remain available at tags [`v1.02`](https://github.com/david44hello/paper_absolute-hodge-tensors-degree-free-heights/tree/v1.02) and [`v2`](https://github.com/david44hello/paper_absolute-hodge-tensors-degree-free-heights/tree/v2).
- [`lean/`](lean/README.md) — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization at tag [`v2`](https://github.com/david44hello/paper_absolute-hodge-tensors-degree-free-heights/tree/v2/lean); start with [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)
- [`comparator/`](comparator/README.md) — Frozen Comparator challenge statements and configuration

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_absolute-hodge-tensors-degree-free-heights/tree/v2/lean (checked with lake comparator using nanoda 0.4.32). Of the 26 compared statements, 16 standalone algebraic, linear-algebraic, and numerical lemmas (weight-0 balancing, Bertini retraction, tensor-power recovery, and denominator tracking in Section 2, the structural steps behind Lemmas 3.1 and 4.1, level-3/4 prime coverage in Proposition 4.2, radial Gronwall, Poincaré-distance, and logarithm-to-polynomial bounds in Proposition 5.1, and, for Corollary 1.2, coincidence of the Q- and H-orthogonal complements and the Hilbert–Schmidt identity ||e_W|| = sqrt(rank W)) are proved under their displayed hypotheses (taking the Bertini pairing proportionality, fixed integral denominator bounds for the Bertini maps, and Weil-operator and conjugation stability of W as hypotheses rather than establishing those geometric premises), 9 conditional deductions (two steps of Section 2.1, Lemmas 3.1 and 4.1, Proposition 4.2, the finite-place sum (9), Proposition 5.1, Theorem 1.1, and Corollary 1.2) are proved from explicit hypotheses packaging the cited geometric and p-adic inputs passed as theorem inputs (not formalized in Lean, and not custom Lean axioms, with the constant in Theorem 1.1 and Corollary 1.2 quantified before the number field and before W), and 1 statement shows that each hypothesis package, taken separately, is satisfiable. The formal height sums use supplied finite prime sets (identifying them with full Weil heights additionally requires sufficient prime support); the realization of these inputs for actual abelian schemes (algebraicity of de Rham realizations, motivated presentations, stable curve models and integral comparison, level-3/4 covers, the period map with Siegel-space Schwarz contraction, Noetherian stratification, and identifying the local norms with coordinates of a single tensor), and therefore Theorem 1.1 and Corollary 1.2 for actual abelian schemes, are not formalized as stated.

## Rights

- Manuscript (`paper/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (`lean/` and `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE` and `LICENSE-APACHE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (2 files: PDF, source archive) | RFC 3161 (DigiCert): `2026-12-23 13:17:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981310** (`2026-12-23 13:40:58 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
