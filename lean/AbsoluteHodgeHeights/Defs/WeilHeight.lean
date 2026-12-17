import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Weil Height Definitions (Section 1.1)

Formalization of the absolute logarithmic Weil height
`h(1, x) = (1 / [E : ℚ]) ∑_{w ∈ M_E} [E_w : ℚ_w] log max(1, |x_1|_w, ..., |x_r|_w)`
over a number field `E` of arbitrary degree `deg = [E : ℚ] ≥ 1`, split into finite places
`v ∤ ∞` (grouped by rational primes `p` with `∑_{v | p} [E_v : ℚ_p] = [E : ℚ]`) and
archimedean places `v | ∞` (with `∑_{v | ∞} [E_v : ℝ] = [E : ℚ]`).

Note: `finHeightSum` and `weilHeight` sum over a supplied finite set `S` of rational primes;
they equal the full logarithmic Weil height whenever `S` contains all primes where the
coordinates (or clearing factors) have nontrivial valuation.
-/

namespace AbsoluteHodgeHeights

/-- Place-degree data of a number field `E / ℚ` of degree `deg = [E : ℚ] ≥ 1`.
Encodes the local-to-global degree identities `∑_{v | ∞} [E_v : ℝ] = [E : ℚ]` and
`∑_{v | p} [E_v : ℚ_p] = [E : ℚ]` for every rational prime `p`. -/
structure NumberFieldPlaces where
  /-- Field degree `[E : ℚ]`. -/
  deg : ℕ
  /-- Field degree is strictly positive. -/
  deg_pos : 0 < deg
  /-- Type of archimedean places `v | ∞` of `E`. -/
  VArch : Type
  /-- Finitely many archimedean places. -/
  [fintypeVArch : Fintype VArch]
  /-- Local archimedean degree `[E_v : ℝ]` (`1` for real, `2` for complex). -/
  archDeg : VArch → ℕ
  /-- Archimedean degree sum `∑_{v | ∞} [E_v : ℝ] = [E : ℚ]`. -/
  sum_archDeg : ∑ v : VArch, archDeg v = deg
  /-- Type of finite places `v ∤ ∞` of `E`. -/
  VFin : Type
  /-- Decidable equality on finite places. -/
  [decEqVFin : DecidableEq VFin]
  /-- Finite places of `E` lying above a rational prime `p`. -/
  placesOver : ℕ → Finset VFin
  /-- Local nonarchimedean degree `[E_v : ℚ_p]`. -/
  finDeg : VFin → ℕ
  /-- Local-to-global degree identity at every prime `p`: `∑_{v | p} [E_v : ℚ_p] = [E : ℚ]`. -/
  sum_finDeg : ∀ p : ℕ, Nat.Prime p → ∑ v ∈ placesOver p, finDeg v = deg
  /-- Places above distinct primes are disjoint. -/
  disjoint_placesOver : ∀ p q : ℕ, p ≠ q → Disjoint (placesOver p) (placesOver q)

attribute [instance] NumberFieldPlaces.fintypeVArch NumberFieldPlaces.decEqVFin

/-- Normalized `p`-adic inverse absolute value `|n|_v⁻¹ = p^{v_p(n)}` of a positive integer `n`
at a finite place `v | p` under the normalization `|p|_v = p⁻¹`. -/
noncomputable def padicInvAbsNat (p n : ℕ) : ℝ :=
  (p : ℝ) ^ (n.factorization p)

/-- Finite-place weighted logarithmic sum
`(1 / [E : ℚ]) ∑_{p ∈ S} ∑_{v | p} [E_v : ℚ_p] log max(1, f v)` over a finite set `S` of primes.
Equals the full finite-place height contribution whenever `S` covers all contributing primes. -/
noncomputable def finHeightSum (E : NumberFieldPlaces) (S : Finset ℕ) (f : E.VFin → ℝ) : ℝ :=
  (1 / (E.deg : ℝ)) *
    ∑ p ∈ S, ∑ v ∈ E.placesOver p, (E.finDeg v : ℝ) * Real.log (max 1 (f v))

/-- Archimedean-place weighted logarithmic sum
`(1 / [E : ℚ]) ∑_{v | ∞} [E_v : ℝ] log max(1, g v)`. -/
noncomputable def archHeightSum (E : NumberFieldPlaces) (g : E.VArch → ℝ) : ℝ :=
  (1 / (E.deg : ℝ)) *
    ∑ v : E.VArch, (E.archDeg v : ℝ) * Real.log (max 1 (g v))

/-- Numerical logarithmic Weil height sum `h(1, x)` on affine coordinates with initial `1`,
given finite-place norms `f` over prime support `S` and archimedean norms `g`.
Equals the full absolute logarithmic Weil height when `S` contains all supporting primes. -/
noncomputable def weilHeight (E : NumberFieldPlaces) (S : Finset ℕ)
    (f : E.VFin → ℝ) (g : E.VArch → ℝ) : ℝ :=
  finHeightSum E S f + archHeightSum E g

/-- Coordinate maximum norm `H_v(b) = max(1, |b_1|_v, ..., |b_s|_v)` of an affine point `b`
in `𝔸^s` at a place `v`. -/
def coordMaxNorm {s : ℕ} (coords : Fin s → ℝ) : ℝ :=
  Finset.univ.fold max 1 coords

/-- Explicit uniform upper-half-plane Poincaré path-length bound
`|log(y / y₀)| + |x - x₀| / min(y, y₀)` between `ζ = x + i y` and `ζ₀ = x₀ + i y₀`
(Section 5, proof of Proposition 5.1). -/
noncomputable def poincareUpperBound (x y x₀ y₀ : ℝ) : ℝ :=
  |Real.log (y / y₀)| + |x - x₀| / min y y₀

end AbsoluteHodgeHeights
