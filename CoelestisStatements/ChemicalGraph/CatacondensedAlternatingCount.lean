import Conjectures.ZZUnimodality.BlockGraph.BlockGraphIdentity
import Conjectures.ZZUnimodality.DarrochAndPinned.Consequences
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# CG-08 (extension draft) · Alternating Clar-cover counts of catacondensed benzenoids

**Theory and setting.** Clar covers of a finite hexagonal system `H` counted by their number of
sextets (`ZZUnimodality.zzPoly`), with `H` catacondensed (`IsCatacondensedTree`).

**Result.** Evaluated over the integers at `−1`, the ZZ polynomial of a catacondensed system is `1`
and its derivative is the number of hexagons: covers with an even number of sextets outnumber
those with an odd number by exactly one. For the pericondensed pinned family with `2n + 6` hexagons
the value is still `1` but the derivative is `n + 4`, so the catacondensed hypothesis cannot be
dropped from the second identity.

**Proof sketch.** The vendored identity `zzPoly H = (indepPoly B).comp (X + 1)` turns the value and
derivative at `−1` into the constant and linear coefficients of an independence polynomial with
one vertex per hexagon. Those coefficients count the empty set and the singletons.

Catalogue id: CG-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open Polynomial ZZUnimodality ZZPericondensedPoset

/-- For a catacondensed system the signed count of Clar covers by number of sextets is `1`, and the
derivative of the ZZ polynomial at `−1` is the number of hexagons. -/
theorem catacondensed_alternating_clar_counts {H : Finset Cell} (hTree : IsCatacondensedTree H) :
    ((zzPoly H).map (Nat.castRingHom ℤ)).eval (-1) = 1 ∧
      (derivative ((zzPoly H).map (Nat.castRingHom ℤ))).eval (-1) = H.card := by
  sorry

/-- The pinned pericondensed systems have value `1` and derivative `n + 4` at `−1`, while the
number of hexagons is `2n + 6`. -/
theorem pinnedSystem_alternating_clar_counts (n : ℕ) :
    ((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℤ)).eval (-1) = 1 ∧
      (derivative ((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℤ))).eval (-1) = n + 4 ∧
      (n + 4 : ℤ) ≠ (pinnedSystem n).card := by
  sorry

end Coelestis.ChemicalGraph
