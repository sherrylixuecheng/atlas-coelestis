import Coelestis.ChemicalGraph.CatacondensedAlternatingCount

/-! # Tests: CG-08 (extension draft) · Alternating Clar-cover counts of catacondensed benzenoids

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.ChemicalGraph

open Coelestis.ChemicalGraph Matrix

open Polynomial ZZUnimodality ZZPericondensedPoset

/-- Known answer: benzene has `ZZ = 2 + X`, with value `1` and derivative `1` at `−1`. -/
example : ((zzPoly {(0, 0)}).map (Nat.castRingHom ℤ)).eval (-1) = 1 ∧
    (derivative ((zzPoly {(0, 0)}).map (Nat.castRingHom ℤ))).eval (-1) = 1 := by
  rw [zzPoly_benzene]
  constructor <;> simp

/-- Known answer: the six-hexagon pinned system (`n = 0`) has derivative `4`, not `6`. -/
example : (derivative ((zzPoly (pinnedSystem 0)).map (Nat.castRingHom ℤ))).eval (-1) = 4 := by
  have h := (pinnedSystem_alternating_clar_counts 0).2.1
  simpa using h

/-- The pinned family is outside the scope of the catacondensed identity. -/
example (n : ℕ) : ¬ IsCatacondensedTree (pinnedSystem n) := by
  intro h
  have h1 := (catacondensed_alternating_clar_counts h).2
  have h2 := pinnedSystem_alternating_clar_counts n
  exact h2.2.2 (h2.2.1.symm.trans h1)

end CoelestisTest.ChemicalGraph
