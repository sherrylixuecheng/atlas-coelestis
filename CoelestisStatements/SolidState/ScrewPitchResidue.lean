import CoelestisStatements.SolidState.CyclicSpaceGroupLift
import Mathlib.Data.Int.ModEq

/-!
# SS-03 · Screw pitch modulo a primitive axial period

Write a primitive product lattice as L × ℤ in V × ℝ. The transverse action
A has period dividing n. In a crystal A is a lattice-preserving rotation.
The affine lift shifts the axis by k/n plus an integer. The accumulated
axial translation modulo n distinguishes generator lifts up to lattice
translation, and is zero exactly when a lift satisfying the cyclic relation
exists. The orientation and generator are fixed. Centred lattices with
fractional projected axial translations and space-group conjugacy lie
outside this result.
-/

set_option autoImplicit false
namespace Coelestis.SolidState

variable {V : Type*} [AddCommGroup V]

/-- A transverse shift u and an integral axial shift m change the representative. -/
noncomputable def screwPitchLift (A : V →+ V) (n : ℕ) (k : ℤ) (u : V) (m : ℤ)
    (x : V × ℝ) : V × ℝ :=
  (A x.1 + u, x.2 + ((m : ℝ) + (k : ℝ) / n))

/-- The transverse norm and the axial winding separate after n iterations. -/
theorem screwPitchLift_power (A : V →+ V) (n : ℕ) (hn : 0 < n)
    (hperiod : ∀ v, (A : V → V)^[n] v = v) (k : ℤ) (u : V) (m : ℤ) (x : V × ℝ) :
    (screwPitchLift A n k u m)^[n] x =
      (x.1 + cyclicLiftNorm A n u, x.2 + (((n : ℤ) * m + k : ℤ) : ℝ)) := by
  sorry

/-- Two pitch numerators give the same lift up to a translation in L × ℤ
exactly when they are congruent modulo n. -/
theorem screwPitchLift_equiv_iff (A : V →+ V) (L : AddSubgroup V)
    (n : ℕ) (hn : 0 < n) (k r : ℤ) :
    (∃ u : L, ∃ m : ℤ, screwPitchLift A n k (u : V) m = screwPitchLift A n r 0 0) ↔
      k ≡ r [ZMOD (n : ℤ)] := by
  sorry

/-- The cyclic relation splits for some translated lift exactly at residue zero. -/
theorem screwPitchLift_splits_iff (A : V →+ V) (L : AddSubgroup V)
    (n : ℕ) (hn : 0 < n) (hperiod : ∀ v, (A : V → V)^[n] v = v) (k : ℤ) :
    (∃ u : L, ∃ m : ℤ, ∀ x, (screwPitchLift A n k (u : V) m)^[n] x = x) ↔
      k ≡ 0 [ZMOD (n : ℤ)] := by
  sorry

end Coelestis.SolidState
