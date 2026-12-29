import CoelestisStatements.CondensedMatter.BetheTwoMagnonNonvanishing

/-!
# Explicit finite-ring two-magnon Bethe eigenstates (CD-105)

The two nontrivial complex cube roots of unity are reciprocal and their
two-body scattering phases equal the respective roots. Hence they solve the
Bethe equations on periodic rings with length congruent to one modulo three.
The distinct-root nonvanishing result and the periodic sector eigen-equation
give a nonzero physical coefficient vector with shifted XXX energy `-3J`.
This family fixes the two roots explicitly and does not address completeness.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- The reciprocal primitive cubic roots, with the positive-imaginary root first. -/
noncomputable def betheTwoMagnonCubicRoots : Fin 2 → ℂ :=
  ![⟨-1 / 2, Real.sqrt 3 / 2⟩, ⟨-1 / 2, -(Real.sqrt 3 / 2)⟩]

/-- The periodic two-down-spin coefficient vector obtained from the cubic roots. -/
noncomputable def betheTwoMagnonCubicState (L : ℕ) : (Fin L → Bool) → ℂ :=
  xxxSectorState (betheBulkWave betheTwoMagnonCubicRoots
    (betheScatteringAmplitude betheTwoMagnonCubicRoots))

/-- The explicit reciprocal roots solve the regular periodic Bethe equations
when the ring length is one modulo three. -/
theorem bethe_two_magnon_cubic_roots_solve (L : ℕ) (hLength : L % 3 = 1) :
    (∀ j, betheTwoMagnonCubicRoots j ^ 3 = 1 ∧
      betheTwoMagnonCubicRoots j ≠ 0 ∧ betheTwoMagnonCubicRoots j ≠ 1) ∧
    betheTwoMagnonCubicRoots 0 ≠ betheTwoMagnonCubicRoots 1 ∧
    betheTwoMagnonCubicRoots 0 * betheTwoMagnonCubicRoots 1 = 1 ∧
    (∀ j k, j ≠ k → bethePairNumerator
      (betheTwoMagnonCubicRoots j) (betheTwoMagnonCubicRoots k) ≠ 0) ∧
    betheEquations L betheTwoMagnonCubicRoots := by
  sorry

/-- An actual nonzero two-magnon eigenvector at shifted energy `-3J` on
periodic rings of length at least three and congruent to one modulo three. -/
theorem bethe_two_magnon_cubic_ring_eigenvector (L : ℕ) (hL : 3 ≤ L)
    (hLength : L % 3 = 1) (J : ℝ) :
    betheTwoMagnonCubicState L ≠ 0 ∧ ∀ s : Fin L → Bool,
      xxxPeriodicExchange (finRotate L) J (betheTwoMagnonCubicState L) s =
        (-3 * (J : ℂ)) * betheTwoMagnonCubicState L s := by
  sorry

end Coelestis.CondensedMatter
