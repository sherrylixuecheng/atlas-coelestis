import CoelestisStatements.CondensedMatter.BetheSeparatedNonvanishing
import CoelestisStatements.CondensedMatter.BetheTwoMagnonNonvanishing
import Mathlib.Tactic

/-!
# Nonvanishing of coordinate Bethe states and coinciding quasi-momenta (CD-56)

Theory: the periodic coordinate Bethe wave of CD-56 satisfies the eigenvector equation whenever
the multiplied Bethe equations hold; it is an eigenvector only if it is nonzero.
Setting: the wave with the CD-56 amplitudes, any number of magnons.
Proved: relabelling the quasi-momenta multiplies the wave by the permutation sign; the wave
vanishes when two quasi-momenta coincide; an explicit solution of the Bethe equations on four
sites whose state is zero; for `m² ≤ L` and nonzero quasi-momenta the state is nonzero exactly
when they are distinct (the regularity condition of CD-89 is not needed).
Proof sketch: reindex the permutation sum; order the quasi-momenta by the real part of
`1 / (z - 1)`, which increases by one across a vanishing pair numerator.
Not covered: rings shorter than `m²`, existence of solutions, completeness.
Catalogue id: CD-56. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Equiv

/-- Relabelling the quasi-momenta by `τ` multiplies the Bethe wave by the sign of `τ`. -/
theorem betheBulkWave_relabel {m : ℕ} (z : Fin m → ℂ) (τ : Perm (Fin m)) (x : Fin m → ℤ) :
    betheBulkWave (z ∘ τ) (betheScatteringAmplitude (z ∘ τ)) x =
      ((↑(Perm.sign τ) : ℤ) : ℂ) * betheBulkWave z (betheScatteringAmplitude z) x := by
  sorry

/-- Two equal quasi-momenta make the Bethe wave vanish identically. -/
theorem betheBulkWave_eq_zero_of_equal {m : ℕ} (z : Fin m → ℂ) {a b : Fin m} (hab : a ≠ b)
    (hEqual : z a = z b) (x : Fin m → ℤ) :
    betheBulkWave z (betheScatteringAmplitude z) x = 0 := by
  sorry

/-- The multiplied Bethe equations do not imply a nonzero state: two equal quasi-momenta
`exp (iπ/4)` on four sites solve them, all pair numerators are nonzero, and the state is zero. -/
theorem bethe_equations_zero_state_counterexample :
    ∃ z : Fin 2 → ℂ, (∀ i, z i ≠ 0) ∧ betheEquationsMul 4 z ∧
      (∀ i j, bethePairNumerator (z i) (z j) ≠ 0) ∧
      xxxSectorState (L := 4) (betheBulkWave z (betheScatteringAmplitude z)) = 0 := by
  sorry

/-- On three or more sites a two-magnon state is nonzero exactly for distinct quasi-momenta. -/
theorem bethe_two_magnon_state_ne_zero_iff {L : ℕ} (hL : 3 ≤ L) (z : Fin 2 → ℂ) :
    xxxSectorState (L := L) (betheBulkWave z (betheScatteringAmplitude z)) ≠ 0 ↔
      z 0 ≠ z 1 := by
  sorry

/-- A vanishing pair numerator shifts `1 / (z - 1)` by one. -/
theorem bethePairNumerator_zero_shift {a b : ℂ} (hab : a ≠ b)
    (hZero : bethePairNumerator a b = 0) : (b - 1)⁻¹ = (a - 1)⁻¹ + 1 := by
  sorry

/-- With at least `m²` sites and nonzero quasi-momenta, the coordinate Bethe state is nonzero
exactly when the quasi-momenta are distinct. -/
theorem bethe_state_ne_zero_iff_injective {L m : ℕ} (hL : m * m ≤ L) (z : Fin m → ℂ)
    (hz : ∀ i, z i ≠ 0) :
    xxxSectorState (L := L) (betheBulkWave z (betheScatteringAmplitude z)) ≠ 0 ↔
      Function.Injective z := by
  sorry

end Coelestis.CondensedMatter
