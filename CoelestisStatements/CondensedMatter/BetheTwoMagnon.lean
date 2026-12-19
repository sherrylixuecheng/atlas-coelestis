import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Two-magnon coordinate scattering (toward CD-04)

For the shifted periodic spin-1/2 XXX coordinate operator, the two adjacent
particles lose two hopping terms. A two-plane-wave superposition solves the
bulk and adjacent coordinate equations when its amplitudes obey the contact
condition. The Bethe amplitude conditions make the wave consistent under
winding one coordinate through the ring. The Hamiltonian is given in the
two-magnon coordinates. No spin-basis reduction or completeness is asserted.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

/-- Superposition of the two assignments of momenta to ordered coordinates. -/
noncomputable def xxxTwoMagnonWave (z w A B : ℂ) (x y : ℤ) : ℂ :=
  A * z^x * w^y + B * w^x * z^y

/-- Bulk and contact equations for the shifted two-magnon XXX coordinate operator
in units of J/2. The bulk formula applies to nonadjacent ordered coordinates. -/
theorem xxxTwoMagnon_bulk_contact (z w A B : ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hscatter : A * (1 + z * w - 2 * w) + B * (1 + z * w - 2 * z) = 0) :
    let ψ := xxxTwoMagnonWave z w A B
    let E := z⁻¹ + z + w⁻¹ + w - 4
    (∀ x y : ℤ, ψ (x - 1) y + ψ (x + 1) y + ψ x (y - 1) + ψ x (y + 1) -
      4 * ψ x y = E * ψ x y) ∧
    ∀ x : ℤ, ψ (x - 1) (x + 1) + ψ x (x + 2) - 2 * ψ x (x + 1) =
      E * ψ x (x + 1) := by
  sorry

/-- The coordinate-plane-wave ansatz obeys the periodic winding relation when its
amplitudes solve the two finite-chain Bethe equations in multiplicative form. -/
theorem xxxTwoMagnon_periodic_winding (L : ℕ) (z w A B : ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A = B * z^L) (hB : B = A * w^L) (x y : ℤ) :
    xxxTwoMagnonWave z w A B x y = xxxTwoMagnonWave z w A B y (x + L) := by
  sorry

end Coelestis.CondensedMatter
