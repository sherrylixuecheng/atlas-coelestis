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
  dsimp only
  have hbulk (x y : ℤ) :
      xxxTwoMagnonWave z w A B (x - 1) y + xxxTwoMagnonWave z w A B (x + 1) y +
      xxxTwoMagnonWave z w A B x (y - 1) + xxxTwoMagnonWave z w A B x (y + 1) -
      4 * xxxTwoMagnonWave z w A B x y =
      (z⁻¹ + z + w⁻¹ + w - 4) * xxxTwoMagnonWave z w A B x y := by
    rw [sub_eq_add_neg x, sub_eq_add_neg y]
    simp only [xxxTwoMagnonWave, zpow_add₀ hz, zpow_add₀ hw, zpow_neg, zpow_one]
    ring
  refine ⟨hbulk, fun x => ?_⟩
  have hc : xxxTwoMagnonWave z w A B x x +
      xxxTwoMagnonWave z w A B (x + 1) (x + 1) =
        2 * xxxTwoMagnonWave z w A B x (x + 1) := by
    simp only [xxxTwoMagnonWave, zpow_add₀ hz, zpow_add₀ hw, zpow_one]
    linear_combination z^x * w^x * hscatter
  have he := hbulk x (x + 1)
  rw [show x + 1 - 1 = x by omega, show x + 1 + 1 = x + 2 by omega] at he
  linear_combination he - hc

/-- The coordinate-plane-wave ansatz obeys the periodic winding relation when its
amplitudes solve the two finite-chain Bethe equations in multiplicative form. -/
theorem xxxTwoMagnon_periodic_winding (L : ℕ) (z w A B : ℂ) (hz : z ≠ 0) (hw : w ≠ 0)
    (hA : A = B * z^L) (hB : B = A * w^L) (x y : ℤ) :
    xxxTwoMagnonWave z w A B x y = xxxTwoMagnonWave z w A B y (x + L) := by
  simp only [xxxTwoMagnonWave, zpow_add₀ hz, zpow_add₀ hw, zpow_natCast]
  linear_combination z^x * w^y * hA + w^x * z^y * hB

end Coelestis.CondensedMatter
