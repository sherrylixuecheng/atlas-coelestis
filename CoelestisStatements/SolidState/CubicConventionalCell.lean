import CoelestisStatements.SolidState.SymmetricCentering

/-!
# Conventional-cell exhaustion in a cubic frame (SS-11)

In orthonormal cubic coordinates, let a nontrivial discrete lattice subgroup be
invariant under the three axis reflections and cyclic permutation of the axes.
The first axial subgroup is nontrivial, since subtracting a reflected vector
doubles its first component. This subgroup of the real line is cyclic.
Cycling identifies the periods of the three axes. Subtracting the reflections
then places the lattice on the half-grid of the resulting conventional cube.
On this grid the centring sets are the primitive, body-centred and face-centred
sets of International Tables for Crystallography, Vol. A, §1.3.2.4.

The cubic coordinate frame is supplied. This result identifies every lattice
point in that frame by its conventional translation and centring coset.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- A nontrivial discrete subgroup in a cubic frame has a positive common
conventional period and exactly the points of a primitive, body-centred or
face-centred cubic cell repeated by conventional translations. -/
theorem cubic_conventional_cell (L : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology L]
    (hNontrivial : ∃ x y z : ℝ, (x, y, z) ∈ L ∧ x ≠ 0)
    (hReflectX : ∀ x y z : ℝ, (x, y, z) ∈ L → (-x, y, z) ∈ L)
    (hReflectY : ∀ x y z : ℝ, (x, y, z) ∈ L → (x, -y, z) ∈ L)
    (hReflectZ : ∀ x y z : ℝ, (x, y, z) ∈ L → (x, y, -z) ∈ L)
    (hCycle : ∀ x y z : ℝ, (x, y, z) ∈ L → (y, z, x) ∈ L) :
    ∃ (a : ℝ) (S : Set OrthoParity), 0 < a ∧
      (∀ t : ℝ, (t, 0, 0) ∈ L ↔ ∃ n : ℤ, t = a * n) ∧
      (S = orthoP ∨ S = orthoI ∨ S = orthoF) ∧
      (∀ x y z : ℝ, (x, y, z) ∈ L ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = a * (i + orthoHalf u.1) ∧
          y = a * (j + orthoHalf u.2.1) ∧
          z = a * (k + orthoHalf u.2.2)) := by
  sorry

end Coelestis.SolidState
