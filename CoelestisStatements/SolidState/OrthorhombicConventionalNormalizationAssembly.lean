import CoelestisStatements.SolidState.OrthorhombicCentering

/-!
# Three reflected axes normalize a discrete orthorhombic lattice (SS-11)

The pure axial subgroups have primitive positive periods because each is a
nonzero discrete subgroup of the real line. In the coordinates divided by
these periods the three coordinate reflections force a half-grid. The
orthorhombic centring theorem gives P, I, F and the three axis presentations
of C. Both the periods and the half-grid are derived here.

Catalogue bibliography: `bravais1850systemes` and Hahn,
*International Tables for Crystallography*, Vol. A (`hahn2006international`).
-/

set_option autoImplicit false

namespace Coelestis.SolidState

/-- Three independent axial reflections and nontrivial pure axial translations give an
axis-primitive conventional cell and the exact orthorhombic centring quotient. -/
theorem orthorhombic_reflection_conventional_cell (N : AddSubgroup (ℝ × ℝ × ℝ)) [DiscreteTopology N]
    (hAxX : ∃ x : ℝ, (x, 0, 0) ∈ N ∧ x ≠ 0)
    (hAxY : ∃ y : ℝ, (0, y, 0) ∈ N ∧ y ≠ 0)
    (hAxZ : ∃ z : ℝ, (0, 0, z) ∈ N ∧ z ≠ 0)
    (hReflectX : ∀ x y z : ℝ, (x, y, z) ∈ N → (-x, y, z) ∈ N)
    (hReflectY : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, -y, z) ∈ N)
    (hReflectZ : ∀ x y z : ℝ, (x, y, z) ∈ N → (x, y, -z) ∈ N) :
    ∃ (a b c : ℝ) (S : Set OrthoParity), 0 < a ∧ 0 < b ∧ 0 < c ∧
      (S = orthoP ∨ S = orthoI ∨ S = orthoF ∨ S = orthoC ∨
        orthoCycle '' S = orthoC ∨ orthoCycle '' (orthoCycle '' S) = orthoC) ∧
      ∀ x y z : ℝ, (a * x, b * y, c * z) ∈ N ↔
        ∃ (i j k : ℤ) (u : OrthoParity), u ∈ S ∧
          x = i + orthoHalf u.1 ∧ y = j + orthoHalf u.2.1 ∧ z = k + orthoHalf u.2.2 := by
  sorry

end Coelestis.SolidState
