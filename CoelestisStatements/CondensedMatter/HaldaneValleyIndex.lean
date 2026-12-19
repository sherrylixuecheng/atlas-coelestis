import CoelestisStatements.CondensedMatter.HaldaneGapClosing

/-!
# CD-14 · Valley index of the Haldane Bloch Hamiltonian

The two zeros of the planar Bloch coefficients have opposite orientation.
At a gapped parameter point their masses give a north-pole preimage count,
equal to the sign of the oriented hopping when the masses have opposite
sign and zero when they have equal sign. The identification of this count
with the occupied-band Berry-curvature integral requires a separate degree
theorem and a choice of band and orientation conventions.
-/

namespace Coelestis.CondensedMatter
set_option autoImplicit false

/-- Determinant of the derivative of `(1 + Re u + Re v, Im u + Im v)`
with respect to the positively oriented phase angles of `u, v`. -/
def haldanePlanarJacobian (x₁ y₁ x₂ y₂ : ℝ) : ℝ :=
  (-y₁) * x₂ - (-y₂) * x₁

/-- Evaluate the orientation and mass at every zero of the planar coefficients. -/
theorem haldane_valley_mass_orientation (m c x₁ y₁ x₂ y₂ : ℝ)
    (hu : x₁ ^ 2 + y₁ ^ 2 = 1) (hv : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hre : 1 + x₁ + x₂ = 0) (him : y₁ + y₂ = 0) :
    x₁ = -(1 / 2 : ℝ) ∧ x₂ = -(1 / 2 : ℝ) ∧
      y₂ = -y₁ ∧ y₁ ^ 2 = 3 / 4 ∧
      haldanePlanarJacobian x₁ y₁ x₂ y₂ = y₁ ∧
      haldaneMass m c x₁ y₁ x₂ y₂ = m + 6 * c * y₁ := by
  sorry

/-- Signed count of positive-mass valleys, using the phase-angle orientation. -/
noncomputable def haldaneNorthValleyIndex (m c : ℝ) : ℤ :=
  (if 0 < m + 3 * Real.sqrt 3 * c then 1 else 0) -
    (if 0 < m - 3 * Real.sqrt 3 * c then 1 else 0)

/-- In the gapped regime the count is nonzero exactly inside the
opposite-mass region, where its sign is the sign of `c`. -/
theorem haldane_north_valley_index (m c : ℝ) (hgap : m ^ 2 ≠ 27 * c ^ 2) :
    haldaneNorthValleyIndex m c =
      if m ^ 2 < 27 * c ^ 2 then (if 0 < c then 1 else -1) else 0 := by
  sorry

end Coelestis.CondensedMatter
