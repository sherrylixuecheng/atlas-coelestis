import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Additive quadratic charges in elastic scattering (QF-129)

For an equal-mass pair in its center-of-momentum frame, the two spatial momenta
are opposite. Normalize their nonzero magnitude to one using homogeneity of
the spatial quadratic charge. Assume conservation from a reference axis to
each coordinate axis and to the directions with components 3/5 and 4/5 in
each coordinate plane. The axis tests equate the diagonal entries of the
symmetric charge form and the mixed directions eliminate the off-diagonal
entries. This is the finite kinematic constraint for a spatial quadratic
charge. The classification of symmetry generators of an analytic scattering
operator is the open QF-21.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

namespace QuadraticScatteringCharge

/-- The coordinate axes for unit spatial momenta in the center-of-momentum frame. -/
def axis (i : Fin 3) : Fin 3 → ℝ := Pi.single i 1

/-- For distinct axes, this is a unit spatial direction in their coordinate plane. -/
noncomputable def mixed (i j : Fin 3) : Fin 3 → ℝ :=
  (3 / 5 : ℝ) • axis i + (4 / 5 : ℝ) • axis j

/-- The sum of the single-particle quadratic charges for a back-to-back pair. -/
noncomputable def pairCharge (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (p : Fin 3 → ℝ) : ℝ :=
  B p p + B (-p) (-p)

end QuadraticScatteringCharge

open QuadraticScatteringCharge

/-- Conservation of a symmetric additive quadratic charge at the specified elastic
transitions forces its spatial coefficient matrix to be a scalar matrix. -/
theorem quadratic_scattering_charge_isotropic
    (B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ)
    (hSymm : ∀ x y, B x y = B y x)
    (hAxis : ∀ i, pairCharge B (axis i) = pairCharge B (axis 0))
    (hMixed : ∀ i j, i ≠ j → pairCharge B (mixed i j) = pairCharge B (axis 0)) :
    ∀ i j : Fin 3, B (axis i) (axis j) =
      if i = j then B (axis 0) (axis 0) else 0 := by
  have pair_eq (p : Fin 3 → ℝ) : pairCharge B p = 2 * B p p := by
    simp [pairCharge, two_mul]
  have diagonal (i : Fin 3) : B (axis i) (axis i) = B (axis 0) (axis 0) := by
    have h := hAxis i
    rw [pair_eq, pair_eq] at h
    linarith
  intro i j
  by_cases hij : i = j
  · subst j
    simpa using diagonal i
  · rw [ite_eq_right hij]
    have h := hMixed i j hij
    rw [pair_eq, pair_eq] at h
    simp only [mixed, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul] at h
    rw [diagonal i, diagonal j, hSymm (axis j) (axis i)] at h
    nlinarith

end Coelestis.QuantumFieldTheory
