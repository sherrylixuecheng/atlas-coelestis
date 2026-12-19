import QM.ManyBody.HartreeFock
import Mathlib.Analysis.Matrix.Order

/-!
# DF-100 · Finite Müller functional on a one-body density projection

Using the same one- and two-body integrals and index convention as the finite Hartree–Fock
functional, the Müller functional leaves the direct term unchanged and uses the positive
operator square root of the one-body density matrix in both factors of the exchange term.
For any finite positive semidefinite idempotent density matrix, the positive square root
is the matrix itself by uniqueness. Substitution in the exchange term gives the
Hartree–Fock energy exactly. This is the projection case of the functional described in DF-13.
The continuum Coulomb operator and the exact atomic ground-state energy are outside this setting.
-/

namespace Coelestis.DFT

open Matrix
open scoped ComplexOrder MatrixOrder

variable {M : ℕ}

/-- Finite Müller energy with one-body integrals `h` and two-body integrals `V`. -/
noncomputable def mullerEnergy (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (γ : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  let s := CFC.sqrt γ
  (∑ i, ∑ j, h i j * γ i j +
    2⁻¹ * ∑ i, ∑ j, ∑ k, ∑ l, V (i, j) (k, l) * (γ i k * γ j l - s i l * s j k)).re

/-- On a positive semidefinite idempotent density matrix the Müller and Hartree–Fock
functionals coincide. The identity applies to projections of any rank. -/
theorem mullerEnergy_eq_hfEnergy_of_projection
    (h : Matrix (Fin M) (Fin M) ℂ) (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    {γ : Matrix (Fin M) (Fin M) ℂ} (hγ : γ.PosSemidef) (hIdem : γ * γ = γ) :
    mullerEnergy h V γ = QM.ManyBody.hfEnergy h V γ := by
  have hSqrt : CFC.sqrt γ = γ := CFC.sqrt_unique hIdem (Matrix.nonneg_iff_posSemidef.mpr hγ)
  simp only [mullerEnergy, QM.ManyBody.hfEnergy, QM.ManyBody.pairForm, hSqrt]

end Coelestis.DFT
