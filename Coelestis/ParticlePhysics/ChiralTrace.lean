import Physlib.Relativity.Fermions.Dirac.GammaMatrices
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring

/-!
# Four-dimensional chiral trace for an abelian field strength (PP-36, a supplement to PP-10)

Use Physlib's chiral basis, Lorentz signature (+,−,−,−), and
γ⁵ = i γ⁰γ¹γ²γ³. The six complex parameters are the lower-index
coefficients of a two-form. Its Clifford contraction is the sum over μ < ν,
equivalently half the ordered antisymmetric contraction. Direct evaluation of
the chiral-basis matrices leaves the three complementary index pairings, with
the signs of the Pfaffian. The spin trace is finite-dimensional. The
regularized operator trace, its continuum limit, and the axial Ward identity
are outside this scope.
-/

namespace Coelestis.ParticlePhysics

noncomputable section

open Fermion.Dirac

/-- Clifford contraction of a two-form with lower-index components in oriented order. -/
def fieldStrengthClifford (f01 f02 f03 f12 f13 f23 : ℂ) : Module.End ℂ Fermion.Dirac :=
  f01 • (gamma (Sum.inl 0) * gamma (Sum.inr 0)) +
  f02 • (gamma (Sum.inl 0) * gamma (Sum.inr 1)) +
  f03 • (gamma (Sum.inl 0) * gamma (Sum.inr 2)) +
  f12 • (gamma (Sum.inr 0) * gamma (Sum.inr 1)) +
  f13 • (gamma (Sum.inr 0) * gamma (Sum.inr 2)) +
  f23 • (gamma (Sum.inr 1) * gamma (Sum.inr 2))

/-- Trace with a chirality insertion, evaluated in the chiral basis. -/
def chiralSpinTrace (A : Module.End ℂ Fermion.Dirac) : ℂ :=
  Matrix.trace (LinearMap.toMatrix chiralBasis chiralBasis (gamma5 * A))

/-- One field-strength insertion has vanishing chiral spin trace. -/
theorem chiralSpinTrace_fieldStrength (f01 f02 f03 f12 f13 f23 : ℂ) :
    chiralSpinTrace (fieldStrengthClifford f01 f02 f03 f12 f13 f23) = 0 := by
  simp only [chiralSpinTrace, fieldStrengthClifford, LinearMap.toMatrix_mul, map_add,
    map_smul, gamma_toMatrix, gamma5_toMatrix]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

/-- Two field-strength insertions give the oriented Pfaffian times −8i. -/
theorem chiralSpinTrace_fieldStrength_sq (f01 f02 f03 f12 f13 f23 : ℂ) :
    chiralSpinTrace (fieldStrengthClifford f01 f02 f03 f12 f13 f23 ^ 2) =
      -8 * Complex.I * (f01 * f23 - f02 * f13 + f03 * f12) := by
  simp only [chiralSpinTrace, fieldStrengthClifford, pow_two, LinearMap.toMatrix_mul, map_add,
    map_smul, gamma_toMatrix, gamma5_toMatrix]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_four, Matrix.cons_val_two, Matrix.cons_val_three]
  ring

end

end Coelestis.ParticlePhysics
