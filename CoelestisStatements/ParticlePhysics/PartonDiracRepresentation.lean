import CoelestisStatements.ParticlePhysics.PartonCliffordTrace
import Physlib.Relativity.Fermions.Dirac.GammaMatrices

/-!
# PP-24 · Parton current trace in the chiral Dirac representation

Apply the Clifford trace identity to the actual Physlib slash matrices.
The Minkowski scalar product carries signature (+,−,−,−).
The result is the numerator before phase-space normalization.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics
open Fermion.Dirac
open scoped Lorentz.Vector

noncomputable def partonSlash (v : Lorentz.Vector) : Matrix (Fin 4) (Fin 4) ℂ :=
  LinearMap.toMatrix chiralBasis chiralBasis (gammaMatrix v)

theorem parton_slash_anticomm (v w : Lorentz.Vector) :
    partonSlash v * partonSlash w + partonSlash w * partonSlash v =
      (2 * (⟪v, w⟫ₘ : ℂ)) • 1 := by
  have h := congrArg (LinearMap.toMatrix chiralBasis chiralBasis) (gammaMatrix_anticomm v w)
  simpa only [map_add, LinearMap.toMatrix_mul, ← Complex.coe_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, map_smul, LinearMap.toMatrix_one, partonSlash] using h

theorem parton_dirac_current_trace (p p' j k : Lorentz.Vector) :
    Matrix.trace (partonSlash p' * partonSlash j * partonSlash p * partonSlash k) =
      4 * ((⟪p', j⟫ₘ : ℂ) * ⟪p, k⟫ₘ - (⟪p', p⟫ₘ : ℂ) * ⟪j, k⟫ₘ +
        (⟪p', k⟫ₘ : ℂ) * ⟪j, p⟫ₘ) := by
  apply parton_clifford_trace_four <;> apply parton_slash_anticomm

theorem parton_dirac_current_trace_zero (p p' j k : Lorentz.Vector)
    (hp : p = 0) :
    Matrix.trace (partonSlash p' * partonSlash j * partonSlash p * partonSlash k) = 0 := by
  subst hp
  simp [partonSlash]

end Coelestis.ParticlePhysics
