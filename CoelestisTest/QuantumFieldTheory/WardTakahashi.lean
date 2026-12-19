import Coelestis.QuantumFieldTheory.WardTakahashi

/-! Timelike massless example for QF-138. The sampled momenta are opposite and
the free inverse and propagator agree at both points. -/

namespace CoelestisTest.QuantumFieldTheory

open Coelestis.QuantumFieldTheory Fermion.Dirac
open scoped Lorentz.Vector

noncomputable section

private def timeDirection : Lorentz.Vector :=
  Lorentz.Vector.basis (Sum.inl 0)

private lemma timeSlash_sq :
    gammaMatrix timeDirection * gammaMatrix timeDirection = 1 := by
  rw [gammaMatrix_mul_self]
  simp [timeDirection, Lorentz.Vector.basis_apply, minkowskiMatrix,
    LieAlgebra.Orthogonal.indefiniteDiagonal]

private lemma shiftedTime :
    -timeDirection + (timeDirection + timeDirection) = timeDirection := by abel

/-- Both sampled kernels admit the one-sided inverses needed in the finite sum.
For unit weight and outer factors the contracted summand is minus twice the time slash. -/
example :
    gammaMatrix timeDirection * gammaMatrix (timeDirection + timeDirection) *
      gammaMatrix (-timeDirection) =
      -(gammaMatrix timeDirection + gammaMatrix timeDirection) := by
  have h := wardTakahashi_finite_loop ({()} : Finset Unit) 0
    (timeDirection + timeDirection) (fun _ => -timeDirection) gammaMatrix
    (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (by simp [freeDiracInverse, timeSlash_sq])
    (by simp [freeDiracInverse, timeSlash_sq])
  simpa only [Finset.sum_singleton, one_smul, one_mul, mul_one, shiftedTime, map_neg,
    neg_add_rev, sub_eq_add_neg] using h

end

end CoelestisTest.QuantumFieldTheory
