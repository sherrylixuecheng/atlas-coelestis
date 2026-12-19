import QM.ManyBody.HartreeFockAufbau
import Mathlib.Tactic.NoncommRing

/-!
# MF-17 · Rotational first variations and the Fock commutator

The trace of Fᵀ against the infinitesimal unitary variation [K,P] is
the linear Hartree–Fock variation at the density projection P. All
real trace variations vanish iff the Fock matrix commutes with Pᵀ.
The reverse argument tests a skew-adjoint generator proportional to
the commutator itself, reducing stationarity to its squared trace norm.
-/
namespace Coelestis.MeanField

open Matrix QM.ManyBody
open scoped ComplexOrder

/-- For Hermitian density and Fock operators, infinitesimal orbital stationarity
is equivalent to the projector commutator equation. -/
theorem hf_rotational_stationarity_iff {M : ℕ} {P : Matrix (Fin M) (Fin M) ℂ}
    (hP : P.IsHermitian) (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) :
    let F := fockMat h V P
    (∀ K : Matrix (Fin M) (Fin M) ℂ, Kᴴ = -K →
      (trace (Fᵀ * (K * P - P * K))).re = 0) ↔ F * Pᵀ = Pᵀ * F := by
  dsimp only
  let F := fockMat h V P
  let A := Fᵀ
  let C := P * A - A * P
  have hA : A.IsHermitian := (fockMat_isHermitian h V hh hV hP).transpose
  have hK : Cᴴ = -C := by
    dsimp [C]
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.eq, hP.eq]
    abel
  have hTrace (K : Matrix (Fin M) (Fin M) ℂ) :
      trace (A * (K * P - P * K)) = trace (C * K) := by
    dsimp [C]
    rw [mul_sub, sub_mul, trace_sub, trace_sub, ← Matrix.mul_assoc A K P, trace_mul_cycle]
    congr 2 <;> simp [Matrix.mul_assoc]
  change (∀ K : Matrix (Fin M) (Fin M) ℂ, Kᴴ = -K →
    (trace (A * (K * P - P * K))).re = 0) ↔ F * Pᵀ = Pᵀ * F
  constructor
  · intro hStat
    have hc : (C * Cᴴ).trace.re = 0 := by
      rw [← hTrace]
      apply hStat
      rw [conjTranspose_conjTranspose, hK, neg_neg]
    have hHerm : (C * Cᴴ).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]
    have hReal : star (C * Cᴴ).trace = (C * Cᴴ).trace := by
      rw [← trace_conjTranspose, hHerm.eq]
    have hz : C = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by
      rw [← Complex.conj_eq_iff_re.mp hReal, hc, Complex.ofReal_zero])
    have hp : P * A = A * P := sub_eq_zero.mp hz
    simpa [A, transpose_mul] using congrArg Matrix.transpose hp
  · intro hEq K _
    have hp : P * A = A * P := by
      simpa [A, transpose_mul] using congrArg Matrix.transpose hEq
    have hc : C = 0 := sub_eq_zero.mpr hp
    rw [hTrace, hc, zero_mul, trace_zero, Complex.zero_re]

end Coelestis.MeanField
