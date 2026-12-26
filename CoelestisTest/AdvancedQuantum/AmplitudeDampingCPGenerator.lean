import Coelestis.AdvancedQuantum.AmplitudeDampingCPGenerator

/-!
# Tests for complete positivity and the GKSL generator of amplitude damping

Non-vacuity: the (unnormalized) maximally entangled projector `|Ω⟩⟨Ω|`, `Ω = |0,0⟩ + |1,1⟩`, on
`ℂ² ⊗ ℂ²` is positive semidefinite, so complete positivity applies to it (its image is the Choi
matrix of `Φ_t`). Known answers: the generator sends the excited state `|1⟩⟨1|` to
`γ (|0⟩⟨0| − |1⟩⟨1|)`, and the coherence `|0⟩⟨1|` to `−(γ/2) |0⟩⟨1|`.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace Coelestis.AdvancedQuantum.AmplitudeDampingCPGeneratorTest

open Coelestis.AdvancedQuantum

/-- `Ω = |0,0⟩ + |1,1⟩` as a vector on `Fin 2 × Fin 2`. -/
private def omegaVec : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = p.2 then 1 else 0

/-- Non-vacuity: complete positivity applies to the maximally entangled projector. -/
example (γ t : ℝ) (hRateTime : 0 ≤ γ * t) :
    (qubitMapExtend (CSD.LF6.dampingChannel γ t)
      (vecMulVec omegaVec (star omegaVec))).PosSemidef :=
  amplitude_damping_completely_positive γ t hRateTime _ (posSemidef_vecMulVec_self_star omegaVec)

/-- Non-vacuity with a one-dimensional ancilla and the identity matrix. -/
example : (qubitMapExtend (n := Fin 1) (CSD.LF6.dampingChannel 1 1) 1).PosSemidef :=
  amplitude_damping_completely_positive 1 1 (by norm_num) 1 PosSemidef.one

/-- Known answer: `L(|1⟩⟨1|) = γ (|0⟩⟨0| − |1⟩⟨1|)` at `γ = 2`. -/
example : amplitudeDampingGenerator 2 !![0, 0; 0, 1] = !![2, 0; 0, -2] := by
  rw [amplitudeDampingGenerator_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- Known answer: `L(|0⟩⟨1|) = −(γ/2) |0⟩⟨1|` at `γ = 2`. -/
example : amplitudeDampingGenerator 2 !![0, 1; 0, 0] = !![0, -1; 0, 0] := by
  rw [amplitudeDampingGenerator_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The master equation at `t = 0` for the excited state: the ground population grows at rate
`γ`. -/
example (γ : ℝ) :
    HasDerivAt (fun s => CSD.LF6.dampingChannel γ s !![0, 0; 0, 1] 0 0) (γ : ℂ) 0 := by
  refine (amplitude_damping_master_equation γ 0 !![0, 0; 0, 1]).1.congr_deriv ?_
  rw [amplitudeDampingGenerator_eq]
  simp

end Coelestis.AdvancedQuantum.AmplitudeDampingCPGeneratorTest
