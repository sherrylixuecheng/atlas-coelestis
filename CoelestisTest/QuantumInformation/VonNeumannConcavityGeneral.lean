import Coelestis.QuantumInformation.VonNeumannConcavityGeneral

/-!
# Tests for QI-01 · concavity of the von Neumann entropy without a rank assumption

1. **The hypotheses hold for a rank-deficient mixture**: an equal mixture of two copies of the
   pure qubit state `|0⟩⟨0|`; the mixture is the same pure state, which has a zero eigenvalue,
   so the imported QI-01.5 (positive eigenvalues) does not apply but the new theorem does.
2. **Known answer**: a pure state has entropy `0`, so the inequality reads `0 ≤ 0`.
-/

set_option autoImplicit false

namespace Coelestis.QuantumInformation.VonNeumannConcavityGeneralTest

open ContinuousLinearMap Coelestis.QuantumInformation

/-- The qubit basis vector `|0⟩`. -/
noncomputable def ket0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1

theorem norm_ket0 : ‖ket0‖ = 1 := by simp [ket0]

/-- The pure state `|0⟩⟨0|`. -/
noncomputable def pure0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  InnerProductSpace.rankOne ℂ ket0 ket0

/-- Test 1: the theorem applies to the rank-deficient equal mixture of `|0⟩⟨0|` with itself. -/
example : ∑ i : Fin 2, (1 / 2 : ℝ) * ((fun _ : Fin 2 => pure0) i).vonNeumannEntropy ≤
    pure0.vonNeumannEntropy :=
  vonNeumannEntropy_concave_sum (fun _ => isDensityOp_rankOne_self norm_ket0)
    (fun _ => by norm_num) (by norm_num) (isDensityOp_rankOne_self norm_ket0)
    (by
      simp only [Fin.sum_univ_two]
      rw [← add_smul]
      norm_num
      rfl)

/-- Test 2: the pure state has zero entropy, so both sides vanish. -/
example : pure0.vonNeumannEntropy = 0 := vonNeumannEntropy_rankOne_self norm_ket0

end Coelestis.QuantumInformation.VonNeumannConcavityGeneralTest
