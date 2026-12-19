import CoelestisStatements.QuantumInformation.StabilizerSampling

/-!
# Preparing computational-basis stabilizer inputs (QI-25)

Generate any computational basis state from the zero state by one X gate for
each occupied coordinate. Implement X by HSSH using the simulator's supported
Clifford gates. The preparation takes at most four gates per qubit and can be
fed directly into the sequential Pauli simulation. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.QuantumInformation

variable {n : ℕ}

def gkBitFlipCircuit (j : Fin n) : List (GkGate n) :=
  [.h j, .s j, .s j, .h j]

def gkBasisPrep (a : Fin n → Fin 2) : List (GkGate n) :=
  ((List.finRange n).filter (fun j => a j = 1)).flatMap gkBitFlipCircuit



/-- A computational basis stabilizer state has a preparation of length at most
four times the qubit count in the supported Clifford gates. -/
theorem gk_basis_preparation (a : Fin n → Fin 2) :
    gkCircuitMat (gkBasisPrep a) * gkZeroCol n = Matrix.single a 0 1 ∧
      (gkBasisPrep a).length ≤ 4 * n := by
  sorry

/-- A computational basis input followed by a Clifford circuit has a sampler
with the preparation cost charged to its Pauli propagation bound. -/
theorem gk_basis_input_sampling (a : Fin n → Fin 2) (P : List (GkGate n))
    (xs : List (GkObs n × Bool)) :
    let C := gkDecoder (gkBasisPrep a ++ P)
    let r := gkRun C [] xs
    r.1.length = xs.length ∧
    r.2.2 ≤ xs.length * (9 * (4 * n + P.length) + 2 * xs.length * (n + 1)) ∧
    ∃ V : GkOp n, gkProjected xs r.1 (gkCircuitMat P * Matrix.single a 0 1) = V * gkZeroCol n ∧
      (∑ i, star (V i 0) * V i 0) = (gkPathWeight C [] xs 1 : ℂ) := by
  sorry

end Coelestis.QuantumInformation
