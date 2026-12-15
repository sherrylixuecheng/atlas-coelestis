import Coelestis.QuantumDynamics.QubitWigner

/-! Regression tests for QD-13.1 on the four-point qubit phase space. -/

namespace CoelestisTest.QuantumDynamics

open Coelestis.QuantumDynamics

private noncomputable def zeroState : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]

private noncomputable def flip : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

-- |0⟩⟨0| has position zero and uniform momentum.
example : qubitWigner zeroState (0, 0) = 1 / 2 ∧
    qubitWigner zeroState (0, 1) = 1 / 2 ∧
    qubitWigner zeroState (1, 0) = 0 ∧ qubitWigner zeroState (1, 1) = 0 := by
  norm_num [qubitWigner, qubitWeylSymbol, qubitPhaseKernel, zeroState,
    Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

-- A constant density curve satisfies the differential hypothesis with H = ρ and ℏ = 1.
example (t : ℝ) : HasDerivAt (fun _ : ℝ => qubitWigner zeroState)
    (qubitMoyalBracket 1 (qubitWeylSymbol zeroState) (qubitWigner zeroState)) t := by
  apply qubit_weyl_moyal.2.2
  · norm_num
  · intro i j
    simpa using (hasDerivAt_const t (zeroState i j))

-- With H = X instead, the initial von Neumann velocity is -Y. The weight at (0,0) falls.
example : qubitMoyalBracket 1 (qubitWeylSymbol flip) (qubitWigner zeroState) (0, 0) =
    -1 / 2 := by
  have hflip : qubitWeylQuantize (qubitWeylSymbol flip) = flip := qubit_weyl_moyal.1 flip
  simp only [qubitMoyalBracket, qubitStarProduct, hflip, qubitWeylQuantize_wigner,
    qubitWeylSymbol, Matrix.trace, Fin.sum_univ_two]
  norm_num [qubitPhaseKernel, zeroState, flip, Complex.inv_I,
    mul_add, add_mul, sub_mul, mul_sub, Complex.I_mul_I]
  ring_nf
  norm_num [pow_two, Complex.I_mul_I]

end CoelestisTest.QuantumDynamics
