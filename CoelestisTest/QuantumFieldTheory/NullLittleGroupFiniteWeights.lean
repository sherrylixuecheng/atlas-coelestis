import Coelestis.QuantumFieldTheory.NullLittleGroupFiniteWeights

/-! QF-02 · The half-turn and a realized finite-weight representation. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

example : nullLittleTranslationRotate Real.pi (2 + Complex.I) = -(2 + Complex.I) := by
  simp [nullLittleTranslationRotate, Complex.exp_pi_mul_I]

example : ∀ (i : Fin 2) (z : ℂ), (fun _ : Fin 2 => (1 : AddChar ℂ ℂ)) i z = 1 := by
  refine nullLittleGroup_finiteWeights_trivial (fun _ => 1) (fun _ => ?_)
    (fun _ => LinearEquiv.refl ℂ _) ?_
  · change Continuous (fun _ : ℂ => (1 : ℂ))
    exact continuous_const
  · intro θ z v j
    simp

end Coelestis.QuantumFieldTheory
