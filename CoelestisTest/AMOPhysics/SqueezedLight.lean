import Coelestis.AMOPhysics.SqueezedLight
import Coelestis.AMOPhysics.CoherentStates

namespace Coelestis.AMOPhysics

open MeasureTheory Real BosonicLean.Fock BosonicLean.Fock.FormalFock

-- The unsqueezed vacuum is normalized and has equal principal variances.
example : (∫ x : ℝ, squeezeGaussian 2 x ^ 2) = 1 :=
  squeezeGaussian_normalized 2 (by norm_num)

example :
    squeezeXSecond (squeezeGaussian 2) = 1 / 4 ∧
      squeezePSecond (squeezeGaussian 2) = 1 / 4 := by
  simpa using squeezedVacuum_variances 0

-- At r = log 2 the position noise is quartered and the conjugate noise quadrupled.
example :
    squeezeXSecond (squeezeGaussian (2 * exp (2 * log 2))) = 1 / 16 ∧
      squeezePSecond (squeezeGaussian (2 * exp (2 * log 2))) = 1 := by
  have h : exp (2 * log 2) = 4 := by
    rw [two_mul, exp_add, exp_log (by norm_num)]
    norm_num
  have hv := squeezedVacuum_variances (log 2)
  rw [exp_neg, h] at hv
  rw [h]
  norm_num at hv ⊢
  exact hv

-- The Fock equation has a nonzero witness when the squeeze parameter vanishes.
example :
    ∃ ψ : FormalFock Unit ℂ, ψ.coeff (Finsupp.single () 0) = 1 ∧
      annihilate () ψ + (0 : ℂ) • create () ψ = 0 := by
  refine ⟨coherentState 0, ?_, ?_⟩
  · simp [coherentState]
  · simp [annihilate_coherentState]

end Coelestis.AMOPhysics
