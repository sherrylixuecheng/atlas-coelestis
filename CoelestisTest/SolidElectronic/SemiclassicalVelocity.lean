import Coelestis.SolidElectronic.SemiclassicalVelocity

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Filter
open scoped Topology Matrix

/-- The hypotheses of BS-30.2 hold together: a flat one-orbital band `H = 1`, `ψ = 1`, `E = 1`
in one dimension, with zero derivatives. -/
example (i : Fin 1) :
    HasDerivAt (fun t : ℝ => (fun _ : Fin 1 → ℝ => (1 : ℝ)) (0 + t • Pi.single i (1 : ℝ)))
      (star (fun _ : Fin 1 => (1 : ℂ)) ⬝ᵥ ((0 : Matrix (Fin 1) (Fin 1) ℂ) *ᵥ
        fun _ : Fin 1 => (1 : ℂ))).re 0 :=
  hasDerivAt_band_partial (H := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ))
    (dH := fun _ => 0) (ψ := fun _ _ => (1 : ℂ)) (dψ := fun _ _ => 0)
    (E := fun _ => (1 : ℝ)) (k := 0)
    (fun _ a b => hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 1) (Fin 1) ℂ) a b))
    (fun _ _ => hasDerivAt_const (0 : ℝ) (1 : ℂ))
    Matrix.isHermitian_one (by simp [dotProduct])
    (Eventually.of_forall fun _ => by simp) i

/-- Known answer: with `ħ = 1` the velocity operator is the derivative of the Hamiltonian. -/
example (M : Matrix (Fin 2) (Fin 2) ℂ) : velocityOperator 1 M = M := by
  simp [velocityOperator]

/-- Known answer: at `ka = π/2` the chain velocity is maximal, `ħ⁻¹ 2ta`. -/
example (hbar t a : ℝ) (ha : a ≠ 0) :
    HasDerivAt (fun q : ℝ => hbar⁻¹ * (-2 * t * Real.cos (q * a)))
      (hbar⁻¹ * (2 * t * a)) (Real.pi / 2 / a) := by
  have hv := hasDerivAt_chainBandVelocity hbar t a (Real.pi / 2 / a)
  rwa [div_mul_cancel₀ _ ha, Real.sin_pi_div_two, mul_one] at hv

end Coelestis.SolidElectronic
