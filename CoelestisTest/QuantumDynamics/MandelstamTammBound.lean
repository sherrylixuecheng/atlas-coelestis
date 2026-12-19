import Coelestis.QuantumDynamics.MandelstamTammBound

open Coelestis.QuantumDynamics

open scoped InnerProductSpace

/-- Non-vacuity: the stationary state `ψ ≡ 1` of the zero Hamiltonian on `ℂ`, with `ℏ = 1`
and the identity observable, satisfies every hypothesis of the speed bound. -/
example : True := by
  have h := mandelstam_tamm_speed_bound (V := ℂ) 0 (ContinuousLinearMap.id ℂ ℂ)
    (by intro x y; simp) (by intro x y; simp) (ℏ := 1) one_pos
    (ψ := fun _ => (1 : ℂ)) (t := 0) (by simpa using hasDerivAt_const (0 : ℝ) (1 : ℂ))
  trivial

/-- Known answer: an eigenvector has zero spread; for the identity on `ℂ` and `ψ = 1`,
`ΔA = 0`. -/
example : quantumStdDev (ContinuousLinearMap.id ℂ ℂ) (1 : ℂ) = 0 := by
  simp [quantumStdDev, RCLike.inner_apply]
