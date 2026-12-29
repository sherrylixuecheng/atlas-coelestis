import Coelestis.QuantumFieldTheory.SmoothQEDGaugeCovariance

open Coelestis.QuantumFieldTheory

example : deriv (fun x : ℝ => Complex.exp (-(Complex.I * (x : ℂ)))) 0 + Complex.I = 0 := by
  have h := qed_smooth_matter_covariance 1 0 id (fun _ => 1) (t := 0)
    (hasDerivAt_id 0) (hasDerivAt_const 0 (1 : ℂ))
  simpa using h

/-! ## QF-60.2–QF-60.4 (QF-18 restore) -/

section QEDDensityTest

open Electromagnetism ElectromagneticPotential SpaceTime

/-- Known answer: for `A = 0` and a constant spinor, the covariant derivative vanishes. -/
example (e : ℝ) (v : Fin 2 ⊕ Fin 2 → ℂ) (μ : Fin 1 ⊕ Fin 3) (x : SpaceTime 3) :
    qedCovDeriv e 0 (fun _ => v) μ x = 0 := by
  funext β
  simp [qedCovDeriv, SpaceTime.deriv_eq]

/-- Non-vacuity: the hypotheses hold together for a nonconstant gauge function
`χ(x) = x⁰`, a constant potential and a constant spinor. -/
example (𝓕 : FreeSpace) (e m : ℝ) (v : Fin 2 ⊕ Fin 2 → ℂ) (x : SpaceTime 3) :
    qedLagrangianDensity 𝓕 e m (gaugeTransform (fun y => y (Sum.inl 0)) 0)
        (qedGaugePhase e (fun y => y (Sum.inl 0)) (fun _ => v)) x =
      qedLagrangianDensity 𝓕 e m 0 (fun _ => v) x :=
  qed_smooth_lagrangian_gauge_invariant 𝓕 e m 0 (by
      show Differentiable ℝ (fun _ : SpaceTime 3 => (0 : Lorentz.Vector 3))
      exact differentiable_const _) _
    (by
      show ContDiff ℝ 2 (fun y : SpaceTime 3 => y (Sum.inl 0))
      fun_prop)
    _ (differentiable_const _) x

end QEDDensityTest
