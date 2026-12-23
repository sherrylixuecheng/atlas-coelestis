import Coelestis.ContinuumMechanics.BarotropicBernoulli

/-! FL-35 tests: a one-dimensional steady flow with varying pressure and potential.

On `Ω = ℝ` take unit density, uniform velocity `v = 1`, pressure `p(x) = -x`, potential
`Φ(x) = x` and enthalpy `H(q) = q`. The Euler equation `0 = -(1/ρ)∇p - ∇Φ` holds, the
streamline is `X(t) = t`, and the Bernoulli quantity is the constant `1/2`. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set
open scoped RealInnerProductSpace

-- On the proper spatial interval [0,1], unit flow with no forces has energy 1/2.
example :
    (fun t : ℝ => (0 : ℝ) + ⟪(fun _ : ℝ => (1 : ℝ)) t, (fun _ : ℝ => (1 : ℝ)) t⟫ / 2 +
      (0 : ℝ)) (1 / 2) = 1 / 2 := by
  norm_num [real_inner_comm]

example : MapsTo (fun t : ℝ => t) (Icc 0 1) (Icc 0 1) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => s) 1 (Icc 0 1) t :=
  ⟨mapsTo_id _, fun t _ => (hasDerivAt_id t).hasDerivWithinAt⟩

/-- A real derivative is the gradient form `innerSL ℝ f'` on `ℝ`. -/
private lemma hasFDerivWithinAt_univ_of_hasDerivAt {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) : HasFDerivWithinAt f (innerSL ℝ f') univ x := by
  have hForm : (innerSL ℝ f' : ℝ →L[ℝ] ℝ) = (1 : ℝ →L[ℝ] ℝ).smulRight f' := by
    ext
    simp [innerSL_apply_apply, Real.inner_apply]
  rw [hForm]
  exact hf.hasFDerivAt.hasFDerivWithinAt

private def velocity : ℝ → ℝ := fun _ => 1
private def velocityDeriv : ℝ → ℝ →L[ℝ] ℝ := fun _ => 0
private def pressure : ℝ → ℝ := fun x => -x
private def gradPressure : ℝ → ℝ := fun _ => -1
private def potential : ℝ → ℝ := fun x => x
private def gradPotential : ℝ → ℝ := fun _ => 1
private def density : ℝ → ℝ := fun _ => 1
private def enthalpy : ℝ → ℝ := fun q => q
private def streamline : ℝ → ℝ := fun t => t

/-- Known answer: the Bernoulli quantity at time 0 is `0 + 1/2 + 0 = 1/2`. -/
example : enthalpy (pressure (streamline 0)) +
    ⟪velocity (streamline 0), velocity (streamline 0)⟫ / 2 + potential (streamline 0) = 1 / 2 := by
  norm_num [enthalpy, pressure, streamline, velocity, potential, Real.inner_apply]

/-- Known answer: the Euler residual vanishes, `Dv(v) = 0 = -(1/ρ)·(-1) - 1`. -/
example (x : ℝ) : velocityDeriv x (velocity x) =
    -((density (pressure x))⁻¹ • gradPressure x) - gradPotential x := by
  simp [velocityDeriv, velocity, density, pressure, gradPressure, gradPotential]

/-- Non-vacuity witness: every hypothesis of `barotropic_bernoulli_streamline` is discharged
for the explicit flow, comparing the Bernoulli quantity at times 0 and 1. -/
example : enthalpy (pressure (streamline 0)) +
      ⟪velocity (streamline 0), velocity (streamline 0)⟫ / 2 + potential (streamline 0) =
    enthalpy (pressure (streamline 1)) +
      ⟪velocity (streamline 1), velocity (streamline 1)⟫ / 2 + potential (streamline 1) :=
  barotropic_bernoulli_streamline (univ : Set ℝ) (univ : Set ℝ) convex_univ uniqueDiffOn_univ
    velocity gradPressure gradPotential velocityDeriv pressure potential density enthalpy
    streamline
    (fun x _ => (hasFDerivAt_const (1 : ℝ) x).hasFDerivWithinAt)
    (fun x _ => hasFDerivWithinAt_univ_of_hasDerivAt (hasDerivAt_neg x))
    (fun x _ => hasFDerivWithinAt_univ_of_hasDerivAt (hasDerivAt_id' x))
    (fun x _ => by
      rw [show enthalpy = (fun q : ℝ => q) by rfl]
      simp [density]
      exact hasDerivAt_id' (pressure x))
    (fun x _ => by simp [velocityDeriv, velocity, density, pressure, gradPressure, gradPotential])
    (mapsTo_univ _ _)
    (fun t _ => (hasDerivAt_id' t).hasDerivWithinAt)
    (mem_univ 0) (mem_univ 1)

end Coelestis.ContinuumMechanics
