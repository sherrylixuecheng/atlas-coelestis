import Coelestis.ContinuumMechanics.OscillatoryShearEulerAction

/-! An admissible amplitude variation and two distinct actual shear modes. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Complex Filter MeasureTheory Set

/-- Varying the amplitude of the first shear through true Haar-preserving loops
gives the derivative 1/105 at unit amplitude. -/
example :
    ∃ velocity : ℝ → EulerShearVelocity,
      (∀ ε, MeasurePreserving (eulerShearMap 1 (1 + ε) (1 / 2)) eulerShearHaar eulerShearHaar) ∧
      (∀ ε, ∀ᵐ q ∂eulerShearSpaceTime, velocity ε q = eulerShearVelocityField 1 (1 + ε) q.1 q.2) ∧
      HasDerivAt (fun ε => eulerShearKineticAction (velocity ε)) (1 / 105) 0 ∧
      eulerShearVariation 1 1 (eulerShearDisplacement 1 1) = 1 / 105 := by
  obtain ⟨u, hu⟩ := oscillatory_shear_velocity_in_l2 1 1
  let velocity := fun ε : ℝ => (1 + ε) • u
  have hRepresentation (ε : ℝ) : ∀ᵐ q ∂eulerShearSpaceTime,
      velocity ε q = eulerShearVelocityField 1 (1 + ε) q.1 q.2 := by
    filter_upwards [Lp.coeFn_smul (1 + ε) u, hu] with q hq huq
    change ((1 + ε) • u : EulerShearVelocity) q = _
    rw [hq]
    change (1 + ε) • u q = _
    rw [huq]
    simp [eulerShearVelocityField, Complex.real_smul]
    <;> ring
  have hEnergy (ε : ℝ) : eulerShearKineticAction (velocity ε) = (1 + ε) ^ 2 / 210 :=
    oscillatory_shear_kinetic_action 1 (by norm_num) (1 + ε) (velocity ε) (hRepresentation ε)
  have hExact : HasDerivAt (fun ε => eulerShearKineticAction (velocity ε)) (1 / 105) 0 := by
    simp_rw [hEnergy]
    convert ((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).div_const 210) using 1 <;> norm_num
  have hS : Continuous (fun q : ℝ × EulerShearTorus => eulerShearSine 1 q.2.2) :=
    Complex.continuous_im.comp ((AddCircle.fourier (1 : ℤ)).continuous.comp continuous_snd.snd)
  have hProfile : Continuous eulerShearProfile := by unfold eulerShearProfile; fun_prop
  have hQ : Continuous (Function.uncurry (eulerShearDisplacement 1 1)) :=
    Complex.continuous_ofReal.comp (((hProfile.comp continuous_fst).const_mul 1).mul hS)
  have hProfileD : Continuous eulerShearProfileD := by unfold eulerShearProfileD; fun_prop
  have hU : Continuous (Function.uncurry (eulerShearVelocityField 1 1)) :=
    Complex.continuous_ofReal.comp (((hProfileD.comp continuous_fst).const_mul 1).mul hS)
  obtain ⟨_, _, _, _, _, _, _, _, hTime⟩ := oscillatory_shear_geometry 1 1
  have hDV : HasDerivAt velocity u 0 := by
    simpa [velocity] using (((hasDerivAt_id (0 : ℝ)).const_add 1).smul_const u)
  have hDerived := oscillatory_shear_first_variation 1 1 velocity u
    (eulerShearDisplacement 1 1) (eulerShearVelocityField 1 1) hQ hU
    (fun t _ p => hTime t p) (by simpa using hRepresentation 0) hu hDV
  exact ⟨velocity, fun ε => (oscillatory_shear_geometry 1 (1 + ε)).2.2.2.1 (1 / 2),
    hRepresentation, hExact, hDerived.unique hExact⟩

/-- The unit amplitudes have constant positive separation in the actual quotient metric. -/
example :
    (∫ q, dist (eulerShearMap 1 1 q.1 q.2) (eulerShearMap 2 1 q.1 q.2) ^ 2
      ∂eulerShearSpaceTime) = 1 / 630 :=
  (oscillatory_shear_family_bounds 1 1 2 (by decide) (by decide) (by decide)).2.2.2

/-- The inverse-power case separates in the lift's Sobolev norm by its exact weighted value. -/
example :
    eulerShearTimeSobolevSq 1
      (fun t p => eulerShearDisplacement 1 1 t p - eulerShearDisplacement 2 (1 / 2) t p) =
      13 / 5040 := by
  have h := (oscillatory_shear_periodic_lift_separation 1 1 2 (by decide) (by decide)
    (by decide) 1 (1 / 2)).2.1
  norm_num at h
  exact h

end Coelestis.ContinuumMechanics
