import Coelestis.Elasticity.BoussinesqSynthesizedTraction

/-!
# EA-22 · Stress check at a prescribed positive central pressure

For positive elastic constants one and one, the surface stress of an admissible
load with value 2 at the centre has exactly the compressive value −2.
-/

set_option autoImplicit false

open MeasureTheory Coelestis.Elasticity
open scoped FourierTransform

example {p : ℂ → ℝ} (hp : Continuous p) (hpInt : Integrable p) (hp₀ : p 0 = 2)
    (hP : boussinesqPressureMoments (𝓕 (fun y => Complex.ofReal (p y)))) :
    (1 : ℂ) * (deriv (fun t : ℝ => boussinesqTangentialSuperposition 1 1 p 1 (0 + t • (1 : ℂ)) 0) 0 +
      deriv (fun t : ℝ => boussinesqTangentialSuperposition 1 1 p Complex.I (0 + t • Complex.I) 0) 0) +
      (3 : ℂ) * deriv (boussinesqInwardSuperposition 1 1 p 0) 0 = -2 := by
  have h := (boussinesq_synthesized_surface_traction (lam := 1) (μ := 1)
    (by norm_num) (by norm_num) hp hpInt hP 0).2
  norm_num [hp₀] at h ⊢
  exact h
