import Coelestis.ContinuumMechanics.RayleighBenardThreeDimensionalTorus

/-! A diagonal planar wave embedded in the three-dimensional frequency lattice. -/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

example : rayleighSpatialWavenumbers Real.pi 2 ![1, 0, 1] =
    (Real.pi, 0, Real.pi) := by
  norm_num [rayleighSpatialWavenumbers]

end Coelestis.ContinuumMechanics

open MeasureTheory UnitAddTorus
open scoped NNReal lp

namespace Coelestis.ContinuumMechanics

local notation "Layer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

example : ∃ θ : ℝ≥0 → Layer, Continuous θ ∧ θ 0 = mFourierBasis (![1, 0, 1] : Fin 3 → ℤ) := by
  classical
  let i : Fin 3 → ℤ := ![1, 0, 1]
  let basis := mFourierBasis (d := Fin 3)
  have hSupport (j : Fin 3 → ℤ) (hj : (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0) :
      basis.repr 0 j = 0 ∧ basis.repr (basis i) j = 0 := by
    have hij : i ≠ j := by
      intro h
      subst j
      rcases hj with h | h
      · norm_num [i] at h
      · norm_num [i] at h
    refine ⟨by simp, ?_⟩
    rw [basis.repr_self]
    exact lp.single_apply_ne 2 i 1 hij.symm
  obtain ⟨_, _, _, _, _, θ, _, _, _, _, _, _, _, _, hθ, _, hθ₀, _⟩ :=
    rayleigh_benard_spatial_torus_ivp 1 2 1 1 one_pos (by norm_num) one_pos 0 0 (basis i)
      hSupport (fun _ _ _ => by simp)
  exact ⟨θ, hθ, hθ₀⟩

end Coelestis.ContinuumMechanics
