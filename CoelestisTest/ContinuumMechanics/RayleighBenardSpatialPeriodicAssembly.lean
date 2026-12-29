import Coelestis.ContinuumMechanics.RayleighBenardSpatialPeriodicAssembly

/-! The zero-frequency shear of the complete periodic solution persists. -/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal lp

namespace Coelestis.ContinuumMechanics

local notation "SpatialLayer" => Lp ℂ 2
  (Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ))))

/-- A constant horizontal shear persists even with nonzero buoyancy parameter. -/
example : ∃ u : ℝ≥0 → SpatialLayer, Continuous u ∧
    ∀ t : ℝ≥0, mFourierBasis.repr (u t) (0 : Fin 3 → ℤ) = 1 := by
  classical
  let j₀ : Fin 3 → ℤ := 0
  let b := mFourierBasis (d := Fin 3)
  have hCoeff (j : Fin 3 → ℤ) (hj : j ≠ j₀) : b.repr (b j₀) j = 0 := by
    rw [b.repr_self]
    exact lp.single_apply_ne 2 j₀ 1 hj
  have hDiv (j : Fin 3 → ℤ) :
      let (x, y, z) := rayleighSpatialWavenumbers 1 2 j
      (x : ℂ) * b.repr (b j₀) j + (y : ℂ) * b.repr 0 j + (z : ℂ) * b.repr 0 j = 0 := by
    by_cases h : j = j₀
    · subst j
      simp [rayleighSpatialWavenumbers, j₀]
    · simp [rayleighSpatialWavenumbers, hCoeff j h]
  obtain ⟨u, _, _, _, _, U, _, _, _, _, hu, _, _, _, _, hu₀, _, _, _, hF, hE⟩ :=
    rayleigh_benard_spatial_periodic_fourier_ivp 1 2 1 12 one_pos (by norm_num) one_pos
      (b j₀) 0 0 0 (by simp) hDiv
  have hU₀ : U j₀ 0 = 1 := by
    have h := (hF 0 j₀).1
    change b.repr (u 0) j₀ = U j₀ 0 at h
    rw [hu₀, b.repr_self, lp.single_apply_self] at h
    exact h.symm
  have hU (t : ℝ) : HasDerivAt (U j₀) 0 t := by
    simpa [rayleighSpatialWavenumbers, j₀] using (hE j₀ t).1
  refine ⟨u, hu, fun t => ?_⟩
  change b.repr (u t) j₀ = 1
  calc
    _ = U j₀ t := (hF t j₀).1
    _ = U j₀ 0 := is_const_of_deriv_eq_zero (fun t => (hU t).differentiableAt)
      (fun t => (hU t).deriv) t 0
    _ = 1 := hU₀

end Coelestis.ContinuumMechanics
