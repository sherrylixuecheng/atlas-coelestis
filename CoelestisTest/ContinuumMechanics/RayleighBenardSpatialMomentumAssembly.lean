import Coelestis.ContinuumMechanics.RayleighBenardSpatialMomentumAssembly

/-! A vertically constant transverse velocity at horizontal frequency one. -/

set_option autoImplicit false

open MeasureTheory UnitAddTorus
open scoped NNReal lp

namespace Coelestis.ContinuumMechanics

example : ∃ V : ℝ → ℂ, V 0 = 1 ∧ HasDerivAt V (-1) 0 := by
  classical
  let i : Fin 3 → ℤ := ![1, 0, 0]
  let b := mFourierBasis (d := Fin 3)
  have hCoeff (j : Fin 3 → ℤ) (hj : j ≠ i) : b.repr (b i) j = 0 := by
    rw [b.repr_self]
    exact lp.single_apply_ne 2 i 1 hj
  have hMean (j : Fin 3 → ℤ) (hj₀ : j 0 = 0) (_ : j 1 = 0) :
      b.repr 0 j = 0 ∧ b.repr (b i) j = 0 ∧ b.repr 0 j = 0 := by
    have hji : j ≠ i := by intro h; subst j; norm_num [i] at hj₀
    simp [hCoeff j hji]
  have hDiv (j : Fin 3 → ℤ) :
      let (x, y, z) := rayleighSpatialWavenumbers 1 2 j
      (x : ℂ) * b.repr 0 j + (y : ℂ) * b.repr (b i) j +
        (z : ℂ) * b.repr 0 j = 0 := by
    by_cases h : j = i
    · subst j
      simp [rayleighSpatialWavenumbers, i]
    · simp [rayleighSpatialWavenumbers, hCoeff j h]
  obtain ⟨_, v, _, _, _, _, V, _, _, _, _, _, _, _, _, _, hv₀, _, _, hF, hE⟩ :=
    rayleigh_benard_spatial_momentum_ivp 1 2 1 1 one_pos (by norm_num) one_pos 0 (b i) 0 0
      hMean (by simp) (by simp) hDiv
  have hVi : V i 0 = 1 := by
    have h := (hF 0 i).2.1
    change b.repr (v 0) i = V i 0 at h
    rw [hv₀, b.repr_self, lp.single_apply_self] at h
    exact h.symm
  refine ⟨V i, hVi, ?_⟩
  have hi : i 0 ≠ 0 ∨ i 1 ≠ 0 := Or.inl (by norm_num [i])
  have h := (hE i hi 0).2.1
  simpa [rayleighSpatialWavenumbers, i, hVi] using h

end Coelestis.ContinuumMechanics
