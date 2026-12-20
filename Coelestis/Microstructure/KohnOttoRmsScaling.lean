import Coelestis.Microstructure.KohnOttoAveragedCoarsening

/-!
# MK-15 · Time-averaged cubic scaling

This assembly rewrites the long-time Kohn–Otto estimate as a scale-free
lower bound on the cube of the time-averaged squared energy.  The hypotheses
are exactly the scalar interpolation and dissipation inputs of the parent
result.  Spatial interpolation and the passage to weak Cahn–Hilliard solutions
remain external.
-/

set_option autoImplicit false

namespace Coelestis.Microstructure

/-- The integrated Kohn–Otto estimate implies the `T⁻²` lower scaling of the
cube of the time-averaged squared energy. -/
theorem kohnOtto_time_averaged_cube_lower_bound {T I : ℝ}
    (hT : 0 < T) (hI : 0 ≤ I) (hbound : 3 * T / 128 ≤ I ^ 3) :
    3 / (128 * T ^ 2) ≤ (I / T) ^ 3 := by
  have hT0 : 0 < T ^ 3 := by positivity
  have hdiv : 3 * T / 128 / T ^ 3 ≤ I ^ 3 / T ^ 3 :=
    div_le_div_of_nonneg_right hbound (le_of_lt hT0)
  calc
    3 / (128 * T ^ 2) = (3 * T / 128) / T ^ 3 := by
      field_simp
    _ ≤ I ^ 3 / T ^ 3 := hdiv
    _ = (I / T) ^ 3 := by field_simp

/-- Combining the parent theorem with the previous scaling rewrite gives the
Kohn–Otto time-averaged lower bound directly from the energy history. -/
theorem kohnOtto_energy_history_averaged_cube_lower_bound {T : ℝ}
    (hT : 0 < T) (E L e l : ℝ → ℝ) (hEc : Continuous E)
    (hE : ∀ t ∈ Set.Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Set.Icc 0 T, 1 ≤ E t * L t)
    (hdiss : ∀ t ∈ Set.Icc 0 T, l t ^ 2 ≤ -e t)
    (hEd : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (e t) t)
    (hLd : ∀ t ∈ Set.Icc 0 T, HasDerivAt L (l t) t)
    (hlong : 128 * L 0 ^ 3 ≤ 3 * T) :
    3 / (128 * T ^ 2) ≤
      ((∫ t in (0 : ℝ)..T, E t ^ 2) / T) ^ 3 := by
  have hbound := kohnOtto_time_integral_sq hT.le E L e l hEc hE hinterp hdiss hEd hLd hlong
  have hI : 0 ≤ (∫ t in (0 : ℝ)..T, E t ^ 2) := by
    exact intervalIntegral.integral_nonneg_of_forall hT.le (fun t => sq_nonneg (E t))
  exact kohnOtto_time_averaged_cube_lower_bound hT hI hbound

end Coelestis.Microstructure
