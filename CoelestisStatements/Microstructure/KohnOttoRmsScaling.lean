import CoelestisStatements.Microstructure.KohnOttoAveragedCoarsening
set_option autoImplicit false
namespace Coelestis.Microstructure
theorem kohnOtto_time_averaged_cube_lower_bound {T I : ℝ}
    (hT : 0 < T) (hI : 0 ≤ I) (hbound : 3 * T / 128 ≤ I ^ 3) :
    3 / (128 * T ^ 2) ≤ (I / T) ^ 3 := by sorry
theorem kohnOtto_energy_history_averaged_cube_lower_bound {T : ℝ}
    (hT : 0 < T) (E L e l : ℝ → ℝ) (hEc : Continuous E)
    (hE : ∀ t ∈ Set.Icc 0 T, 0 < E t)
    (hinterp : ∀ t ∈ Set.Icc 0 T, 1 ≤ E t * L t)
    (hdiss : ∀ t ∈ Set.Icc 0 T, l t ^ 2 ≤ -e t)
    (hEd : ∀ t ∈ Set.Icc 0 T, HasDerivAt E (e t) t)
    (hLd : ∀ t ∈ Set.Icc 0 T, HasDerivAt L (l t) t)
    (hlong : 128 * L 0 ^ 3 ≤ 3 * T) :
    3 / (128 * T ^ 2) ≤ ((∫ t in (0 : ℝ)..T, E t ^ 2) / T) ^ 3 := by sorry
end Coelestis.Microstructure
