import Coelestis.CondensedMatter.HaldaneInteriorDiracFlux

/-!
# CD-14 · Finite-radius Dirac-valley completion

The two massive Dirac cones have finite-disk fluxes whose oriented difference
converges to the interior Haldane valley flux.  This supplies the analytic
finite-radius completion before any continuum-to-lattice refinement step.
-/

set_option autoImplicit false
open Filter MeasureTheory Set intervalIntegral
open scoped Topology

namespace Coelestis.CondensedMatter

 theorem haldane_dirac_finite_radius_flux_tendsto (m c : ℝ)
    (hgap : m ^ 2 ≠ 27 * c ^ 2) (hin : m ^ 2 < 27 * c ^ 2)
    (hc : c ≠ 0) :
    Tendsto
      (fun R : ℝ =>
        (∫ r in (0 : ℝ)..R,
          diracConeRadialBerry (m + 3 * Real.sqrt 3 * c) r) -
        (∫ r in (0 : ℝ)..R,
          diracConeRadialBerry (m - 3 * Real.sqrt 3 * c) r))
      atTop (𝓝 ((if 0 < c then (1 : ℝ) else -1) / 2)) := by
  let mp : ℝ := m + 3 * Real.sqrt 3 * c
  let mm : ℝ := m - 3 * Real.sqrt 3 * c
  have hmp : mp ≠ 0 := by
    intro h
    apply hgap
    dsimp [mp] at h
    have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hmm : mm ≠ 0 := by
    intro h
    apply hgap
    dsimp [mm] at h
    have hs : (Real.sqrt (3 : ℝ)) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hmpLim := dirac_cone_total_flux mp hmp
  have hmmLim := dirac_cone_total_flux mm hmm
  have hdiff := hmpLim.sub hmmLim
  have htarget : mp / (2 * |mp|) - mm / (2 * |mm|) =
      ((if 0 < c then (1 : ℝ) else -1) / 2) := by
    have hsign := haldane_interior_dirac_flux_sign m c hgap hin hc
    dsimp [mp, mm]
    rw [← hsign]
    field_simp [Real.pi_ne_zero]
  simpa [mp, mm, htarget] using hdiff

end Coelestis.CondensedMatter
