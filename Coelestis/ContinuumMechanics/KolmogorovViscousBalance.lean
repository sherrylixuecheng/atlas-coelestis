import Coelestis.ContinuumMechanics.KolmogorovRadialBalance
import Coelestis.ContinuumMechanics.KolmogorovLongitudinal

set_option autoImplicit false

/-!
# Viscous correction to the Kolmogorov four-fifths law (FL-44)

For a stationary homogeneous isotropic model, supply the radial balance with
viscosity ν, constant energy transfer ε and no scale-dependent forcing correction.
The second-order longitudinal structure function has derivative D₂ and the
viscosity-corrected third-order function is continuous at the origin. Integration
gives the finite-viscosity identity. The last section derives the radial balance
and continuity at the origin from the unforced FL-15 two-point (KHM) structures.
Derivation of those structures from the velocity equations and control of the
inertial-range limit require further hypotheses.
-/

namespace Coelestis.ContinuumMechanics

/-- Integrating the viscosity-corrected radial balance gives the exact correction
to the cubic longitudinal structure function. -/
theorem kolmogorov_viscous_correction {S₂ S₃ D₂ : ℝ → ℝ} {ν ε R : ℝ}
    (hR : 0 < R) (hsecond : ∀ r ∈ Set.Ioo 0 R, HasDerivAt S₂ (D₂ r) r)
    (horigin : ContinuousAt (fun r ↦ S₃ r - 6 * ν * D₂ r) 0)
    (hbalance : ∀ r ∈ Set.Ioo 0 R,
      HasDerivAt (fun t ↦ t ^ 4 * (S₃ t - 6 * ν * D₂ t)) (-4 * ε * r ^ 4) r)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 R) :
    S₃ r = 6 * ν * deriv S₂ r - (4 / 5 : ℝ) * ε * r := by
  rw [(hsecond r hr).deriv]
  have h := kolmogorov_four_fifths_of_radial_balance hR horigin hbalance hr
  linarith

end Coelestis.ContinuumMechanics

/-!
## The radial balance derived from the Kármán–Howarth–Monin equation

Here the hypotheses `hbalance` and `horigin` of `kolmogorov_viscous_correction` are derived,
for unforced separations, from the stationary two-point momentum equation of FL-15 (`KHMTrace`)
and the isotropic tensor identities (`KHMIsotropy`) on `[0, R]`, with `ε = ν G` and zero
forcing-increment term at `0 ≤ s ≤ R` (`hForce`, the idealized scale separation with stirring
only beyond `R`). With zero force the trace balance says `r² (T − 2νD) + (4/3)νG r³` has zero
derivative on `[0, R]`, so it vanishes (`khm_unforced_trace_flux`); the isotropic conversion
(`khm_longitudinal_derivative`) turns `3r³(T − 2νD)` into the derivative of `r⁴(S₃ − 6νD₂)`
(`khm_unforced_radial_balance`), and integration gives `S₃ − 6νD₂ = −(4/5)νG r`
(`khm_unforced_viscous_four_fifths`, `kolmogorov_viscous_correction_of_khm`). Not covered: the
derivation of the `KHMTrace` fields from a random Navier–Stokes field, and forced or
non-stationary flows. Added by Claude Opus 5.5 medium (built and verified as
`ContinuumMechanics.FL44KHMViscousBalance`, merged into this module on 2026-12-25).
-/

set_option autoImplicit false

open Set
open scoped InnerProductSpace

namespace Coelestis.ContinuumMechanics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν G R : ℝ}

/-- **Unforced trace flux.** Without forcing, `r² (T − 2νD) = −(4/3) ν G r³` on `[0, R]`. -/
theorem khm_unforced_trace_flux (A : KHMTrace H ν G R) (hR : 0 ≤ R)
    (hForce : ∀ s ∈ Icc 0 R, A.force s = 0) {r : ℝ} (hr : r ∈ Icc 0 R) :
    r ^ 2 * (A.T r - 2 * ν * A.D r) + (4 / 3 : ℝ) * (ν * G) * r ^ 3 = 0 := by
  have hK : ∀ s ∈ Icc 0 R, HasDerivAt
      (fun s => s ^ 2 * (A.T s - 2 * ν * A.D s) + (4 / 3 : ℝ) * (ν * G) * s ^ 3) 0 s := by
    intro s hs
    convert (khm_trace_balance A hs).add
      (((hasDerivAt_id' s).fun_pow 3).const_mul ((4 / 3 : ℝ) * (ν * G))) using 1
    rw [hForce s hs, inner_zero_right]
    simp only [show (3 : ℕ) - 1 = 2 from rfl, Nat.cast_ofNat]
    ring
  have hconst := constant_of_has_deriv_right_zero
    (fun s hs => (hK s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hK s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt) r hr
  simpa using hconst

/-- **Radial balance from KHM.** Without forcing, the FL-44 hypothesis
`(r⁴ (S₃ − 6νD₂))′ = −4 ε r⁴` holds on `[0, R]` with `ε = ν G`. -/
theorem khm_unforced_radial_balance {A : KHMTrace H ν G R} (I : KHMIsotropy A) (hR : 0 ≤ R)
    (hForce : ∀ s ∈ Icc 0 R, A.force s = 0) {r : ℝ} (hr : r ∈ Icc 0 R) :
    HasDerivAt (fun t => t ^ 4 * (I.S₃ t - 6 * ν * I.D₂ t)) (-4 * (ν * G) * r ^ 4) r := by
  have hflux := khm_unforced_trace_flux A hR hForce hr
  refine (khm_longitudinal_derivative I hr).congr_deriv ?_
  linear_combination (3 * r) * hflux

/-- The viscous-corrected longitudinal third moment is continuous at zero separation. -/
theorem khm_viscous_moment_continuousAt {A : KHMTrace H ν G R} (I : KHMIsotropy A)
    (hR : 0 ≤ R) : ContinuousAt (fun t => I.S₃ t - 6 * ν * I.D₂ t) 0 := by
  have h0 : (0 : ℝ) ∈ Icc 0 R := ⟨le_rfl, hR⟩
  exact (I.smooth₃ 0 h0).continuousAt.sub
    (continuousAt_const.mul (I.smooth₂ 0 h0).continuousAt)

/-- **Viscous four-fifths law from KHM.** Without forcing,
`S₃(r) − 6 ν D₂(r) = −(4/5) ν G r` for `0 < r < R`. -/
theorem khm_unforced_viscous_four_fifths {A : KHMTrace H ν G R} (I : KHMIsotropy A)
    (hR : 0 < R) (hForce : ∀ s ∈ Icc 0 R, A.force s = 0) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    I.S₃ r - 6 * ν * I.D₂ r = -(4 / 5 : ℝ) * (ν * G) * r :=
  kolmogorov_four_fifths_of_radial_balance (S₃ := fun t => I.S₃ t - 6 * ν * I.D₂ t)
    (ε := ν * G) hR (khm_viscous_moment_continuousAt I hR.le)
    (fun s hs => khm_unforced_radial_balance I hR.le hForce ⟨hs.1.le, hs.2.le⟩) hr

/-- **FL-44.1 with its balance derived.** If `D₂` is the derivative of the longitudinal second
moment `S₂` on `(0, R)`, then without forcing `S₃(r) = 6 ν S₂′(r) − (4/5) ν G r`. -/
theorem kolmogorov_viscous_correction_of_khm {A : KHMTrace H ν G R} (I : KHMIsotropy A)
    {S₂ : ℝ → ℝ} (hR : 0 < R) (hForce : ∀ s ∈ Icc 0 R, A.force s = 0)
    (hsecond : ∀ r ∈ Ioo 0 R, HasDerivAt S₂ (I.D₂ r) r) {r : ℝ} (hr : r ∈ Ioo 0 R) :
    I.S₃ r = 6 * ν * deriv S₂ r - (4 / 5 : ℝ) * (ν * G) * r :=
  kolmogorov_viscous_correction hR hsecond (khm_viscous_moment_continuousAt I hR.le)
    (fun s hs => khm_unforced_radial_balance I hR.le hForce ⟨hs.1.le, hs.2.le⟩) hr

end Coelestis.ContinuumMechanics
