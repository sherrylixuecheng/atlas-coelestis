import CoelestisStatements.Thermodynamics.DebyeHuckelCharging
import Stoodfast.Chemistry.DebyeHuckel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Extended Debye–Hückel law from an ion of finite radius (TH-14)

Theory: outside an ion of radius `a > 0` and central charge `Q` the linearized
Poisson–Boltzmann potential is `Q exp(κ a) exp(-κ r) / (4 π ε (1 + κ a) r)`. Its flux through the
ion surface is `Q`. Subtracting the bare Coulomb value at `r = a` and charging the ion at fixed
`κ` gives the extended activity coefficient `gammaDH` of the Stoodfast library.
Assumptions: linear response, uniform permittivity, no mobile charge for `r < a`, `κ ≥ 0` held
fixed during charging.
Results: surface flux, radial equation, reaction potential, charging integral, explicit distance
to the limiting law, and the mean-activity charge factor.
Proof sketch: differentiate the profile, evaluate at the surface, integrate a linear function.
Not covered: nonlinear response, ion pairing, solvent structure.
Catalogue id: TH-14. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

open Stoodfast.Chemistry.DebyeHuckel

/-- Screened potential outside an ion of radius `a` carrying charge `Q`. -/
noncomputable def finiteIonPotential (Q ε κ a r : ℝ) : ℝ :=
  Q * Real.exp (κ * a) / (4 * Real.pi * ε * (1 + κ * a)) * Real.exp (-(κ * r)) / r

/-- Radial derivative of the screened potential. -/
theorem finiteIonPotential_hasDerivAt (Q ε κ a : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (finiteIonPotential Q ε κ a)
      (-(Q * Real.exp (κ * a) / (4 * Real.pi * ε * (1 + κ * a)) * Real.exp (-(κ * r)) *
        (1 + κ * r) / r ^ 2)) r := by
  sorry

/-- Gauss's law at the ion surface fixes the normalization. -/
theorem finiteIonPotential_surface_flux {Q ε κ a : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (ha : 0 < a) :
    ε * (-(4 * Real.pi * a ^ 2) * deriv (finiteIonPotential Q ε κ a) a) = Q := by
  sorry

/-- The reduced profile `u = r ψ` satisfies `u'' = κ² u` for `r > 0`. -/
theorem finiteIonPotential_radial_equation (Q ε κ a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s * finiteIonPotential Q ε κ a s)
        (-κ * (r * finiteIonPotential Q ε κ a r)) r ∧
      HasDerivAt (fun s => -κ * (s * finiteIonPotential Q ε κ a s))
        (κ ^ 2 * (r * finiteIonPotential Q ε κ a r)) r := by
  sorry

/-- Potential of the ionic atmosphere at the ion surface. -/
theorem finiteIonPotential_reaction {Q ε κ a : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (ha : 0 < a) :
    finiteIonPotential Q ε κ a a - Q / (4 * Real.pi * ε * a) =
      -(κ / (4 * Real.pi * ε * (1 + κ * a))) * Q := by
  sorry

/-- Charging the finite ion gives the extended Debye–Hückel activity coefficient. -/
theorem extended_debye_huckel_of_charging {eps0 epsR kB T NA e I a : ℝ} (Z : ℝ)
    (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB) (hT : 0 < T) (ha : 0 < a) :
    (∫ q in (0 : ℝ)..(Z * e),
      (finiteIonPotential q (eps0 * epsR) (kappa eps0 epsR kB T NA e I) a a -
        q / (4 * Real.pi * (eps0 * epsR) * a))) / (kB * T) =
      Real.log (gammaDH (Z ^ 2) e NA I eps0 epsR kB T a) := by
  sorry

/-- Explicit error of the limiting law: with `C κ` the limiting value of `-log γ`, the finite
radius changes it by at most the relative amount `κ a`. -/
theorem extended_debye_huckel_error {C κ a : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    0 ≤ C * κ - C * κ / (1 + κ * a) ∧
      C * κ - C * κ / (1 + κ * a) ≤ C * κ * (κ * a) := by
  sorry

/-- Electroneutrality of the salt turns the mean of the squared charges into `-z₊ z₋`. -/
theorem mean_activity_charge_factor {nuP nuM zP zM : ℝ} (hSum : nuP + nuM ≠ 0)
    (hNeutral : nuP * zP + nuM * zM = 0) :
    (nuP * zP ^ 2 + nuM * zM ^ 2) / (nuP + nuM) = -(zP * zM) := by
  sorry

end Coelestis.Thermodynamics
