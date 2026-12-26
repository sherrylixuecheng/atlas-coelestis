import Coelestis.Thermodynamics.DebyeHuckelCharging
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
  have hLin : HasDerivAt (fun s : ℝ => -(κ * s)) (-κ) r := by
    simpa using ((hasDerivAt_id' r).const_mul κ).fun_neg
  have hNum := hLin.exp.const_mul (Q * Real.exp (κ * a) / (4 * Real.pi * ε * (1 + κ * a)))
  refine (hNum.fun_div (hasDerivAt_id' r) hr).congr_deriv ?_
  field_simp <;> ring

/-- Gauss's law at the ion surface fixes the normalization. -/
theorem finiteIonPotential_surface_flux {Q ε κ a : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (ha : 0 < a) :
    ε * (-(4 * Real.pi * a ^ 2) * deriv (finiteIonPotential Q ε κ a) a) = Q := by
  rw [(finiteIonPotential_hasDerivAt Q ε κ a ha.ne').deriv]
  have hOne : 1 + κ * a ≠ 0 := by positivity
  have hPi := Real.pi_pos.ne'
  have hExp : Real.exp (κ * a) * Real.exp (-(κ * a)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    _ = Q * (Real.exp (κ * a) * Real.exp (-(κ * a))) := by
      have hε' := hε.ne'
      have ha' := ha.ne'
      field_simp
    _ = Q := by rw [hExp, mul_one]

/-- The reduced profile `u = r ψ` satisfies `u'' = κ² u` for `r > 0`. -/
theorem finiteIonPotential_radial_equation (Q ε κ a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s * finiteIonPotential Q ε κ a s)
        (-κ * (r * finiteIonPotential Q ε κ a r)) r ∧
      HasDerivAt (fun s => -κ * (s * finiteIonPotential Q ε κ a s))
        (κ ^ 2 * (r * finiteIonPotential Q ε κ a r)) r := by
  have hFirst : HasDerivAt (fun s => s * finiteIonPotential Q ε κ a s)
      (-κ * (r * finiteIonPotential Q ε κ a r)) r := by
    refine ((hasDerivAt_id' r).fun_mul
      (finiteIonPotential_hasDerivAt Q ε κ a hr.ne')).congr_deriv ?_
    have hr' := hr.ne'
    simp only [finiteIonPotential]
    generalize Q * Real.exp (κ * a) / (4 * Real.pi * ε * (1 + κ * a)) = A
    field_simp <;> ring
  exact ⟨hFirst, (hFirst.const_mul (-κ)).congr_deriv (by ring)⟩

/-- Potential of the ionic atmosphere at the ion surface. -/
theorem finiteIonPotential_reaction {Q ε κ a : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (ha : 0 < a) :
    finiteIonPotential Q ε κ a a - Q / (4 * Real.pi * ε * a) =
      -(κ / (4 * Real.pi * ε * (1 + κ * a))) * Q := by
  have hOne : 1 + κ * a ≠ 0 := by positivity
  have hPi := Real.pi_pos.ne'
  have hε' := hε.ne'
  have ha' := ha.ne'
  have hExp : Real.exp (κ * a) * Real.exp (-(κ * a)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hValue : finiteIonPotential Q ε κ a a = Q / (4 * Real.pi * ε * (1 + κ * a)) / a := by
    unfold finiteIonPotential
    calc
      _ = Q * (Real.exp (κ * a) * Real.exp (-(κ * a))) /
          (4 * Real.pi * ε * (1 + κ * a)) / a := by ring
      _ = _ := by rw [hExp, mul_one]
  rw [hValue]
  field_simp <;> ring

/-- Charging the finite ion gives the extended Debye–Hückel activity coefficient. -/
theorem extended_debye_huckel_of_charging {eps0 epsR kB T NA e I a : ℝ} (Z : ℝ)
    (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB) (hT : 0 < T) (ha : 0 < a) :
    (∫ q in (0 : ℝ)..(Z * e),
      (finiteIonPotential q (eps0 * epsR) (kappa eps0 epsR kB T NA e I) a a -
        q / (4 * Real.pi * (eps0 * epsR) * a))) / (kB * T) =
      Real.log (gammaDH (Z ^ 2) e NA I eps0 epsR kB T a) := by
  have hκ : 0 ≤ kappa eps0 epsR kB T NA e I := Real.sqrt_nonneg _
  have hGamma : gammaDH (Z ^ 2) e NA I eps0 epsR kB T a =
      Real.exp (-(Z ^ 2) * e ^ 2 * kappa eps0 epsR kB T NA e I /
        (8 * Real.pi * eps0 * epsR * kB * T *
          (1 + a * kappa eps0 epsR kB T NA e I))) := rfl
  rw [hGamma, Real.log_exp]
  simp only [finiteIonPotential_reaction (mul_pos h0 hR) hκ ha]
  rw [intervalIntegral.integral_const_mul, integral_id]
  generalize hκDef : kappa eps0 epsR kB T NA e I = κ at hκ ⊢
  have hOne : 1 + κ * a ≠ 0 := by positivity
  have hOne' : 1 + a * κ ≠ 0 := by positivity
  have hPi := Real.pi_pos.ne'
  have h0' := h0.ne'
  have hR' := hR.ne'
  have hk' := hk.ne'
  have hT' := hT.ne'
  rw [div_eq_div_iff (mul_ne_zero hk' hT') (by positivity)]
  field_simp <;> ring

/-- Explicit error of the limiting law: with `C κ` the limiting value of `-log γ`, the finite
radius changes it by at most the relative amount `κ a`. -/
theorem extended_debye_huckel_error {C κ a : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    0 ≤ C * κ - C * κ / (1 + κ * a) ∧
      C * κ - C * κ / (1 + κ * a) ≤ C * κ * (κ * a) := by
  have hka : 0 ≤ κ * a := mul_nonneg hκ ha
  have hOne : 0 < 1 + κ * a := by linarith
  have hCκ : 0 ≤ C * κ := mul_nonneg hC hκ
  have hEq : C * κ - C * κ / (1 + κ * a) = C * κ * (κ * a) / (1 + κ * a) := by
    field_simp <;> ring
  rw [hEq]
  exact ⟨div_nonneg (mul_nonneg hCκ hka) hOne.le,
    div_le_self (mul_nonneg hCκ hka) (by linarith)⟩

/-- Electroneutrality of the salt turns the mean of the squared charges into `-z₊ z₋`. -/
theorem mean_activity_charge_factor {nuP nuM zP zM : ℝ} (hSum : nuP + nuM ≠ 0)
    (hNeutral : nuP * zP + nuM * zM = 0) :
    (nuP * zP ^ 2 + nuM * zM ^ 2) / (nuP + nuM) = -(zP * zM) := by
  rw [div_eq_iff hSum]
  linear_combination (zP + zM) * hNeutral

end Coelestis.Thermodynamics
