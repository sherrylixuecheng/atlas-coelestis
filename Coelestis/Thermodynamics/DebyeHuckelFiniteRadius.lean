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
Catalogue id: TH-14. Proof by GPT-6.2 Sol medium.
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
  let K := Q * Real.exp (κ * a) / (4 * Real.pi * ε * (1 + κ * a))
  have hExp : HasDerivAt (fun s : ℝ => Real.exp (-(κ * s))) (Real.exp (-(κ * r)) * -κ) r := by
    simpa using (((hasDerivAt_id r).const_mul κ).neg.exp)
  change HasDerivAt (fun s => K * Real.exp (-(κ * s)) / s)
    (-(K * Real.exp (-(κ * r)) * (1 + κ * r) / r ^ 2)) r
  convert (hExp.const_mul K).div (hasDerivAt_id r) hr using 1
  · rfl
  · simp only [id]
    field_simp [hr]
    <;> ring

/-- Gauss's law at the ion surface fixes the normalization. -/
theorem finiteIonPotential_surface_flux {Q ε κ a : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (ha : 0 < a) :
    ε * (-(4 * Real.pi * a ^ 2) * deriv (finiteIonPotential Q ε κ a) a) = Q := by
  rw [(finiteIonPotential_hasDerivAt Q ε κ a ha.ne').deriv, Real.exp_neg]
  have h : 0 < 1 + κ * a := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ ha.le)
  field_simp [h.ne', hε.ne', ha.ne', Real.pi_ne_zero, (Real.exp_pos (κ * a)).ne'] <;> ring

/-- The reduced profile `u = r ψ` satisfies `u'' = κ² u` for `r > 0`. -/
theorem finiteIonPotential_radial_equation (Q ε κ a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s => s * finiteIonPotential Q ε κ a s)
        (-κ * (r * finiteIonPotential Q ε κ a r)) r ∧
      HasDerivAt (fun s => -κ * (s * finiteIonPotential Q ε κ a s))
        (κ ^ 2 * (r * finiteIonPotential Q ε κ a r)) r := by
  have h : HasDerivAt (fun s => s * finiteIonPotential Q ε κ a s)
      (-κ * (r * finiteIonPotential Q ε κ a r)) r := by
    convert (hasDerivAt_id r).mul (finiteIonPotential_hasDerivAt Q ε κ a hr.ne') using 1
    · rfl
    · unfold finiteIonPotential
      simp only [id]
      field_simp [hr.ne'] <;> ring
  exact ⟨h, by convert h.const_mul (-κ) using 1 <;> ring⟩

/-- Potential of the ionic atmosphere at the ion surface. -/
theorem finiteIonPotential_reaction {Q ε κ a : ℝ} (hε : 0 < ε) (hκ : 0 ≤ κ) (ha : 0 < a) :
    finiteIonPotential Q ε κ a a - Q / (4 * Real.pi * ε * a) =
      -(κ / (4 * Real.pi * ε * (1 + κ * a))) * Q := by
  rw [finiteIonPotential, Real.exp_neg]
  have h : 0 < 1 + κ * a := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hκ ha.le)
  field_simp [h.ne', hε.ne', ha.ne', Real.pi_ne_zero, (Real.exp_pos (κ * a)).ne'] <;> ring

/-- Charging the finite ion gives the extended Debye–Hückel activity coefficient. -/
theorem extended_debye_huckel_of_charging {eps0 epsR kB T NA e I a : ℝ} (Z : ℝ)
    (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB) (hT : 0 < T) (ha : 0 < a) :
    (∫ q in (0 : ℝ)..(Z * e),
      (finiteIonPotential q (eps0 * epsR) (kappa eps0 epsR kB T NA e I) a a -
        q / (4 * Real.pi * (eps0 * epsR) * a))) / (kB * T) =
      Real.log (gammaDH (Z ^ 2) e NA I eps0 epsR kB T a) := by
  let K := kappa eps0 epsR kB T NA e I
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hE : 0 < eps0 * epsR := mul_pos h0 hR
  have hReac (q : ℝ) :
      finiteIonPotential q (eps0 * epsR) K a a - q / (4 * Real.pi * (eps0 * epsR) * a) =
        -(K / (4 * Real.pi * (eps0 * epsR) * (1 + K * a))) * q :=
    finiteIonPotential_reaction hE hK ha
  change (∫ q in (0 : ℝ)..(Z * e),
    finiteIonPotential q (eps0 * epsR) K a a - q / (4 * Real.pi * (eps0 * epsR) * a)) /
    (kB * T) = _
  simp_rw [hReac]
  rw [intervalIntegral.integral_const_mul, integral_id, gammaDH, Real.log_exp]
  have hDen : 0 < 1 + K * a := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hK ha.le)
  change -(K / (4 * Real.pi * (eps0 * epsR) * (1 + K * a))) *
      (((Z * e) ^ 2 - 0 ^ 2) / 2) / (kB * T) =
      -Z ^ 2 * e ^ 2 * K / (8 * Real.pi * eps0 * epsR * kB * T * (1 + a * K))
  rw [mul_comm a K]
  field_simp [hDen.ne', h0.ne', hR.ne', hk.ne', hT.ne', Real.pi_ne_zero] <;> ring

/-- Explicit error of the limiting law: with `C κ` the limiting value of `-log γ`, the finite
radius changes it by at most the relative amount `κ a`. -/
theorem extended_debye_huckel_error {C κ a : ℝ} (hC : 0 ≤ C) (hκ : 0 ≤ κ) (ha : 0 ≤ a) :
    0 ≤ C * κ - C * κ / (1 + κ * a) ∧
      C * κ - C * κ / (1 + κ * a) ≤ C * κ * (κ * a) := by
  have hζ : 0 ≤ κ * a := mul_nonneg hκ ha
  have hDen : 0 < 1 + κ * a := by linarith
  have hPos := mul_nonneg (mul_nonneg hC hκ) hζ
  constructor
  · rw [sub_nonneg, div_le_iff₀ hDen]
    nlinarith only [hPos]
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hDen]
    nlinarith only [mul_nonneg (mul_nonneg hC hκ) (sq_nonneg (κ * a))]

/-- Electroneutrality of the salt turns the mean of the squared charges into `-z₊ z₋`. -/
theorem mean_activity_charge_factor {nuP nuM zP zM : ℝ} (hSum : nuP + nuM ≠ 0)
    (hNeutral : nuP * zP + nuM * zM = 0) :
    (nuP * zP ^ 2 + nuM * zM ^ 2) / (nuP + nuM) = -(zP * zM) := by
  apply (div_eq_iff hSum).mpr
  linear_combination (zP + zM) * hNeutral

end Coelestis.Thermodynamics
