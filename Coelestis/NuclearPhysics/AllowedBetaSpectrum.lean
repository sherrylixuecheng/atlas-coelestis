import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# NP-04 · Allowed beta-decay phase space and Sargent's rule

In units with c = 1, assume a massless neutrino, negligible nuclear recoil,
an energy-independent transition coefficient K, and no Coulomb distortion.
The input is the radial momentum density K p² (E₀ − E(p))² obtained after
eliminating the neutrino energy. The Jacobian of p(E) = √(E² − m²) gives
the energy density for total electron energy E in the interior of the
physical interval m < E < E₀. In the ideal massless-electron model,
integrating the polynomial spectrum gives Sargent's fifth-power law.
The momentum-density hypothesis excludes the derivation from the weak
Hamiltonian and corrections to the allowed spectrum.
-/

namespace Coelestis.NuclearPhysics

/-- The assumed momentum density in the allowed, recoil-free phase-space model. -/
noncomputable def allowedBetaMomentumDensity (K endpoint mass momentum : ℝ) : ℝ :=
  K * momentum ^ 2 * (endpoint - Real.sqrt (momentum ^ 2 + mass ^ 2)) ^ 2

/-- The Jacobian transforms the momentum density to K p E (E₀ − E)². -/
theorem allowed_beta_energy_density (K endpoint mass energy : ℝ)
    (hmass : 0 ≤ mass) (henergy : energy ∈ Set.Ioo mass endpoint) :
    let momentum := Real.sqrt (energy ^ 2 - mass ^ 2)
    allowedBetaMomentumDensity K endpoint mass momentum *
        deriv (fun E : ℝ => Real.sqrt (E ^ 2 - mass ^ 2)) energy =
      K * momentum * energy * (endpoint - energy) ^ 2 := by
  dsimp only
  have henergyPos : 0 < energy := hmass.trans_lt henergy.1
  have hradicand : 0 < energy ^ 2 - mass ^ 2 := by
    rw [show energy ^ 2 - mass ^ 2 = (energy - mass) * (energy + mass) by ring]
    exact mul_pos (sub_pos.mpr henergy.1) (add_pos_of_pos_of_nonneg henergyPos hmass)
  have hmomentum : 0 < Real.sqrt (energy ^ 2 - mass ^ 2) := Real.sqrt_pos.2 hradicand
  have hquadratic : HasDerivAt (fun E : ℝ => E ^ 2 - mass ^ 2) (2 * energy) energy := by
    simpa using ((hasDerivAt_id energy).pow 2).sub_const (mass ^ 2)
  have hshell : (Real.sqrt (energy ^ 2 - mass ^ 2)) ^ 2 + mass ^ 2 = energy ^ 2 := by
    rw [Real.sq_sqrt hradicand.le]
    ring
  rw [(hquadratic.sqrt hradicand.ne').deriv, allowedBetaMomentumDensity, hshell,
    Real.sqrt_sq henergyPos.le]
  field_simp [hmomentum.ne']

/-- The integrated allowed spectrum in the massless-electron model. -/
theorem allowed_beta_sargent_rule (K endpoint : ℝ) (hendpoint : 0 ≤ endpoint) :
    (∫ E in 0..endpoint, allowedBetaMomentumDensity K endpoint 0 E) = K * endpoint ^ 5 / 30 := by
  calc
    _ = ∫ E in 0..endpoint, K * (E ^ 2 * (endpoint - E) ^ 2) := by
      apply intervalIntegral.integral_congr_Ioo_of_le hendpoint
      intro E hE
      simp [allowedBetaMomentumDensity, Real.sqrt_sq hE.1.le, mul_assoc]
    _ = _ := by
      have hExpand :
          (fun E : ℝ => E ^ 2 * (endpoint - E) ^ 2) =
            (fun E : ℝ => endpoint ^ 2 * E ^ 2 - 2 * endpoint * E ^ 3 + E ^ 4) := by
        funext E
        ring
      have h₂ : Continuous (fun E : ℝ => endpoint ^ 2 * E ^ 2) := by fun_prop
      have h₃ : Continuous (fun E : ℝ => 2 * endpoint * E ^ 3) := by fun_prop
      have h₂₃ : Continuous (fun E : ℝ => endpoint ^ 2 * E ^ 2 - 2 * endpoint * E ^ 3) :=
        h₂.sub h₃
      have h₄ : Continuous (fun E : ℝ => E ^ 4) := by fun_prop
      rw [intervalIntegral.integral_const_mul, hExpand,
        intervalIntegral.integral_add (h₂₃.intervalIntegrable 0 endpoint)
          (h₄.intervalIntegrable 0 endpoint),
        intervalIntegral.integral_sub (h₂.intervalIntegrable 0 endpoint) (h₃.intervalIntegrable 0 endpoint),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_pow, integral_pow, integral_pow]
      ring

end Coelestis.NuclearPhysics
