import Coelestis.Plasma.DebyeYukawa
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# TH-26 · Debye–Hückel limiting law from test-ion charging

Subtract the bare Coulomb potential from the PL-24 screened profile, and
take the radial limit at the source. With the bulk screening length held fixed
during test-ion charging, integrate that regular potential over the test charge
to obtain the excess chemical potential per ion. Dividing by k_B T gives the
natural logarithm of the activity coefficient and the square-root dependence on
ionic strength using the Debye length convention of Stoodfast. The calculation
assumes the linearized point-ion electrolyte and does not estimate nonlinear or
finite-ion-size corrections.
-/

namespace Coelestis.Thermodynamics

open Filter Topology Coelestis.Plasma Stoodfast.Chemistry.Electrolyte
open MeasureTheory

/-- Regular part at the origin of the screened potential in PL-24. -/
theorem debye_regular_potential (q ε lD : ℝ) :
    Tendsto (fun r => debyeYukawaPotential q ε lD r - (q / ε) / (4 * Real.pi * r))
      (𝓝[>] 0) (𝓝 (-(q / ε / (4 * Real.pi)) / lD)) := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_mul (-(1 / lD))).exp
  have h' : HasDerivAt (fun r : ℝ => Real.exp (-(1 / lD) * r)) (-(1 / lD)) 0 := by
    simpa using h
  have hlim := h'.tendsto_slope_zero_right.const_mul (q / ε / (4 * Real.pi))
  have hValue : (q / ε / (4 * Real.pi)) * (-(1 / lD)) =
      -(q / ε / (4 * Real.pi)) / lD := by ring
  rw [hValue] at hlim
  refine hlim.congr (fun r => ?_)
  simp [debyeYukawaPotential, div_eq_mul_inv]
  ring

/-- Integrating the regular reaction potential gives the limiting activity law. -/
theorem debye_huckel_ln_activity_of_charging {eps0 epsR kB T NA e I : ℝ}
    (heps0 : 0 < eps0) (hepsR : 0 < epsR) (hk : 0 < kB) (hT : 0 < T)
    (hNA : 0 < NA) (he : 0 < e) (hI : 0 < I) (Q : ℝ) (φreg : ℝ → ℝ)
    (hRegular : ∀ q, Tendsto (fun r => debyeYukawaPotential q (eps0 * epsR)
      (debyeLength eps0 epsR kB T NA e I) r - (q / (eps0 * epsR)) / (4 * Real.pi * r))
      (𝓝[>] 0) (𝓝 (φreg q))) :
    (∫ q in 0..Q, φreg q) / (kB * T) =
      -(Q ^ 2 / (8 * Real.pi * (eps0 * epsR) * (kB * T))) *
        Real.sqrt (2 * NA * e ^ 2 / (eps0 * epsR * kB * T)) * Real.sqrt I := by
  have hκ : 1 / debyeLength eps0 epsR kB T NA e I =
      Real.sqrt (2 * NA * e ^ 2 / (eps0 * epsR * kB * T)) * Real.sqrt I := by
    have hpos : 0 < debyeLength eps0 epsR kB T NA e I := Real.sqrt_pos.mpr (by positivity)
    have hsq := debyeLength_sq heps0 hepsR hk hT hNA he hI
    have hleft : (1 / debyeLength eps0 epsR kB T NA e I) ^ 2 =
        2 * NA * e ^ 2 / (eps0 * epsR * kB * T) * I := by
      rw [div_pow, hsq]
      field_simp
    have hright : (Real.sqrt (2 * NA * e ^ 2 / (eps0 * epsR * kB * T)) * Real.sqrt I) ^ 2 =
        2 * NA * e ^ 2 / (eps0 * epsR * kB * T) * I := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hI.le]
    exact (pow_left_inj₀ (by positivity) (by positivity) (by decide)).mp (hleft.trans hright.symm)
  have hφ : φreg = fun q => -(1 / (eps0 * epsR) / (4 * Real.pi) /
      debyeLength eps0 epsR kB T NA e I) * q := by
    funext q
    rw [tendsto_nhds_unique (hRegular q)
      (debye_regular_potential q (eps0 * epsR) (debyeLength eps0 epsR kB T NA e I))]
    ring
  rw [hφ, intervalIntegral.integral_const_mul, integral_id]
  have hκ' : (debyeLength eps0 epsR kB T NA e I)⁻¹ =
      Real.sqrt (2 * NA * e ^ 2 / (eps0 * epsR * kB * T)) * Real.sqrt I := by simpa using hκ
  simp only [div_eq_mul_inv, hκ']
  ring_nf

end Coelestis.Thermodynamics
