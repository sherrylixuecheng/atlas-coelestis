import Coelestis.GeneralRelativity.SphericalADMFlux

/-!
# Tests for the spherical Cartesian ADM flux (GR-16 supplement)

* **Integrand witness.** The radial coefficient `q(s) = s` (so `dq = 1`) at `x = (1, 2, 0)`,
  `|x|² = 5`: the ADM integrand component `i = 0` is `2 q(5) x₀ = 10`.
* **Known answer.** `sphericalADMPerturbation q x 0 1 = q(5) · 1 · 2 = 10`.
* **Flux witness (Schwarzschild, `M = 1`).** `f(r) = 1 − 2/r` is asymptotically flat and its
  areal Hawking mass is identically `1` for `r > 0`; the theorem then gives flux → `1`. At
  `r = 4`, `f = 1/2` and the flux equals Hawking mass over `f`, namely `2`.
-/

open Filter
open scoped BigOperators Topology
open Coelestis.GeneralRelativity

namespace Coelestis.GeneralRelativity.SphericalADMFluxTest

private def x0 : Fin 3 → ℝ := ![1, 2, 0]

private lemma x0_sq : ∑ k, x0 k ^ 2 = 5 := by
  simp [x0, Fin.sum_univ_three]; norm_num

/-- **Known answer.** The perturbation component `h₀₁ = q(|x|²) x₀ x₁` for `q = id`. -/
example : sphericalADMPerturbation (fun s => s) x0 0 1 = 10 := by
  rw [sphericalADMPerturbation, x0_sq]; simp [x0]; norm_num

/-- **Witness.** The Cartesian ADM integrand for `q = id` at `x = (1, 2, 0)`, component `0`. -/
example :
    (∑ j, deriv (fun t => sphericalADMPerturbation (fun s => s) (sphericalADMLine x0 j t) 0 j) 0) -
      deriv (fun t => ∑ j, sphericalADMPerturbation (fun s => s) (sphericalADMLine x0 0 t) j j) 0 =
      10 := by
  rw [sphericalADM_cartesian_integrand (fun s => s) x0 1 (hasDerivAt_id _) 0, x0_sq]
  simp [x0]; norm_num

/-- Schwarzschild radial coefficient with mass `1`. -/
private noncomputable def fS (r : ℝ) : ℝ := 1 - 2 / r

private lemma hawking_fS (r : ℝ) (hr : 0 < r) : arealHawkingMass fS r = 1 := by
  rw [arealHawkingMass, fS]; field_simp; ring

/-- **Witness.** For Schwarzschild the normalized radial ADM flux tends to the mass `1`. -/
example : Tendsto (fun r => r ^ 3 * ((1 / fS r - 1) / r ^ 2) / 2) atTop (𝓝 1) := by
  refine sphericalADM_flux_tendsto fS 1 ?_ ?_
  · have h : Tendsto (fun r : ℝ => 2 / r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at this
    exact this
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (hawking_fS r hr).symm

/-- **Known answer.** At `r = 4`: `f = 1/2`, flux `= 2 =` Hawking mass `/ f`. -/
example : (4 : ℝ) ^ 3 * ((1 / fS 4 - 1) / 4 ^ 2) / 2 = 2 ∧
    arealHawkingMass fS 4 / fS 4 = 2 := by
  have hf : fS 4 = 1 / 2 := by norm_num [fS]
  refine ⟨by rw [hf]; norm_num, ?_⟩
  rw [← sphericalADM_flux_eq_hawking_div fS 4 (by norm_num) (by rw [hf]; norm_num), hf]
  norm_num

end Coelestis.GeneralRelativity.SphericalADMFluxTest
