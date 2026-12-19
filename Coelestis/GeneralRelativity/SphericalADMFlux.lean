import Coelestis.GeneralRelativity.SphericalPositiveMass
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# The spherical Cartesian ADM flux and the areal Hawking mass (GR-16 supplement)

For a radial perturbation (h_{ij}=q(|x|^2)x_i x_j), the Cartesian
ADM integrand before contraction with the normal is
(partial_j h_{ij}-partial_i h_{jj}=2q(|x|^2)x_i).
The derivative of the radial coefficient cancels. On a sphere of areal
radius (r), the radial scalar flux is (r^3 q(r^2)/2) after the sphere
area and the conventional (16π) normalization are included. With
(q(r^2)=(f(r)^{-1}-1)/r^2), the resulting flux is the Hawking mass
divided by (f(r)). Asymptotic flatness in this chart therefore identifies
their limits. The general coordinate-invariant ADM mass remains open.
-/

open Filter Set
open scoped BigOperators Topology

namespace Coelestis.GeneralRelativity

set_option autoImplicit false


/-- A coordinate line through the Cartesian point. -/
def sphericalADMLine (x : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) (i : Fin 3) : ℝ :=
  x i + (if i = j then 1 else 0) * t

/-- The radial perturbation in a Cartesian chart. -/
noncomputable def sphericalADMPerturbation (q : ℝ → ℝ) (x : Fin 3 → ℝ)
    (i j : Fin 3) : ℝ :=
  q (∑ k, x k ^ 2) * (x i * x j)

set_option maxHeartbeats 800000 in
/-- Differentiating the Cartesian perturbation gives the first-order ADM
integrand vector. The terms involving the derivative of (q) cancel. -/
theorem sphericalADM_cartesian_integrand
    (q : ℝ → ℝ) (x : Fin 3 → ℝ) (dq : ℝ)
    (hq : HasDerivAt q dq (∑ k, x k ^ 2)) (i : Fin 3) :
    (∑ j, deriv (fun t => sphericalADMPerturbation q (sphericalADMLine x j t) i j) 0) -
      deriv (fun t => ∑ j, sphericalADMPerturbation q (sphericalADMLine x i t) j j) 0 =
      2 * q (∑ k, x k ^ 2) * x i := by
  let S : ℝ := ∑ k, x k ^ 2
  let δ := fun i j : Fin 3 => if i = j then (1 : ℝ) else 0
  have hLine (i j : Fin 3) :
      HasDerivAt (fun t => sphericalADMLine x j t i) (δ i j) 0 := by
    simpa only [sphericalADMLine, δ, mul_one, id_eq] using
      (((hasDerivAt_id (0 : ℝ)).const_mul (δ i j)).const_add (x i))
  have hRadius (j : Fin 3) :
      HasDerivAt (fun t => ∑ k, sphericalADMLine x j t k ^ 2) (2 * x j) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hLine k j).pow 2
    apply h.congr_deriv
    fin_cases j <;> simp [sphericalADMLine, δ, Fin.sum_univ_succ]
  have hMetric (i j k : Fin 3) :
      HasDerivAt (fun t => sphericalADMPerturbation q (sphericalADMLine x k t) i j)
        (dq * (2 * x k) * (x i * x j) + q S * (δ i k * x j + x i * δ j k)) 0 := by
    have hqAt : HasDerivAt q dq ((fun t : ℝ => ∑ j, sphericalADMLine x k t j ^ 2) 0) := by
      simpa [sphericalADMLine] using hq
    have hLink := hqAt.comp 0 (hRadius k)
    simpa [sphericalADMPerturbation, sphericalADMLine, S, Function.comp_def] using
      hLink.fun_mul ((hLine i k).fun_mul (hLine j k))
  have hDiv (j : Fin 3) :
      deriv (fun t => sphericalADMPerturbation q (sphericalADMLine x j t) i j) 0 =
        dq * (2 * x j) * (x i * x j) + q S * (δ i j * x j + x i * δ j j) :=
    (hMetric i j j).deriv
  simp_rw [hDiv]
  rw [(HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hMetric j j i)).deriv]
  change (∑ j : Fin 3, _) - (∑ j : Fin 3, _) = 2 * q S * x i
  fin_cases i <;> simp [δ, Fin.sum_univ_succ] <;> ring

/-- The sphere-normalized radial ADM flux is Hawking mass divided by the
radial coefficient. -/
theorem sphericalADM_flux_eq_hawking_div (f : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r) (hf : f r ≠ 0) :
    r ^ 3 * ((1 / f r - 1) / r ^ 2) / 2 = arealHawkingMass f r / f r := by
  rw [arealHawkingMass]
  field_simp [hf, hr.ne']
  <;> ring

/-- On an asymptotically flat spherical end, the normalized radial ADM flux
tends to the same limit as the Hawking mass. -/
theorem sphericalADM_flux_tendsto (f : ℝ → ℝ) (M : ℝ)
    (hFlat : Tendsto f atTop (𝓝 1))
    (hMass : Tendsto (arealHawkingMass f) atTop (𝓝 M)) :
    Tendsto (fun r => r ^ 3 * ((1 / f r - 1) / r ^ 2) / 2) atTop (𝓝 M) := by
  have hPositive : ∀ᶠ r in atTop, 0 < f r :=
    hFlat.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hNonzero : ∀ᶠ r in atTop, f r ≠ 0 := hPositive.mono fun _ hr => hr.ne'
  have h := hMass.div hFlat (by norm_num : (1 : ℝ) ≠ 0)
  simp only [div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hNonzero] with r hr hf
  exact (sphericalADM_flux_eq_hawking_div f r hr hf).symm
end Coelestis.GeneralRelativity
