import CoelestisStatements.GeneralRelativity.SphericalPositiveMass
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

/-- Differentiating the Cartesian perturbation gives the first-order ADM
integrand vector. The terms involving the derivative of (q) cancel. -/
theorem sphericalADM_cartesian_integrand
    (q : ℝ → ℝ) (x : Fin 3 → ℝ) (dq : ℝ)
    (hq : HasDerivAt q dq (∑ k, x k ^ 2)) (i : Fin 3) :
    (∑ j, deriv (fun t => sphericalADMPerturbation q (sphericalADMLine x j t) i j) 0) -
      deriv (fun t => ∑ j, sphericalADMPerturbation q (sphericalADMLine x i t) j j) 0 =
      2 * q (∑ k, x k ^ 2) * x i := by
  sorry

/-- The sphere-normalized radial ADM flux is Hawking mass divided by the
radial coefficient. -/
theorem sphericalADM_flux_eq_hawking_div (f : ℝ → ℝ) (r : ℝ)
    (hr : 0 < r) (hf : f r ≠ 0) :
    r ^ 3 * ((1 / f r - 1) / r ^ 2) / 2 = arealHawkingMass f r / f r := by
  sorry

/-- On an asymptotically flat spherical end, the normalized radial ADM flux
tends to the same limit as the Hawking mass. -/
theorem sphericalADM_flux_tendsto (f : ℝ → ℝ) (M : ℝ)
    (hFlat : Tendsto f atTop (𝓝 1))
    (hMass : Tendsto (arealHawkingMass f) atTop (𝓝 M)) :
    Tendsto (fun r => r ^ 3 * ((1 / f r - 1) / r ^ 2) / 2) atTop (𝓝 M) := by
  sorry

end Coelestis.GeneralRelativity
