import Mathlib

/-!
# PS-20 · Gaussian Helfrich energy of an arclength surface of revolution

Revolve a unit-speed meridian (r(s), z(s)) about the vertical axis. In a
regular chart r>0, the first fundamental form has diagonal entries 1 and
r² and the second has entries r'z''−z'r'' and rz', with a consistent
choice of normal. The determinant ratio times area density is −r''.
Hence the Gaussian energy is a boundary term determined by the endpoint
radial slopes. Equal endpoint slopes give the periodic case and smooth
opposite pole slopes give the genus-zero value. This argument covers this
symmetric class of meridians. It uses the explicit fundamental form
coefficients and the supplied regularity and endpoint conditions.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Filter Set
open scoped Topology

/-- Determinant ratio of the meridian chart forms at a regular point. -/
noncomputable def helfrichRevolutionGaussian (r z : ℝ → ℝ) (s : ℝ) : ℝ :=
  ((deriv r s * deriv (deriv z) s - deriv z s * deriv (deriv r) s) *
    (r s * deriv z s)) / (r s) ^ 2

/-- The radius-weighted Gaussian curvature is the negative second radial derivative. -/
theorem helfrich_revolution_weighted_gaussian (r z : ℝ → ℝ) (s : ℝ)
    (hr : r s ≠ 0) (hr' : DifferentiableAt ℝ (deriv r) s)
    (hz' : DifferentiableAt ℝ (deriv z) s)
    (hUnit : ∀ᶠ t in 𝓝 s, deriv r t ^ 2 + deriv z t ^ 2 = 1) :
    helfrichRevolutionGaussian r z s * r s = -deriv (deriv r) s := by
  sorry

/-- The Gaussian term of the Helfrich functional is a radial-slope boundary term. -/
theorem helfrich_revolution_gaussian_energy (r z : ℝ → ℝ) (a b κbar : ℝ)
    (hab : a < b) (hr : ∀ s ∈ Ioo a b, 0 < r s)
    (hr' : Differentiable ℝ (deriv r)) (hz' : Differentiable ℝ (deriv z))
    (hCont : Continuous (deriv (deriv r)))
    (hUnit : ∀ s ∈ Ioo a b, deriv r s ^ 2 + deriv z s ^ 2 = 1) :
    (∫ s in a..b, (2 * Real.pi * κbar) * (helfrichRevolutionGaussian r z s * r s)) =
      (2 * Real.pi * κbar) * (deriv r a - deriv r b) := by
  sorry

/-- At two regular poles, outward and inward radial slopes give Gaussian energy 4πκ̄. -/
theorem helfrich_revolution_two_pole_energy (r z : ℝ → ℝ) (a b κbar : ℝ)
    (hab : a < b) (hr : ∀ s ∈ Ioo a b, 0 < r s)
    (hr' : Differentiable ℝ (deriv r)) (hz' : Differentiable ℝ (deriv z))
    (hCont : Continuous (deriv (deriv r)))
    (hUnit : ∀ s ∈ Ioo a b, deriv r s ^ 2 + deriv z s ^ 2 = 1)
    (hStart : deriv r a = 1) (hEnd : deriv r b = -1) :
    (∫ s in a..b, (2 * Real.pi * κbar) * (helfrichRevolutionGaussian r z s * r s)) =
      4 * Real.pi * κbar := by
  sorry

end Coelestis.SoftMatter
