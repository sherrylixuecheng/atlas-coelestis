import Mathlib

/-!
# FL-20 · Longitudinal and transverse geometry for two horizontal coordinates

At a nonzero horizontal wavevector, the three-dimensional divergence constraint
leaves two velocity polarizations. The unit longitudinal polarization couples
to buoyancy, and the purely horizontal transverse polarization is perpendicular
to it. Every compatible complex Fourier velocity coefficient decomposes in
these two real polarizations. This decomposition specifies the kinetic amplitude
and the transverse component directly from physical initial velocity.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

/-- Longitudinal unit polarization, with horizontal wavevector `(x,y)` and
signed vertical wavenumber `z`. -/
noncomputable def rayleighLongitudinalPolarization (x y z : ℝ) : ℝ × ℝ × ℝ :=
  let k := Real.sqrt (x ^ 2 + y ^ 2)
  let d := Real.sqrt (k ^ 2 + z ^ 2)
  (-(z * x) / (k * d), -(z * y) / (k * d), k / d)

/-- Transverse unit polarization in the horizontal plane. -/
noncomputable def rayleighTransversePolarization (x y : ℝ) : ℝ × ℝ × ℝ :=
  let k := Real.sqrt (x ^ 2 + y ^ 2)
  (-y / k, x / k, 0)

/-- The two polarizations are solenoidal and orthonormal. The component of
vertical buoyancy perpendicular to the wavevector is purely longitudinal. -/
theorem rayleigh_benard_solenoidal_polarizations (x y z : ℝ) (hξ : 0 < x ^ 2 + y ^ 2) :
    let k := Real.sqrt (x ^ 2 + y ^ 2)
    let q := k ^ 2 + z ^ 2
    let s := k / Real.sqrt q
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    x * l.1 + y * l.2.1 + z * l.2.2 = 0 ∧
    x * r.1 + y * r.2.1 + z * r.2.2 = 0 ∧
    l.1 ^ 2 + l.2.1 ^ 2 + l.2.2 ^ 2 = 1 ∧
    r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2 = 1 ∧
    l.1 * r.1 + l.2.1 * r.2.1 + l.2.2 * r.2.2 = 0 ∧
    s * l.1 = -(z * x / q) ∧ s * l.2.1 = -(z * y / q) ∧
    s * l.2.2 = 1 - z ^ 2 / q := by
  sorry

/-- Horizontal divergence and vertical velocity constrain a complex Fourier
coefficient to the two physical polarizations. -/
theorem rayleigh_benard_solenoidal_coefficient_decomposition (x y z : ℝ)
    (hξ : 0 < x ^ 2 + y ^ 2) (u v w : ℂ)
    (hDiv : (x : ℂ) * u + (y : ℂ) * v + (z : ℂ) * w = 0) :
    let l := rayleighLongitudinalPolarization x y z
    let r := rayleighTransversePolarization x y
    let A := (l.1 : ℂ) * u + (l.2.1 : ℂ) * v + (l.2.2 : ℂ) * w
    let B := (r.1 : ℂ) * u + (r.2.1 : ℂ) * v
    u = (l.1 : ℂ) * A + (r.1 : ℂ) * B ∧
    v = (l.2.1 : ℂ) * A + (r.2.1 : ℂ) * B ∧
    w = (l.2.2 : ℂ) * A := by
  sorry

end Coelestis.ContinuumMechanics
