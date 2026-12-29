import CoelestisStatements.QuantumFieldTheory.ScalarPropagatorJump
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# QF-01 · Massless Pauli–Jordan kernel from Abel-regulated momenta

In three spatial dimensions, use the real kernel with time factor
sin(|k|t)/|k| in the Fourier convention d³k/(2π)³. After choosing the polar
axis along the spatial separation and integrating its azimuth, the remaining
momentum coordinates are magnitude k > 0 and polar cosine u in [−1,1].
The factor exp(−εk) regularizes the momentum integral for ε > 0.

The polar integral and the damped cosine transform yield two opposite
Cauchy kernels centered at the light-cone times ±r. The weak limit at fixed
spatial radius r > 0 is (δᵣ−δ₋ᵣ)/(4πr). The radius-integrated theorem uses
separable radial and temporal tests with the three-dimensional factor
4πr² and gives their pairing with the same limit. Construction of the
unbounded quantum field and its operator commutator is separate.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction

namespace Coelestis.QuantumFieldTheory

/-- The real massless scalar kernel in reduced spherical momentum coordinates. -/
noncomputable def masslessPauliJordanAbel (ε r t : ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) * ∫ k in Ioi (0 : ℝ),
    Real.exp (-ε * k) * k * Real.sin (k * t) *
      (∫ u in (-1 : ℝ)..1, Real.cos (k * r * u))

/-- The regulated kernel is a difference of two Cauchy profiles. -/
theorem massless_pauli_jordan_abel_eq (ε r t : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    masslessPauliJordanAbel ε r t =
      (ε / ((t - r) ^ 2 + ε ^ 2) - ε / ((t + r) ^ 2 + ε ^ 2)) /
        (4 * Real.pi ^ 2 * r) := by
  sorry

/-- At each positive radius, the time pairing converges to signed evaluation
on the two light-cone times. -/
theorem massless_pauli_jordan_time_limit (r : ℝ) (hr : 0 < r) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun ε => ∫ t : ℝ, masslessPauliJordanAbel ε r t * g t) (𝓝[>] 0)
      (𝓝 ((g r - g (-r)) / (4 * Real.pi * r))) := by
  sorry

/-- After radial integration with the spatial volume factor, the weak limit
on separated radial and temporal tests is the light-cone pairing. -/
theorem massless_pauli_jordan_radial_limit (φ : ℝ → ℝ) (hφ : Measurable φ)
    (hInt : IntegrableOn (fun r : ℝ => r * φ r) (Ioi 0)) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun ε => ∫ r in Ioi (0 : ℝ),
      (4 * Real.pi * r ^ 2 * φ r) * (∫ t : ℝ, masslessPauliJordanAbel ε r t * g t))
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), r * φ r * (g r - g (-r)))) := by
  sorry

end Coelestis.QuantumFieldTheory
