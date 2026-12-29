import CoelestisStatements.SpecialRelativity.VelocityAddition
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# QF-08 · From equal-time scalar two-point values to spacelike differences

In units with light speed one, translation invariance has already reduced
a scalar two-point kernel to a function of the separation. Covariance
under the standard longitudinal boosts is supplied for every direction.
For a spacelike separation `(t,x)`, the boost of speed `t/‖x‖` along
`x/‖x‖` puts it at equal time and keeps its spatial separation nonzero.
Thus off-diagonal equal-time agreement gives agreement at every spacelike
separation and under integration against tests supported there.

This pointwise version leaves the passage from operator-valued
distributions to kernels, analytic continuation to other separations
and the Jost–Schroer theorem open. For the role of spacelike values in
Haag's theorem, see Greenberg, Phys. Rev. 115, 706 (1959), section 2,
DOI 10.1103/PhysRev.115.706.
-/

set_option autoImplicit false

open Matrix MeasureTheory
open Coelestis.SpecialRelativity
open LorentzGroup

namespace Coelestis.QuantumFieldTheory

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- Scalar invariance under boosts along each unit spatial direction. -/
def HaagLongitudinalBoostInvariant (W : ℝ × S → ℂ) : Prop :=
  ∀ (n : S), ‖n‖ = 1 → ∀ (β : ℝ), |β| < 1 → ∀ (t r : ℝ),
    let z := boostMatrix β *ᵥ ![t, r]
    W (t, r • n) = W (z 0, z 1 • n)

theorem haag_spacelike_two_point_from_equal_time (W₁ W₂ : ℝ × S → ℂ)
    (h₁ : HaagLongitudinalBoostInvariant W₁) (h₂ : HaagLongitudinalBoostInvariant W₂)
    (hequal : ∀ x : S, x ≠ 0 → W₁ (0, x) = W₂ (0, x))
    (t : ℝ) (x : S) (hspace : |t| < ‖x‖) :
    W₁ (t, x) = W₂ (t, x) := by
  sorry

theorem haag_spacelike_two_point_pairing [MeasurableSpace S] (μ : Measure (ℝ × S))
    (W₁ W₂ f : ℝ × S → ℂ)
    (h₁ : HaagLongitudinalBoostInvariant W₁) (h₂ : HaagLongitudinalBoostInvariant W₂)
    (hequal : ∀ x : S, x ≠ 0 → W₁ (0, x) = W₂ (0, x))
    (hSupport : ∀ z, f z ≠ 0 → |z.1| < ‖z.2‖) :
    (∫ z, f z * W₁ z ∂μ) = ∫ z, f z * W₂ z ∂μ := by
  sorry

end Coelestis.QuantumFieldTheory
