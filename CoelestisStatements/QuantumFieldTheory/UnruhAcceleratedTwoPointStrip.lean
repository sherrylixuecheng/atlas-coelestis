import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# QF-24 · Analytic strip for the uniformly accelerated two-point function

For the four-dimensional free massless scalar the usual inverse-interval
kernel restricted to the uniformly accelerated orbit has the rapidity
dependence exp(z)/(exp(z)-1)^2. Its denominator is nonzero in the open
strip between imaginary rapidities zero and minus two pi. The regularized
values near the two edges at a nonzero regulator exchange the ordering.
These identities give the proper-time inverse temperature 2π/a for this
kernel. The distributional boundary values, Wightman construction and
extension to the full wedge algebra are outside the statement.
-/

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- The dimensionless part of the accelerated scalar two-point kernel. -/
noncomputable def unruhRapidityKernel (z : ℂ) : ℂ :=
  Complex.exp z / (Complex.exp z - 1)^2

/-- The inverse-interval expression pulls back to the accelerated kernel.
The differences of the null coordinates are (1-exp(-z))/a and
(exp(z)-1)/a, where z is the complex proper-time separation times a. -/
theorem unruh_accelerated_inverse_interval (a : ℝ) (ha : a ≠ 0) (z : ℂ)
    (hz : Complex.exp z ≠ 1) :
    -1 / ((4 * (Real.pi : ℂ)^2) *
        ((1 - Complex.exp (-z)) / (a : ℂ)) * ((Complex.exp z - 1) / (a : ℂ))) =
      -((a : ℂ)^2 / (4 * (Real.pi : ℂ)^2)) * unruhRapidityKernel z := by
  sorry

/-- All poles are excluded from the open lower thermal strip. -/
theorem unruh_rapidity_exp_ne_one (z : ℂ) (hLower : -2 * Real.pi < z.im)
    (hUpper : z.im < 0) : Complex.exp z ≠ 1 := by
  sorry

set_option maxHeartbeats 600000 in
/-- Holomorphy on the strip corresponding to the proper-time depth 2π/a. -/
theorem unruh_accelerated_strip (a : ℝ) (ha : 0 < a) :
    DifferentiableOn ℂ (fun z : ℂ => unruhRapidityKernel ((a : ℂ) * z))
      {z : ℂ | -(2 * Real.pi / a) < z.im ∧ z.im < 0} := by
  sorry

/-- The two edge regulators exchange the rapidity ordering exactly. -/
theorem unruh_rapidity_reversed_edge (z : ℂ) (hz : Complex.exp z ≠ 1) :
    unruhRapidityKernel (z - 2 * (Real.pi : ℂ) * Complex.I) =
      unruhRapidityKernel (-z) := by
  sorry

/-- At regulator depth ε, exchanging the two arguments is the same as
evaluating at strip depth 2π−ε with the unreversed real time. -/
theorem unruh_accelerated_reversed_regulator (u ε : ℝ) (hε : 0 < ε)
    (hDepth : ε < 2 * Real.pi) :
    unruhRapidityKernel ((u : ℂ) - (2 * (Real.pi : ℂ) - ε) * Complex.I) =
      unruhRapidityKernel (-(u : ℂ) - (ε : ℂ) * Complex.I) := by
  sorry

end Coelestis.QuantumFieldTheory
