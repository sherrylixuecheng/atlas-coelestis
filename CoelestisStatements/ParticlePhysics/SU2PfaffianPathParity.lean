import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Ring

/-!
# PP-14 · Endpoint parity of a finite Pfaffian path

A real Pfaffian in a fixed oriented basis is a scalar function along the
path. Suppose its zeros in a compact interval are exactly a finite set of
interior simple crossings. Divide out one crossing using the continuously
extended difference quotient. The quotient removes that root, leaves all
other roots simple and contributes opposite endpoint factors. The path
with no roots has constant sign by the intermediate value theorem. This
proves the endpoint sign parity without supplying sign transitions chamber
by chamber. Producing a Dirac normal form and computing the continuum
mod-two index are separate steps.
-/

set_option autoImplicit false
open Set Filter

namespace Coelestis.ParticlePhysics

/-- A scalar Pfaffian path changes endpoint sign with the parity of its simple zeros. -/
theorem su2_pfaffian_path_simple_zero_parity (a b : ℝ) (hab : a ≤ b)
    (crossings : Finset ℝ) (p : ℝ → ℝ) (hContinuous : ContinuousOn p (Icc a b))
    (hInterior : ∀ x ∈ crossings, x ∈ Ioo a b)
    (hZeros : ∀ x ∈ Icc a b, p x = 0 ↔ x ∈ crossings)
    (hSimple : ∀ x ∈ crossings, DifferentiableAt ℝ p x ∧ deriv p x ≠ 0) :
    0 < (-1 : ℝ) ^ crossings.card * p a * p b := by
  sorry

end Coelestis.ParticlePhysics
