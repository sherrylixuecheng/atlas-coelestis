import Mathlib

/-!
# From real-axis overlap to a uniform projector strip bound (BS-10)

A continuous horizontally periodic diagonal entry whose real part is
strictly positive at every real quasimomentum has a positive minimum
on a fundamental interval. Compactness extends a smaller lower bound
to a closed complex strip, and periodicity extends it across the whole
real direction. This supplies the fixed-column normalization hypothesis
for a periodic analytic projector. Existence of a globally overlapping
column and construction of the projector from a band gap remain separate.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set Metric

/-- A strictly positive real-axis overlap has a uniform positive bound on a smaller strip. -/
theorem wannier_overlap_uniform_strip (f : ℂ → ℂ) (T : ℝ) (hT : 0 < T)
    (hContinuous : Continuous f) (hPer : Function.Periodic f (T : ℂ))
    (hPos : ∀ x : ℝ, 0 < (f x).re) :
    ∃ a δ : ℝ, 0 < a ∧ 0 < δ ∧ ∀ z : ℂ, |z.im| ≤ a → δ ≤ (f z).re := by
  sorry

end Coelestis.SolidElectronic
