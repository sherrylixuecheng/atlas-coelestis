import CoelestisStatements.ContinuumMechanics.KolmogorovTrace

/-!
# FL-15 · From the trace flux to the longitudinal four-fifths estimate

There are two transverse components in dimension three. For one component
B is the mixed third moment and P is the derivative of the transverse
second moment. The two isotropic incompressibility identities are inputs.
The factor 4/5 follows by integration; it is not assumed in the balance.
-/

set_option autoImplicit false
open Set
namespace Coelestis.ContinuumMechanics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ν G R : ℝ}

/-- Longitudinal and single-transverse data for the same separation.
Here D₂ denotes the derivative of the longitudinal second moment. -/
structure KHMIsotropy (A : KHMTrace H ν G R) where
  S₃ : ℝ → ℝ
  D₂ : ℝ → ℝ
  B : ℝ → ℝ
  P : ℝ → ℝ
  smooth₃ : ∀ s ∈ Icc 0 R, DifferentiableAt ℝ S₃ s
  smooth₂ : ∀ s ∈ Icc 0 R, DifferentiableAt ℝ D₂ s
  trace₃ : ∀ s ∈ Icc 0 R, A.T s = S₃ s + 2 * B s
  trace₂ : ∀ s ∈ Icc 0 R, A.D s = D₂ s + 2 * P s
  mixed : ∀ s ∈ Icc 0 R, 6 * B s = S₃ s + s * deriv S₃ s
  transverse : ∀ s ∈ Icc 0 R, 2 * P s = 3 * D₂ s + s * deriv D₂ s

/-- The isotropic tensor conversion, including the viscous term. -/
theorem khm_longitudinal_derivative {A : KHMTrace H ν G R} (I : KHMIsotropy A)
    {s : ℝ} (hs : s ∈ Icc 0 R) :
    HasDerivAt (fun r => r^4 * (I.S₃ r - 6 * ν * I.D₂ r))
      (3 * s^3 * (A.T s - 2 * ν * A.D s)) s := by
  sorry

/-- Forcing and viscous effects are kept separate. The forcing bound
shrinks linearly after dividing the third moment by separation. -/
theorem khm_four_fifths_error {A : KHMTrace H ν G R} (I : KHMIsotropy A)
    (U L : ℝ) (hu : ∀ s ∈ Icc 0 R, ‖A.u s‖ ≤ U)
    (hf : ∀ s ∈ Icc 0 R, ‖A.force s‖ ≤ L * s)
    {r : ℝ} (hr : r ∈ Ioc 0 R) :
    |(I.S₃ r - 6 * ν * I.D₂ r) / r + (4/5 : ℝ) * (ν * G)| ≤ U * L * r / 4 := by
  sorry

end Coelestis.ContinuumMechanics
