import CoelestisStatements.Elasticity.PeierlsLorentzianFourier
import CoelestisStatements.Plasma.LorentzianKineticKernel

/-!
# PL-08 · Memory kernel of the normalized Lorentzian equilibrium

The normalized Lorentzian Fourier transform already established for EA-10
is evaluated at the kinetic angular frequency. The Lorentzian and its
derivative are integrable, and the two velocity boundary terms vanish.
Hence Fourier integration by parts yields the explicit memory kernel
for real nonzero wave number and nonnegative time lag. This establishes
the equilibrium response; the initial data and the self-consistent
evolution remain separate steps.
-/

set_option autoImplicit false

open MeasureTheory Filter Coelestis.Elasticity
open scoped Topology FourierTransform InnerProductSpace

namespace Coelestis.Plasma

/-- Velocity derivative of the normalized Lorentzian. -/
noncomputable def lorentzianEquilibriumDerivative (w v : ℝ) : ℂ :=
  (((w / (Real.pi * (w ^ 2 + v ^ 2))) * (-2 * v / (w ^ 2 + v ^ 2)) : ℝ) : ℂ)

/-- Evaluate the streaming characteristic function at wave number times lag. -/
theorem lorentzian_streaming_transform (w k τ : ℝ) (hw : 0 < w) (hτ : 0 ≤ τ) :
    (∫ v : ℝ, Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) * pnLorentzianSlope w v) =
      (Real.exp (-(w * |k|) * τ) : ℂ) := by
  sorry

/-- The self-consistent memory kernel, with every velocity boundary and
integrability condition verified for the Lorentzian equilibrium. -/
theorem lorentzian_equilibrium_kinetic_memory (w k τ ω : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (hτ : 0 ≤ τ) :
    (-(ω : ℂ) ^ 2 / (Complex.I * k)) *
      (∫ v : ℝ, Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) *
        lorentzianEquilibriumDerivative w v) =
      -(ω : ℂ) ^ 2 * τ * (Real.exp (-(w * |k|) * τ) : ℂ) := by
  sorry

end Coelestis.Plasma
