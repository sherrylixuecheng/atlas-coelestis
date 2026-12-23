import Mathlib

/-!
# Kinetic Fourier integration by parts for the Lorentzian memory (PL-08)

In one spatial Fourier mode, free streaming contributes exp(−i k τ v).
Velocity integration by parts turns the equilibrium derivative response
into i k τ times the characteristic transform of the equilibrium. The
electric-field Poisson factor cancels i k. For a supplied exponential
Lorentzian transform this derives the linear-exponential memory kernel.
The transform evaluation and the derivation of the linearized initial-value
Duhamel formula remain separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter intervalIntegral
open scoped Topology

/-- Fourier transform of a velocity derivative by improper integration by parts. -/
theorem lorentzian_velocity_derivative_transform (f df : ℝ → ℂ) (q : ℂ)
    (hDeriv : ∀ v, HasDerivAt f (df v) v)
    (hInt : Integrable (fun v : ℝ => Complex.exp (q * (v : ℂ)) * f v))
    (hdInt : Integrable (fun v : ℝ => Complex.exp (q * (v : ℂ)) * df v))
    (hPos : Tendsto (fun v : ℝ => Complex.exp (q * (v : ℂ)) * f v) atTop (𝓝 0))
    (hNeg : Tendsto (fun v : ℝ => Complex.exp (q * (v : ℂ)) * f v) atBot (𝓝 0)) :
    (∫ v : ℝ, Complex.exp (q * (v : ℂ)) * df v) =
      -q * (∫ v : ℝ, Complex.exp (q * (v : ℂ)) * f v) := by
  sorry

/-- An exponential equilibrium transform gives the Lorentzian response kernel. -/
theorem lorentzian_kinetic_memory (f df : ℝ → ℂ) (k τ a ω : ℝ) (hk : k ≠ 0)
    (hDeriv : ∀ v, HasDerivAt f (df v) v)
    (hInt : Integrable (fun v : ℝ => Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) * f v))
    (hdInt : Integrable (fun v : ℝ => Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) * df v))
    (hPos : Tendsto (fun v : ℝ => Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) * f v) atTop (𝓝 0))
    (hNeg : Tendsto (fun v : ℝ => Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) * f v) atBot (𝓝 0))
    (hLorentzian : (∫ v : ℝ, Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) * f v) =
      (Real.exp (-a * τ) : ℂ)) :
    (-(ω : ℂ) ^ 2 / (Complex.I * k)) *
        (∫ v : ℝ, Complex.exp (-(Complex.I * k * τ) * (v : ℂ)) * df v) =
      -(ω : ℂ) ^ 2 * τ * (Real.exp (-a * τ) : ℂ) := by
  sorry

end Coelestis.Plasma
