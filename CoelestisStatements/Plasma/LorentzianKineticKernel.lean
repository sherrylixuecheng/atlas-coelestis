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
  let W (v : ℝ) := Complex.exp (q * (v : ℂ))
  let g (v : ℝ) := q * (W v * f v) + W v * df v
  have hg : Integrable g := (hInt.const_mul q).add hdInt
  have hd (v : ℝ) : HasDerivAt (fun y => W y * f y) (g v) v := by
    have hArg : HasDerivAt (fun y : ℝ => q * (y : ℂ)) q v := by
      simpa using ((hasDerivAt_id v).ofReal_comp.const_mul q)
    apply (hArg.cexp.mul (hDeriv v)).congr_deriv
    simp only [W, g]
    ring
  have hFTC (R : ℝ) : (∫ v in (-R)..R, g v) = W R * f R - W (-R) * f (-R) :=
    integral_eq_sub_of_hasDerivAt (fun v _ => hd v) hg.intervalIntegrable
  have hB : Tendsto (fun R : ℝ => W R * f R - W (-R) * f (-R)) atTop (𝓝 0) := by
    simpa only [W, Function.comp_def, sub_zero] using hPos.sub (hNeg.comp tendsto_neg_atTop_atBot)
  have hI := intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id
  have hI₀ : Tendsto (fun R : ℝ => ∫ v in (-R)..R, g v) atTop (𝓝 0) := by
    simpa only [hFTC] using hB
  have hZero := tendsto_nhds_unique hI hI₀
  change (∫ v, q * (W v * f v) + W v * df v) = 0 at hZero
  rw [MeasureTheory.integral_add (hInt.const_mul q) hdInt,
    MeasureTheory.integral_const_mul] at hZero
  change (∫ v, W v * df v) = -q * (∫ v, W v * f v)
  linear_combination hZero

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
  rw [lorentzian_velocity_derivative_transform f df _ hDeriv hInt hdInt hPos hNeg, hLorentzian]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  field_simp [Complex.I_ne_zero, hkC] <;> ring

end Coelestis.Plasma
