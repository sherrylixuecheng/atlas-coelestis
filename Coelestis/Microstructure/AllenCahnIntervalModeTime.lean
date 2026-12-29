import Coelestis.Microstructure.AllenCahnIntervalDuhamel
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Coelestis.Microstructure.AllenCahnIntervalFrozenSource

import Batteries.Tactic.OpenPrivate

/-!
# MK-14 · Time equation for each forced heat mode

The scalar integrating factor writes a Fourier coefficient of the
causal heat response as an exponential times a primitive of the
weighted forcing. The fundamental theorem of calculus then gives its
exact time derivative on the closed nonnegative axis, interpreted
one-sidedly at the initial endpoint.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set
open scoped Topology Interval

namespace Coelestis.Microstructure

open private interval_fourier_continuous from Coelestis.Microstructure.AllenCahnIntervalFrozenSource

/-- A Duhamel mode solves its scalar forced heat equation, including the
right derivative at zero. -/
theorem allenCahn_interval_duhamel_mode_hasDerivWithinAt (ell t : ℝ) (ht : 0 ≤ t)
    (g : ℝ → AllenCahnIntervalL2) (hg : Continuous g) (k : ℤ) :
    let decay := ((k : ℝ) * Real.pi / ell) ^ 2
    let mode := fun s => allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g s) k
    HasDerivWithinAt mode
      (allenCahnIntervalFourier (g t) k - (decay : ℂ) * mode t) (Ici 0) t := by
  let decay := ((k : ℝ) * Real.pi / ell) ^ 2
  let c := fun s : ℝ => allenCahnIntervalFourier (g s) k
  let q := fun s : ℝ => (Real.exp (decay * s) : ℂ) * c s
  let p := fun s : ℝ => (Real.exp (-decay * s) : ℂ) * ∫ r in (0 : ℝ)..s, q r
  let mode := fun s : ℝ => allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g s) k
  have hc : Continuous c := (interval_fourier_continuous k).comp hg
  have hExp : Continuous (fun s : ℝ => Real.exp (decay * s)) := by fun_prop
  have hq : Continuous q := (Complex.continuous_ofReal.comp hExp).mul hc
  have hEq (s : ℝ) (hs : 0 ≤ s) : mode s = p s := by
    change allenCahnIntervalFourier (allenCahnIntervalDuhamel ell g s) k = _
    rw [allenCahn_interval_duhamel_mode ell s hs g hg k]
    change _ = (Real.exp (-decay * s) : ℂ) * ∫ r in (0 : ℝ)..s, q r
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    change (Real.exp (-decay * (s - r)) : ℂ) * c r =
      (Real.exp (-decay * s) : ℂ) * ((Real.exp (decay * r) : ℂ) * c r)
    rw [show -decay * (s - r) = -decay * s + decay * r by ring,
      Real.exp_add, Complex.ofReal_mul, mul_assoc]
  have hPrimitive : HasDerivAt (fun s : ℝ => ∫ r in (0 : ℝ)..s, q r) (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 t)
      hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt
  have hAffine : HasDerivAt (fun s : ℝ => -decay * s) (-decay) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-decay)
  have hNegExp : HasDerivAt (fun s : ℝ => (Real.exp (-decay * s) : ℂ))
      ((Real.exp (-decay * t) * -decay : ℝ) : ℂ) t :=
    hAffine.exp.ofReal_comp
  have hProduct := hNegExp.mul hPrimitive
  have hDerivative : HasDerivAt p (c t - (decay : ℂ) * mode t) t := by
    refine hProduct.congr_deriv ?_
    have hIdentity : (Real.exp (-decay * t) : ℂ) * (Real.exp (decay * t) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero,
        Complex.ofReal_one]
    rw [hEq t ht]
    dsimp only [q, p]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg]
    rw [← mul_assoc _ (Real.exp (decay * t) : ℂ) (c t), hIdentity, one_mul]
    ring
  change HasDerivWithinAt mode (c t - (decay : ℂ) * mode t) (Ici 0) t
  exact hDerivative.hasDerivWithinAt.congr_of_mem (fun s hs => hEq s hs) ht

end Coelestis.Microstructure
