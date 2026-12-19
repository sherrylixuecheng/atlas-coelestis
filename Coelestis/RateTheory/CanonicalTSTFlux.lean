import Stoodfast.Chemistry.TransitionState
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# RT-15 · Canonical one-way dividing-surface flux

Take a separable classical reaction coordinate, a canonical reactant ensemble,
a finite positive reactant partition factor and a transverse equilibrium factor
`Qts` including the potential at the surface. In the forward direction use
the kinetic-energy variable `E = p²/(2m)`, for which the phase-space flux measure
is `dE/h` since `dE = (p/m) dp`. This makes the crossing flux over population
an integral on positive energies. Under unit transmission and the equilibrium
partition-ratio relation, it evaluates to the Eyring rate. Dynamics,
recrossing bounds, and the partition-ratio model are outside the result.
-/
namespace Coelestis.RateTheory

open MeasureTheory

/-- Canonical positive-momentum flux over population in the kinetic-energy variable. -/
noncomputable def canonicalTSTFlux (β h Qts QR : ℝ) : ℝ :=
  (1 / h) * (Qts / QR) * ∫ E : ℝ in Set.Ioi 0, Real.exp (-β * E)

/-- The positive kinetic-energy integral produces the thermal frequency. -/
theorem canonicalTSTFlux_eq {β h : ℝ} (hβ : 0 < β) (Qts QR : ℝ) :
    canonicalTSTFlux β h Qts QR = (1 / (β * h)) * (Qts / QR) := by
  unfold canonicalTSTFlux
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hβ)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  calc
    _ = (1 / β * (1 / h)) * (Qts / QR) := by ring
    _ = _ := by rw [one_div_mul_one_div]

/-- For a quasi-equilibrium activation partition ratio and all forward
crossings reactive, the flux over population has the Eyring form. -/
theorem canonicalTSTFlux_eq_eyringRate {kB T h R dH dS Qts QR : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hh : 0 < h) (_hR : 0 < R) (_hQR : 0 < QR)
    (hRatio : Qts / QR = Real.exp (-(dH - T * dS) / (R * T))) :
    canonicalTSTFlux (1 / (kB * T)) h Qts QR =
      Stoodfast.Chemistry.eyringRate kB h R T dH dS := by
  rw [canonicalTSTFlux_eq (one_div_pos.mpr (mul_pos hkB hT)), hRatio]
  unfold Stoodfast.Chemistry.eyringRate
  field_simp

end Coelestis.RateTheory
