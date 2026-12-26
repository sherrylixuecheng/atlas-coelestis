import Physlib.QuantumMechanics.PoschlTeller.Scattering
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# Transmission amplitude of the integer Pöschl–Teller well (VR-10)

Theory: the scattering wave is `P_k(tanh κx) e^{ikx}`; its limiting coefficients on the right and
on the left are `P_k(1)` and `P_k(-1)`. Their quotient is the transmission amplitude.
Assumptions: integer depth `N`, `κ > 0`, real wavenumber `k`.
Results: `T(k) = ∏_{j=1}^{N} (k + i j κ)/(k - i j κ)` and `|T(k)| = 1`.
Proof sketch: use the two product formulas of physlib and multiply each factor by `i`.
Not covered: non-integer depth, the partial-wave normalization of a transfer matrix.
Catalogue id: VR-10. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false
namespace Coelestis.VibrationRotation

open QuantumMechanics Complex

/-- Ratio of the outgoing to the incoming plane-wave coefficient. -/
noncomputable def poschlTellerTransmission (Q : PoschlTeller) (k : ℝ) : ℂ :=
  (Q.polyScattering k Q.N).eval 1 / (Q.polyScattering k Q.N).eval (-1)

/-- Explicit transmission amplitude, with poles at `k = i j κ`. -/
theorem poschlTellerTransmission_eq_prod (Q : PoschlTeller) (k : ℝ) :
    poschlTellerTransmission Q k = ∏ j ∈ Finset.range Q.N,
      ((k : ℂ) + ((j : ℂ) + 1) * Q.κ * I) / ((k : ℂ) - ((j : ℂ) + 1) * Q.κ * I) := by
  unfold poschlTellerTransmission
  rw [Q.polyScattering_eval_one, Q.polyScattering_eval_neg_one, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hNum : (k : ℂ) + ((j : ℂ) + 1) * Q.κ * I = I * (((j : ℂ) + 1) * Q.κ - k * I) := by
    linear_combination (k : ℂ) * I_sq
  have hDen : (k : ℂ) - ((j : ℂ) + 1) * Q.κ * I = I * (-(((j : ℂ) + 1) * Q.κ) - k * I) := by
    linear_combination (k : ℂ) * I_sq
  rw [hNum, hDen, mul_div_mul_left _ _ I_ne_zero]

/-- The potential transmits with unit probability at every real wavenumber. -/
theorem norm_poschlTellerTransmission (Q : PoschlTeller) (k : ℝ) :
    ‖poschlTellerTransmission Q k‖ = 1 := by
  have hNe := Q.polyScattering_eval_neg_one_ne_zero k Q.N
  unfold poschlTellerTransmission
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hNe), Q.polyScattering_eval_one,
    Q.polyScattering_eval_neg_one, norm_prod, norm_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hNeg : (-(((j : ℂ) + 1) * Q.κ) - k * I) =
      -((starRingEnd ℂ) (((j : ℂ) + 1) * Q.κ - k * I)) := by
    simp only [map_sub, map_mul, map_add, map_natCast, map_one, conj_ofReal, conj_I]
    ring
  rw [hNeg, norm_neg, Complex.norm_conj]

end Coelestis.VibrationRotation
