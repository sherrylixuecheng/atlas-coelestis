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
Catalogue id: VR-10. Proof by GPT-6.2 Sol medium.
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
  rw [poschlTellerTransmission, Q.polyScattering_eval_one, Q.polyScattering_eval_neg_one,
    ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro j _
  let b : ℂ := ((j : ℂ) + 1) * Q.κ
  change (b - k * I) / (-b - k * I) = (k + b * I) / (k - b * I)
  have hPlus : (b - k * I) * I = k + b * I := by
    rw [sub_mul, mul_assoc (k : ℂ) I I, I_mul_I]
    ring
  have hMinus : (-b - k * I) * I = k - b * I := by
    rw [sub_mul, mul_assoc (k : ℂ) I I, I_mul_I]
    ring
  rw [← hPlus, ← hMinus, mul_div_mul_right _ _ I_ne_zero]

/-- The potential transmits with unit probability at every real wavenumber. -/
theorem norm_poschlTellerTransmission (Q : PoschlTeller) (k : ℝ) :
    ‖poschlTellerTransmission Q k‖ = 1 := by
  rw [poschlTellerTransmission_eq_prod, norm_prod]
  apply Finset.prod_eq_one
  intro j _
  let b : ℝ := ((j : ℝ) + 1) * Q.κ
  have hCast : (((j : ℂ) + 1) * Q.κ) = (b : ℂ) := by simp [b]
  rw [hCast, norm_div]
  have hConj : starRingEnd ℂ ((k : ℂ) - (b : ℂ) * I) = (k : ℂ) + (b : ℂ) * I := by
    simp [sub_eq_add_neg, mul_neg]
  have hNonzero : (k : ℂ) - (b : ℂ) * I ≠ 0 := by
    intro h
    have hi := congrArg Complex.im h
    simp at hi
    have hb : 0 < b := mul_pos (by positivity) Q.κ_pos
    linarith
  rw [← hConj, norm_conj, div_self (norm_ne_zero_iff.mpr hNonzero)]

end Coelestis.VibrationRotation
