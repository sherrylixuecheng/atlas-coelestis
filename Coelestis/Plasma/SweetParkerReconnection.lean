import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# PL-67 · Sweet–Parker reconnection rate

Theory: in the Sweet–Parker model of steady resistive magnetic reconnection, plasma flows into a
current sheet of length `L` and thickness `δ` with speed `v_in` and leaves along the sheet with
speed `v_out`. Three scaling balances close the model:

* mass conservation across the sheet (incompressible): `v_in L = v_out δ`;
* the outflow is accelerated to the Alfvén speed: `v_out = v_A`;
* steady Ohm's law in the diffusion region (inflow advection balances resistive diffusion with
  magnetic diffusivity `η`): `v_in = η / δ`.

Setting and assumptions: all quantities are positive reals; the three balances above are
explicit hypotheses (`hMass`, `hOutflow`, `hOhm`). Nothing about the MHD equations is derived.
Version: the order-of-magnitude Sweet–Parker scaling taken as exact algebraic balances, with the
Lundquist number `S = L v_A / η`.
Result: `v_in / v_A = S^(-1/2)` and `δ / L = S^(-1/2)`.
Proof sketch: eliminating `v_out` and `v_in` gives `δ² = η L / v_A`, so
`(v_in / v_A)² = η / (L v_A) = S⁻¹`; take positive square roots.
Not covered: the derivation of the balances from resistive MHD, compressibility, pressure-driven
outflow corrections, Petschek or plasmoid-mediated fast reconnection.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

/-- The Lundquist number `S = L v_A / η` of a current sheet of length `L`, Alfvén speed `v_A`
and magnetic diffusivity `η`. -/
noncomputable def lundquistNumber (L vA η : ℝ) : ℝ := L * vA / η

/-- Sweet–Parker reconnection rate: from mass conservation `v_in L = v_out δ`, Alfvénic outflow
`v_out = v_A` and steady Ohm balance `v_in = η / δ`, the inflow Alfvén Mach number is
`v_in / v_A = S^(-1/2)` and the sheet aspect ratio is `δ / L = S^(-1/2)`. -/
theorem sweet_parker_rate {L δ vIn vOut vA η : ℝ} (hL : 0 < L) (hδ : 0 < δ) (hvA : 0 < vA)
    (hη : 0 < η) (hMass : vIn * L = vOut * δ) (hOutflow : vOut = vA) (hOhm : vIn = η / δ) :
    vIn / vA = lundquistNumber L vA η ^ (-(1 / 2 : ℝ)) ∧
      δ / L = lundquistNumber L vA η ^ (-(1 / 2 : ℝ)) := by
  rw [hOutflow] at hMass
  have hS : 0 < lundquistNumber L vA η := by unfold lundquistNumber; positivity
  -- `δ² = η L / v_A`
  have hδsq : δ * δ * vA = η * L := by
    rw [hOhm] at hMass
    field_simp at hMass
    linarith
  have hroot : lundquistNumber L vA η ^ (-(1 / 2 : ℝ)) = √((lundquistNumber L vA η)⁻¹) := by
    rw [Real.rpow_neg hS.le, Real.sqrt_inv, Real.sqrt_eq_rpow]
  rw [hroot]
  constructor
  · rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by rw [hOhm]; positivity)]
    unfold lundquistNumber
    rw [hOhm]
    field_simp
    nlinarith [hδsq]
  · rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    unfold lundquistNumber
    field_simp
    nlinarith [hδsq]

end Coelestis.Plasma
