import QM.Finite.Topology.SSH
import Mathlib.Tactic

/-!
# Vanishing overlap on a two-point SSH grid (CD-15)

Use the occupied SSH frame of `QM.Finite.ssh_berryPhase` on `ZMod 2`, with intracell hopping
`1` and intercell hopping `2`. The two Bloch hoppings are `3` and `-1`, so the normalized
lower-band vectors are orthogonal. The cyclic overlap product therefore vanishes.

This witnesses the need for the nonvanishing-link hypothesis in the finite-grid theorem.
At zero product the library's total argument function gives zero, while the phase of the
overlap product is undefined. The continuum Zak holonomy is outside this statement.

Catalogue id: CD-15. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter

open Matrix QM.Finite ComplexConjugate

/-- The first link of the two-point SSH occupied frame is zero. -/
theorem ssh_twoPoint_overlap_zero :
    overlapLink (sshFrame 1 2 : ZMod 2 → _) 1 0 = 0 := by
  have hChar : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
    change ZMod.stdAddChar ((1 : ℕ) : ZMod 2) = -1
    rw [ZMod.stdAddChar_apply, ZMod.toCircle_natCast, ← Complex.exp_pi_mul_I]
    congr 1 <;> ring
  have hHopZero : sshHopping 1 2 (0 : ZMod 2) = 3 := by
    norm_num [sshHopping]
  have hHopOne : sshHopping 1 2 (1 : ZMod 2) = -1 := by
    norm_num [sshHopping, hChar]
  let phase (k : ZMod 2) : ℂ := sshHopping 1 2 k / ‖sshHopping 1 2 k‖
  have hPhaseZero : phase 0 = 1 := by
    change sshHopping 1 2 (0 : ZMod 2) / ‖sshHopping 1 2 (0 : ZMod 2)‖ = 1
    rw [hHopZero, Complex.norm_ofNat] <;> norm_num
  have hPhaseOne : phase 1 = -1 := by
    change sshHopping 1 2 (1 : ZMod 2) / ‖sshHopping 1 2 (1 : ZMod 2)‖ = -1
    rw [hHopOne, norm_neg, norm_one] <;> simp
  let a : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  unfold overlapLink
  rw [zero_add, Matrix.det_unique, Matrix.mul_apply, Fin.sum_univ_two]
  change conj a * a + conj (-(a * phase 0)) * -(a * phase 1) = 0
  simp [hPhaseZero, hPhaseOne]

/-- The total argument at the zero overlap product does not give the intercell-branch value. -/
theorem ssh_twoPoint_discreteBerryPhase_ne_pi :
    (discreteBerryPhase (sshFrame 1 2 : ZMod 2 → _) : Real.Angle) ≠
      (Real.pi : Real.Angle) := by
  have hProduct : berryOverlapProduct (sshFrame 1 2 : ZMod 2 → _) = 0 := by
    unfold berryOverlapProduct
    exact Finset.prod_eq_zero (Finset.mem_univ 0) ssh_twoPoint_overlap_zero
  simpa only [discreteBerryPhase, hProduct, Complex.arg_zero, neg_zero, Real.Angle.coe_zero]
    using Ne.symm Real.Angle.pi_ne_zero

end Coelestis.CondensedMatter
