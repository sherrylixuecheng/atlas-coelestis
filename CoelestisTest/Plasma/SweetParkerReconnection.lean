import Coelestis.Plasma.SweetParkerReconnection

/-!
# Tests for the Sweet–Parker reconnection rate

* Known answer: `L = 4`, `v_A = 1`, `η = 1/4` give Lundquist number `S = 16`.
* Non-vacuity: the sheet `L = 4`, `δ = 1`, `v_in = 1/4`, `v_out = v_A = 1`, `η = 1/4` meets all
  three balances, so the theorem yields `v_in / v_A = 16^(-1/2) = 1/4`.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

example : lundquistNumber 4 1 (1 / 4) = 16 := by
  unfold lundquistNumber; norm_num

/-- Non-vacuity witness: all hypotheses hold together for a concrete sheet. -/
example : (1 / 4 : ℝ) / 1 = lundquistNumber 4 1 (1 / 4) ^ (-(1 / 2 : ℝ)) ∧
    (1 : ℝ) / 4 = lundquistNumber 4 1 (1 / 4) ^ (-(1 / 2 : ℝ)) :=
  sweet_parker_rate (L := 4) (δ := 1) (vIn := 1 / 4) (vOut := 1) (vA := 1) (η := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num)

/-- Known answer from the theorem: `16^(-1/2) = 1/4`. -/
example : lundquistNumber 4 1 (1 / 4) ^ (-(1 / 2 : ℝ)) = 1 / 4 := by
  have h := (sweet_parker_rate (L := 4) (δ := 1) (vIn := 1 / 4) (vOut := 1) (vA := 1)
    (η := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl
    (by norm_num)).1
  rw [← h]; norm_num

end Coelestis.Plasma
