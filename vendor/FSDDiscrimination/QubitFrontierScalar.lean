import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace BinaryTests.QuantumFrontier
 
theorem blockMass (c d r a b : ℝ)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (hdc : d ≤ c) (hc : c ≤ 1)
    (hnorm : c^2 + d^2 = 2*r^2) (hb : 0 ≤ b)
    (h1 : a + b ≤ 1) (h2 : 2*a + 2*r*b ≤ 1)
    (h3 : 3*a + b ≤ 1) (h4 : 4*a ≤ 1) :
    max (a+b*c) 0 + max (a+b*d) 0 + max (a-b*d) 0 +
      max (a-b*c) 0 ≤ 1 := by
  have hsum : c+d ≤ 2*r := by
    by_contra! hh
    have hs := mul_self_lt_mul_self (by linarith : 0 ≤ 2*r) hh
    nlinarith [sq_nonneg (c-d)]
  have hbc : b*c ≤ b := by
    simpa using mul_le_mul_of_nonneg_left hc hb
  have hbd : 0 ≤ b*d := mul_nonneg hb hd
  have hbdc : b*d ≤ b*c := mul_le_mul_of_nonneg_left hdc hb
  have hbsum : b*c+b*d ≤ 2*r*b := by
    nlinarith only [mul_le_mul_of_nonneg_left hsum hb]
  simp only [max_def]
  split_ifs <;> linarith

#print axioms blockMass
end BinaryTests.QuantumFrontier
