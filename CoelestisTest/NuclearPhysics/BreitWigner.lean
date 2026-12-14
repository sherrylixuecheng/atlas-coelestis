import Coelestis.NuclearPhysics.BreitWigner

/-!
# Tests for NP-06 · Breit–Wigner resonance formula

1. **The hypotheses can hold together**: width `Γ = 2` is positive, and at `E = E_r` the phase
   `δ_r = π/2` satisfies `S = e^{2iδ_r}`, so `sin_sq_resonantPhase_eq_profile` applies.
2. **Known answer**: with `E_r = 0`, `Γ = 2`, the S-matrix element at `E = 1` is
   `(1 − i)/(1 + i) = −i`, and the profile there is `1/2` (half maximum at `E_r + Γ/2`).
3. **Known answer**: at `E = 3` the profile is `1/(9 + 1) = 1/10`, and the `l = 0`,
   `k = 1` cross section is `π · 4/10 = 2π/5`.
-/

namespace Coelestis.NuclearPhysics.Test

open Complex

/-- Test 1: `Γ > 0` and `S(E_r) = e^{2i·π/2}` hold together. -/
example : (0 : ℝ) < 2 ∧
    breitWignerS 0 0 0 2 = Complex.exp (2 * ((Real.pi / 2 : ℝ) : ℂ) * I) := by
  refine ⟨by norm_num, ?_⟩
  rw [breitWignerS_resonance 0 2 (by norm_num)]
  have : 2 * ((Real.pi / 2 : ℝ) : ℂ) * I = Real.pi * I := by push_cast; ring
  rw [this, Complex.exp_pi_mul_I]

/-- Consequently `sin² (π/2) = 1` equals the profile at resonance. -/
example : Real.sin (Real.pi / 2) ^ 2 = breitWignerProfile 0 0 2 := by
  rw [breitWignerProfile, Real.sin_pi_div_two]; norm_num

/-- Test 2: `S(1) = (1 − i)/(1 + i) = −i` for `E_r = 0`, `Γ = 2`. -/
example : breitWignerS 0 1 0 2 = -I := by
  have h : (1 : ℂ) + I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  simp only [breitWignerS, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    sub_zero, Complex.ofReal_one, Complex.ofReal_ofNat]
  norm_num
  rw [div_eq_iff h]
  ring_nf
  rw [Complex.I_sq]; ring

/-- The profile is `1/2` at `E = E_r + Γ/2`. -/
example : breitWignerProfile 1 0 2 = 1 / 2 := by
  norm_num [breitWignerProfile]

/-- Test 3: profile `1/10` at `E = 3`. -/
example : breitWignerProfile 3 0 2 = 1 / 10 := by
  norm_num [breitWignerProfile]

/-- The `l = 0`, `k = 1` cross section at `E = 3` is `2π/5`. -/
example : breitWignerCrossSection 0 1 3 0 2 = 2 * Real.pi / 5 := by
  rw [breitWignerCrossSection_eq 0 1 3 0 2 (by norm_num)]
  norm_num; ring

end Coelestis.NuclearPhysics.Test
