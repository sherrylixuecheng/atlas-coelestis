import Coelestis.Plasma.ChildLangmuir
import Stoodfast.Fields.Electromagnetism.Emission

/-!
# Tests for PL-01 · Child–Langmuir space-charge-limited current

1. **Known answer**: with `ε₀ = 9`, `e = 2`, `m = 4`, `V = d = 1`, the current
   `(4·9/9) √(4/4) · 1 / 1 = 4`; and `V (x/d)^{4/3}` at `V = 16`, `d = 8`, `x = 1` is `1`.
2. **Known answer (scaling)**: quadrupling the voltage and doubling the gap multiplies the
   current by `4^{3/2} / 2² = 2`.
3. **The hypotheses can hold together**: with all constants `1` and `J` the Child–Langmuir
   current, the power-law profile satisfies every hypothesis of `space_charge_unique`
   (continuity, differentiability, positivity, the space-charge equation, `φ(0) = 0`, zero
   cathode field and `φ(d) = V`).
4. **Consequence**: for any other current there is no such solution.
5. **Cross-check with Stoodfast**: `clCurrent` is the `U₀ → 0⁺` limit of Stoodfast's
   Child–Langmuir current with emission energy `U₀` (`childLangmuir_zero`).
-/

namespace Coelestis.Plasma.Test

open Coelestis.Plasma Set Filter Topology

/-- Test 1a: `clCurrent 9 2 4 1 1 = 4`. -/
example : clCurrent 9 2 4 1 1 = 4 := by norm_num [clCurrent]

/-- Test 1b: `16 · (1/8)^{4/3} = 1`. -/
example : clProfile 16 8 1 = 1 := by
  unfold clProfile
  rw [show (1 : ℝ) / 8 = (1 / 2) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- `4^{3/2} = 8`. -/
private theorem four_rpow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
  rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Test 2: `J(4V, 2d) = 2 J(V, d)`. -/
example (ε₀ e m V d : ℝ) (hV : 0 ≤ V) :
    clCurrent ε₀ e m (4 * V) (2 * d) = 2 * clCurrent ε₀ e m V d := by
  rw [clCurrent_scaling ε₀ e m hV (by norm_num), four_rpow]
  norm_num

/-- The witness current with all constants `1`. -/
private noncomputable def J₁ : ℝ := clCurrent 1 1 1 1 1

/-- Test 3: the power law with unit constants satisfies all hypotheses of the uniqueness
theorem. -/
private theorem witness :
    ContinuousOn (clProfile 1 1) (Icc 0 1) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (clProfile 1 1) x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv (clProfile 1 1)) x) ∧
    (∀ x ∈ Ioc (0 : ℝ) 1, 0 < clProfile 1 1 x) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1, SpaceChargeEq 1 1 1 J₁ (clProfile 1 1) x) ∧
    clProfile 1 1 0 = 0 ∧
    Tendsto (deriv (clProfile 1 1)) (𝓝[>] 0) (𝓝 0) ∧
    clProfile 1 1 1 = 1 := by
  have hb := clProfile_boundary (V := 1) (d := 1) one_pos
  refine ⟨fun x _ => (hasDerivAt_clProfile 1 1 x).continuousAt.continuousWithinAt,
    fun x _ => (hasDerivAt_clProfile 1 1 x).differentiableAt, ?_, ?_, ?_, hb.1, ?_, hb.2.2⟩
  · intro x hx
    rw [deriv_clProfile]
    have h := ((hasDerivAt_id x).div_const 1).rpow_const (p := (1 / 3 : ℝ))
      (Or.inl (by simp only [id, div_one]; exact hx.1.ne'))
    exact ((h.const_mul (1 * (4 / 3))).div_const 1).differentiableAt
  · intro x hx
    unfold clProfile
    exact mul_pos one_pos (Real.rpow_pos_of_pos (by simpa using hx.1) _)
  · intro x hx
    exact (clProfile_solves_iff one_pos one_pos one_pos one_pos one_pos J₁).2 rfl x
      ⟨hx.1, hx.2.le⟩
  · rw [deriv_clProfile]
    have hc : Continuous fun x : ℝ => 1 * (4 / 3) * (x / 1) ^ (1 / 3 : ℝ) / 1 :=
      ((continuous_const.mul ((Real.continuous_rpow_const (by norm_num)).comp
        (continuous_id.div_const 1))).div_const 1)
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h

/-- Test 4: with any current other than the Child–Langmuir one there is no space-charge-limited
solution. -/
example (J : ℝ) (hJ : J ≠ J₁) (φ : ℝ → ℝ)
    (hCont : ContinuousOn φ (Icc 0 1))
    (hDiff : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ φ x)
    (hDiff2 : ∀ x ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (deriv φ) x)
    (hPos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < φ x)
    (hEq : ∀ x ∈ Ioo (0 : ℝ) 1, SpaceChargeEq 1 1 1 J φ x)
    (hCathode : φ 0 = 0) (hField : Tendsto (deriv φ) (𝓝[>] 0) (𝓝 0)) (hAnode : φ 1 = 1) :
    False :=
  hJ (space_charge_unique one_pos one_pos one_pos one_pos one_pos φ hCont hDiff hDiff2 hPos hEq
    hCathode hField hAnode).1

/-- Test 5: agreement with Stoodfast's zero-emission-velocity limit. -/
example (ε₀ e m d V : ℝ) (hV : 0 ≤ V) :
    Tendsto (fun U₀ => Stoodfast.Fields.EM.Emission.childLangmuir ε₀ e m V U₀ d) (𝓝[>] 0)
      (𝓝 (clCurrent ε₀ e m V d)) :=
  Stoodfast.Fields.EM.Emission.childLangmuir_zero ε₀ e m d hV

end Coelestis.Plasma.Test
