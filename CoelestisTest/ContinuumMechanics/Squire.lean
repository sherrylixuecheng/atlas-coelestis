import Coelestis.ContinuumMechanics.Squire

/-!
# Tests for FL-13 · Squire's theorem

1. **Known answer for the Squire map**: for `(α, β, Re) = (3, 4, 1000)` Squire's wavenumber is
   `α̃ = 5` and the 2D Reynolds number is `R̃e = 3 · 1000 / 5 = 600 ≤ 1000`. FL-13.1 then says the
   Orr–Sommerfeld equation for `(3, 4, 1000)` is the equation for `(5, 0, 600)`.
2. **The hypotheses of FL-13.4 can hold together**: `U ≡ 0`, `α = 1`, `β = 0`, `Re = 1`, `c = 0`
   (neutral) and the nonzero `C⁴` amplitude `φ(y) = y² + y⁴/6` form a mode of the eigenvalue problem
   in the *degenerate* channel `a = b = 0`: `φ(0) = φ'(0) = 0`, and at `y = 0` both sides of the
   Orr–Sommerfeld equation vanish (`φ'''' − 2k²φ'' + k⁴φ = 4 − 4 + 0`). A nondegenerate channel
   `a < b` would need a numerically computed eigenvalue (e.g. on the neutral curve of plane Poiseuille
   flow), which has no closed form; this witness therefore only shows that the hypotheses are not
   contradictory, not that the corollary applies to a physical flow.
-/

open Complex

namespace Coelestis.ContinuumMechanics.SquireTest

open Coelestis.ContinuumMechanics

/-- Test 1a: `√(3² + 4²) = 5`. -/
private theorem squireAlpha_3_4 : squireAlpha 3 4 = 5 := by
  unfold squireAlpha
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

/-- Test 1b: `3 · 1000 / 5 = 600`. -/
private theorem squireReynolds_3_4_1000 : squireReynolds 3 4 1000 = 600 := by
  unfold squireReynolds
  rw [show Real.sqrt (3 ^ 2 + 4 ^ 2) = squireAlpha 3 4 from rfl, squireAlpha_3_4]
  norm_num

/-- Test 1c: the 3D equation for `(3, 4, 1000)` is the 2D equation for `(5, 0, 600)`, and
`600 ≤ 1000`. -/
example (U : ℝ → ℝ) (φ : ℝ → ℂ) (c : ℂ) (y : ℝ) :
    (OrrSommerfeldEq U 3 4 1000 φ c y ↔ OrrSommerfeldEq U 5 0 600 φ c y) ∧
      squireReynolds 3 4 1000 ≤ 1000 := by
  refine ⟨?_, (squireReynolds_pos_le 3 4 1000 (by norm_num) (by norm_num)).2.2⟩
  have h := orrSommerfeldEq_iff_squire U 3 4 1000 φ c y
  rwa [squireAlpha_3_4, squireReynolds_3_4_1000] at h

/-- The test amplitude `φ(y) = y² + y⁴/6`. -/
private noncomputable def φ₀ : ℝ → ℂ := fun y => (y : ℂ) ^ 2 + (y : ℂ) ^ 4 / 6

private theorem deriv_φ₀ : deriv φ₀ = fun y : ℝ => 2 * (y : ℂ) + 4 * (y : ℂ) ^ 3 / 6 := by
  funext y
  have h : HasDerivAt (fun z : ℂ => z ^ 2 + z ^ 4 / 6) (2 * (y : ℂ) + 4 * (y : ℂ) ^ 3 / 6) y := by
    have := ((hasDerivAt_pow 2 (y : ℂ)).add ((hasDerivAt_pow 4 (y : ℂ)).div_const 6))
    exact this.congr_deriv (by push_cast; ring)
  exact h.comp_ofReal.deriv

private theorem deriv2_φ₀ : deriv (deriv φ₀) = fun y : ℝ => 2 + 2 * (y : ℂ) ^ 2 := by
  funext y
  rw [deriv_φ₀]
  have h : HasDerivAt (fun z : ℂ => 2 * z + 4 * z ^ 3 / 6) (2 + 2 * (y : ℂ) ^ 2) y := by
    have := (((hasDerivAt_id (y : ℂ)).const_mul 2).add
      (((hasDerivAt_pow 3 (y : ℂ)).const_mul 4).div_const 6))
    exact this.congr_deriv (by simp; ring)
  exact h.comp_ofReal.deriv

private theorem deriv3_φ₀ : deriv (deriv (deriv φ₀)) = fun y : ℝ => 4 * (y : ℂ) := by
  funext y
  rw [deriv2_φ₀]
  have h : HasDerivAt (fun z : ℂ => 2 + 2 * z ^ 2) (4 * (y : ℂ)) y := by
    have := ((hasDerivAt_pow 2 (y : ℂ)).const_mul 2).const_add 2
    exact this.congr_deriv (by ring)
  exact h.comp_ofReal.deriv

private theorem deriv4_φ₀ : deriv (deriv (deriv (deriv φ₀))) = fun _ : ℝ => (4 : ℂ) := by
  funext y
  rw [deriv3_φ₀]
  have h : HasDerivAt (fun z : ℂ => 4 * z) 4 (y : ℂ) := by
    simpa using (hasDerivAt_id (y : ℂ)).const_mul 4
  exact h.comp_ofReal.deriv

private theorem φ₀_ne_zero : φ₀ ≠ 0 := by
  intro h
  have := congrFun h 1
  simp [φ₀] at this
  norm_num at this

/-- Test 2a: `(U ≡ 0, α = 1, β = 0, Re = 1, φ₀, c = 0)` is an Orr–Sommerfeld mode of the degenerate
channel `a = b = 0`. -/
private theorem φ₀_mode : IsOrrSommerfeldMode 0 0 (fun _ => 0) 1 0 1 φ₀ 0 where
  smooth := by
    have hRe : ContDiff ℝ 4 (fun y : ℝ => (y : ℂ)) := Complex.ofRealCLM.contDiff
    unfold φ₀
    fun_prop
  eq := by
    intro y hy
    obtain rfl : y = 0 := le_antisymm hy.2 hy.1
    unfold OrrSommerfeldEq
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [deriv4_φ₀, deriv2_φ₀]
    simp [φ₀]
    norm_num
  wall_lower := by simp [φ₀, deriv_φ₀]
  wall_upper := by simp [φ₀, deriv_φ₀]

/-- Test 2b: the hypotheses of `squire_neutral` hold together, and its conclusion follows. -/
example : ∃ α₂ Re₂ : ℝ, 0 < α₂ ∧ 0 < Re₂ ∧ Re₂ ≤ 1 ∧
    ∃ (φ₂ : ℝ → ℂ) (c₂ : ℂ), φ₂ ≠ 0 ∧ c₂.im = 0 ∧
      IsOrrSommerfeldMode 0 0 (fun _ => 0) α₂ 0 Re₂ φ₂ c₂ :=
  squire_neutral 0 0 (fun _ => 0) 1 0 1 φ₀ 0 one_pos one_pos φ₀_mode φ₀_ne_zero rfl

end Coelestis.ContinuumMechanics.SquireTest
