import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option autoImplicit false

/-!
# Rayleigh–Bénard free-boundary onset (FL-20)

Consider the stationary normal modes of the linearized Boussinesq problem with
stress-free, isothermal plates spaced one nondimensional unit apart. For horizontal
wavenumber k > 0 and vertical sine mode n ≥ 1 the squared total wavenumber is
q = k² + (nπ)². The vertical velocity and temperature amplitudes w and θ obey
q² w = Ra k² θ and q θ = w. Eliminating the amplitudes gives a neutral curve.
A polynomial factorization minimizes this curve over all wavenumbers and vertical
modes. The modal amplitude equations are inputs, and this result concerns stationary
neutral modes.
-/

namespace Coelestis.ContinuumMechanics

/-- The free-free stationary neutral curve, with horizontal and vertical squared wavenumbers a, b. -/
theorem rayleigh_benard_stationary_mode_iff {a b Ra : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    (∃ w θ : ℝ, w ≠ 0 ∧ (a + b) ^ 2 * w = Ra * a * θ ∧ (a + b) * θ = w) ↔
    Ra = (a + b) ^ 3 / a := by
  constructor
  · rintro ⟨w, θ, hw, hmomentum, hheat⟩
    have hθ : θ ≠ 0 := by
      intro h
      apply hw
      rw [← hheat, h, mul_zero]
    apply (eq_div_iff ha.ne').mpr
    apply mul_right_cancel₀ hθ
    rw [← hmomentum, ← hheat]
    ring
  · intro h
    refine ⟨a + b, 1, (add_pos ha hb).ne', ?_, by ring⟩
    rw [h]
    field_simp

/-- Every positive horizontal wavenumber and admissible vertical sine mode has
a stationary neutral Rayleigh number at least 27π⁴/4. -/
theorem rayleigh_benard_free_free_neutral_lower_bound {k : ℝ} (hk : 0 < k)
    {n : ℕ} (hn : 1 ≤ n) :
    27 * Real.pi ^ 4 / 4 ≤ (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 := by
  let a := k ^ 2
  let b := ((n : ℝ) * Real.pi) ^ 2
  have ha : 0 < a := sq_pos_of_pos hk
  have hb : 0 ≤ b := sq_nonneg _
  have hm : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : Real.pi ≤ (n : ℝ) * Real.pi := by
    simpa using mul_le_mul_of_nonneg_right hm Real.pi_pos.le
  have hbpi : Real.pi ^ 2 ≤ b := by
    exact pow_le_pow_left₀ Real.pi_pos.le hnp 2
  calc
    27 * Real.pi ^ 4 / 4 ≤ 27 * b ^ 2 / 4 := by
      have hsq := pow_le_pow_left₀ (sq_nonneg Real.pi) hbpi 2
      nlinarith
    _ ≤ (a + b) ^ 3 / a := by
      apply (le_div_iff₀ ha).mpr
      have hfactor : 0 ≤ (2 * a - b) ^ 2 * (a + 4 * b) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      nlinarith only [hfactor]

/-- The fundamental vertical mode with horizontal wavenumber π/√2 attains the bound. -/
theorem rayleigh_benard_free_free_neutral_minimum :
    let k := Real.pi / Real.sqrt 2
    0 < k ∧ (k ^ 2 + ((1 : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 = 27 * Real.pi ^ 4 / 4 := by
  dsimp
  have hroot : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨div_pos Real.pi_pos hroot, ?_⟩
  rw [div_pow, hsq]
  field_simp
  ring

end Coelestis.ContinuumMechanics
