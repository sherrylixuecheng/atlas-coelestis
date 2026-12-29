import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ES-07 · Convergence of the discrete Berry product

A product of factors of modulus at most one depends on the factors with a telescoping error. For
the two-level latitude loop `(c, s exp (i t))` with `c² + s² = 1` the overlap of neighbouring
points on a uniform grid of `L` points is `c² + s² exp (2πi / L)`. For `L ≥ 7` the `L`-fold
product differs from the continuum factor `exp (2πi s²)` by at most `8π² s² / L`. With two points
and `s² = 1/2` the product vanishes, so a phase read from its argument carries no information:
nonzero links must be assumed.

Proof idea: `|exp(ix) - 1 - ix| ≤ x²` for `|x| ≤ 1`, applied at `x = θ` and `x = s² θ`.
Not covered: general differentiable loops (proved in the accompanying note) and the adiabatic
evolution that realizes the phase.
Catalogue id ES-07.

Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ExcitedStates

/-- Powers of two complex numbers of modulus at most one differ by at most `n` times their
distance. -/
theorem norm_pow_sub_pow_le_mul {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ ≤ n * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖a ^ (n + 1) - b ^ (n + 1)‖ =
          ‖(a ^ n - b ^ n) * a + b ^ n * (a - b)‖ := by
        rw [pow_succ, pow_succ]
        congr 1
        ring
      _ ≤ ‖(a ^ n - b ^ n) * a‖ + ‖b ^ n * (a - b)‖ := norm_add_le _ _
      _ ≤ (n : ℝ) * ‖a - b‖ + ‖a - b‖ := by
        rw [norm_mul, norm_mul, norm_pow]
        have hbn : ‖b‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hb
        exact add_le_add
          (by
            rw [mul_comm ‖a ^ n - b ^ n‖ ‖a‖]
            exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (by simpa using ih))
          (by simpa using mul_le_mul_of_nonneg_right hbn (norm_nonneg (a - b)))
      _ = (↑(n + 1) : ℝ) * ‖a - b‖ := by push_cast; ring

/-- One latitude overlap is close to the pure phase of the connection. -/
theorem latitude_link_sub_phase {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    ‖((1 - p : ℝ) : ℂ) + p * Complex.exp (θ * Complex.I) -
      Complex.exp ((p * θ : ℝ) * Complex.I)‖ ≤ 2 * p * θ ^ 2 := by
  let u : ℂ := (θ : ℂ) * Complex.I
  let v : ℂ := ((p * θ : ℝ) : ℂ) * Complex.I
  have hu : ‖u‖ = θ := by
    simp [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hθ0]
  have hv : ‖v‖ = p * θ := by
    simp [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 hθ0), abs_of_nonneg hp0, abs_of_nonneg hθ0]
  have hSmall : p * θ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hp1 hθ0).trans (by simpa using hθ1)
  have hU := Complex.norm_exp_sub_one_sub_id_le (show ‖u‖ ≤ 1 by rw [hu]; exact hθ1)
  have hV := Complex.norm_exp_sub_one_sub_id_le (show ‖v‖ ≤ 1 by rw [hv]; exact hSmall)
  rw [hu] at hU
  rw [hv] at hV
  change ‖((1 - p : ℝ) : ℂ) + p * Complex.exp u - Complex.exp v‖ ≤ _
  have hEq : ((1 - p : ℝ) : ℂ) + p * Complex.exp u - Complex.exp v =
      p * (Complex.exp u - 1 - u) - (Complex.exp v - 1 - v) := by
    dsimp [u, v]
    push_cast
    ring
  rw [hEq]
  calc
    _ ≤ ‖(p : ℂ) * (Complex.exp u - 1 - u)‖ + ‖Complex.exp v - 1 - v‖ := norm_sub_le _ _
    _ ≤ p * θ ^ 2 + (p * θ) ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp0]
      exact add_le_add (mul_le_mul_of_nonneg_left hU hp0) hV
    _ ≤ _ := by
      have hp2 := mul_le_mul_of_nonneg_left hp1 hp0
      nlinarith only [mul_le_mul_of_nonneg_right hp2 (sq_nonneg θ)]

/-- The discrete latitude product converges to the continuum Berry factor at rate `1 / L`. -/
theorem latitude_berry_product_error {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L : ℕ} (hL : 7 ≤ L) :
    ‖(((1 - p : ℝ) : ℂ) + p * Complex.exp ((2 * Real.pi / L : ℝ) * Complex.I)) ^ L -
      Complex.exp ((2 * Real.pi * p : ℝ) * Complex.I)‖ ≤ 8 * Real.pi ^ 2 * p / L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hL7 : (7 : ℝ) ≤ L := by exact_mod_cast hL
  let θ : ℝ := 2 * Real.pi / L
  have hθ0 : 0 ≤ θ := by dsimp [θ]; positivity
  have hθ1 : θ ≤ 1 := (div_le_one hL0).mpr (by linarith [Real.pi_lt_d2])
  let a : ℂ := ((1 - p : ℝ) : ℂ) + p * Complex.exp (θ * Complex.I)
  let b : ℂ := Complex.exp ((p * θ : ℝ) * Complex.I)
  have ha : ‖a‖ ≤ 1 := by
    calc
      _ ≤ ‖((1 - p : ℝ) : ℂ)‖ + ‖(p : ℂ) * Complex.exp (θ * Complex.I)‖ := norm_add_le _ _
      _ = _ := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.mpr hp1)]
        ring
  have hb : ‖b‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have hPower : b ^ L = Complex.exp ((2 * Real.pi * p : ℝ) * Complex.I) := by
    dsimp [b, θ]
    rw [← Complex.exp_natCast_mul]
    push_cast
    congr 1
    have hLComplex : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    field_simp [hLComplex] <;> ring
  change ‖a ^ L - Complex.exp ((2 * Real.pi * p : ℝ) * Complex.I)‖ ≤ _
  rw [← hPower]
  calc
    _ ≤ (L : ℝ) * ‖a - b‖ := norm_pow_sub_pow_le_mul ha hb L
    _ ≤ (L : ℝ) * (2 * p * θ ^ 2) :=
      mul_le_mul_of_nonneg_left (latitude_link_sub_phase hp0 hp1 hθ0 hθ1) hL0.le
    _ = _ := by dsimp [θ]; field_simp [hL0.ne'] <;> ring

/-- With two grid points on the equator the product vanishes and its argument is the default
value zero, while the continuum factor is `-1`. -/
theorem latitude_two_point_degenerate :
    (((1 - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) * Complex.exp (Real.pi * Complex.I)) ^ 2 = 0 ∧
    -(((((1 - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) * Complex.exp (Real.pi * Complex.I)) ^ 2).arg) = 0 ∧
    Complex.exp ((2 * Real.pi * (1 / 2) : ℝ) * Complex.I) = -1 := by
  have hPi : (2 * Real.pi * (1 / 2) : ℝ) = Real.pi := by ring
  norm_num [hPi, Complex.exp_pi_mul_I]

end Coelestis.ExcitedStates
