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

Draft author: Claude Opus 5.6. Unbuilt.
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
      have hsplit : a ^ (n + 1) - b ^ (n + 1) = (a ^ n - b ^ n) * a + b ^ n * (a - b) := by ring
      have hbn : ‖b ^ n‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) hb
      calc ‖a ^ (n + 1) - b ^ (n + 1)‖
          ≤ ‖(a ^ n - b ^ n) * a‖ + ‖b ^ n * (a - b)‖ := by rw [hsplit]; exact norm_add_le _ _
        _ = ‖a ^ n - b ^ n‖ * ‖a‖ + ‖b ^ n‖ * ‖a - b‖ := by rw [norm_mul, norm_mul]
        _ ≤ ‖a ^ n - b ^ n‖ * 1 + 1 * ‖a - b‖ :=
          add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hbn (norm_nonneg _))
        _ ≤ ((n + 1 : ℕ) : ℝ) * ‖a - b‖ := by
          push_cast
          linarith

/-- One latitude overlap is close to the pure phase of the connection. -/
theorem latitude_link_sub_phase {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ ≤ 1) :
    ‖((1 - p : ℝ) : ℂ) + p * Complex.exp (θ * Complex.I) -
      Complex.exp ((p * θ : ℝ) * Complex.I)‖ ≤ 2 * p * θ ^ 2 := by
  have hn : ∀ x : ℝ, 0 ≤ x → ‖(x : ℂ) * Complex.I‖ = x := by
    intro x hx
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hx]
  have hpθ0 : 0 ≤ p * θ := mul_nonneg hp0 hθ0
  have hpθ1 : p * θ ≤ 1 := by nlinarith
  have h1 := Complex.norm_exp_sub_one_sub_id_le (x := (θ : ℂ) * Complex.I)
    (by rw [hn θ hθ0]; exact hθ1)
  have h2 := Complex.norm_exp_sub_one_sub_id_le (x := ((p * θ : ℝ) : ℂ) * Complex.I)
    (by rw [hn _ hpθ0]; exact hpθ1)
  rw [hn θ hθ0] at h1
  rw [hn _ hpθ0] at h2
  have hsplit : ((1 - p : ℝ) : ℂ) + p * Complex.exp (θ * Complex.I) -
      Complex.exp ((p * θ : ℝ) * Complex.I) =
      (p : ℂ) * (Complex.exp (θ * Complex.I) - 1 - θ * Complex.I) -
        (Complex.exp ((p * θ : ℝ) * Complex.I) - 1 - ((p * θ : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [hsplit]
  calc _ ≤ ‖(p : ℂ) * (Complex.exp (θ * Complex.I) - 1 - θ * Complex.I)‖ +
        ‖Complex.exp ((p * θ : ℝ) * Complex.I) - 1 - ((p * θ : ℝ) : ℂ) * Complex.I‖ :=
        norm_sub_le _ _
    _ ≤ p * θ ^ 2 + (p * θ) ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp0]
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hp0) h2
    _ ≤ 2 * p * θ ^ 2 := by
        have h : 0 ≤ p * (1 - p) * θ ^ 2 :=
          mul_nonneg (mul_nonneg hp0 (sub_nonneg.mpr hp1)) (sq_nonneg θ)
        nlinarith [h]

/-- The discrete latitude product converges to the continuum Berry factor at rate `1 / L`. -/
theorem latitude_berry_product_error {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {L : ℕ} (hL : 7 ≤ L) :
    ‖(((1 - p : ℝ) : ℂ) + p * Complex.exp ((2 * Real.pi / L : ℝ) * Complex.I)) ^ L -
      Complex.exp ((2 * Real.pi * p : ℝ) * Complex.I)‖ ≤ 8 * Real.pi ^ 2 * p / L := by
  have hL7 : (7 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'
  set θ : ℝ := 2 * Real.pi / L with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hLpos]
    linarith [Real.pi_lt_d2]
  have hlink : ‖((1 - p : ℝ) : ℂ) + p * Complex.exp (θ * Complex.I)‖ ≤ 1 := by
    calc _ ≤ ‖((1 - p : ℝ) : ℂ)‖ + ‖(p : ℂ) * Complex.exp (θ * Complex.I)‖ := norm_add_le _ _
      _ = (1 - p) + p := by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
            Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hp1), Real.norm_of_nonneg hp0]
      _ = 1 := by ring
      _ ≤ 1 := le_refl 1
  have hphase : ‖Complex.exp ((p * θ : ℝ) * Complex.I)‖ ≤ 1 :=
    (Complex.norm_exp_ofReal_mul_I _).le
  have hpow : Complex.exp ((p * θ : ℝ) * Complex.I) ^ L =
      Complex.exp ((2 * Real.pi * p : ℝ) * Complex.I) := by
    rw [← Complex.exp_natCast_mul]
    congr 1
    have hr : (L : ℝ) * (p * θ) = 2 * Real.pi * p := by
      rw [hθ]
      field_simp
    rw [← hr]
    push_cast
    ring
  rw [← hpow]
  calc _ ≤ (L : ℝ) * ‖((1 - p : ℝ) : ℂ) + p * Complex.exp (θ * Complex.I) -
        Complex.exp ((p * θ : ℝ) * Complex.I)‖ := norm_pow_sub_pow_le_mul hlink hphase L
    _ ≤ (L : ℝ) * (2 * p * θ ^ 2) :=
        mul_le_mul_of_nonneg_left (latitude_link_sub_phase hp0 hp1 hθ0 hθ1) hLpos.le
    _ = 8 * Real.pi ^ 2 * p / L := by
        rw [hθ]
        first
          | (field_simp; ring)
          | field_simp

/-- With two grid points on the equator the product vanishes and its argument is the default
value zero, while the continuum factor is `-1`. -/
theorem latitude_two_point_degenerate :
    (((1 - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) * Complex.exp (Real.pi * Complex.I)) ^ 2 = 0 ∧
    -(((((1 - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) * Complex.exp (Real.pi * Complex.I)) ^ 2).arg) = 0 ∧
    Complex.exp ((2 * Real.pi * (1 / 2) : ℝ) * Complex.I) = -1 := by
  have hz : (((1 - 1 / 2 : ℝ) : ℂ) + (1 / 2 : ℝ) * Complex.exp (Real.pi * Complex.I)) ^ 2 = 0 := by
    rw [Complex.exp_pi_mul_I]
    push_cast
    ring
  refine ⟨hz, ?_, ?_⟩
  · rw [hz, Complex.arg_zero, neg_zero]
  · have hr : 2 * Real.pi * (1 / 2) = Real.pi := by ring
    rw [hr, Complex.exp_pi_mul_I]

end Coelestis.ExcitedStates
