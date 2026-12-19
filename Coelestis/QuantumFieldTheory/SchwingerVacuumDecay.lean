import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Constant-field spinor vacuum decay from the mode formula (QF-131)

In natural units, assume the constant-field mode occupation
`exp (-π (m² + pₓ² + pᵧ²) / b)`, where `b = |qE| > 0` and `m > 0`.
The transverse logarithmic moment of order `n` is weighted by the spin
multiplicity and longitudinal level flux, together `2b/(2π)³` in the
momentum integral. Two Gaussian integrals evaluate each moment. The
logarithmic series converges pointwise, and a summable bound on the integrated
absolute moments justifies interchanging the series and integral.

The supplied mode and phase-space formulas are the continuum inputs of
Cohen and McGady (arXiv:0807.1117), Sec. III, equations (20)–(21).
Deriving them from the Dirac field and identifying the rate with the imaginary
part of the one-loop effective action remain in QF-25.
-/

open MeasureTheory

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Supplied spinor mean occupation for a transverse momentum mode. -/
noncomputable def schwingerModeOccupation (b m px py : ℝ) : ℝ :=
  Real.exp (-Real.pi * (m ^ 2 + px ^ 2 + py ^ 2) / b)

private theorem schwinger_moment_integrable_and_integral
    (b m : ℝ) (n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    Integrable (fun p : ℝ × ℝ ↦ schwingerModeOccupation b m p.1 p.2 ^ n / (n : ℝ)) ∧
    (∫ p : ℝ × ℝ, schwingerModeOccupation b m p.1 p.2 ^ n / (n : ℝ)) =
      b * (Real.exp (-(n : ℝ) * Real.pi * m ^ 2 / b) / (n : ℝ) ^ 2) := by
  let a : ℝ := (n : ℝ) * Real.pi / b
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := div_pos (mul_pos hnR Real.pi_pos) hb
  have hterm (p : ℝ × ℝ) : schwingerModeOccupation b m p.1 p.2 ^ n / (n : ℝ) =
      (Real.exp (-a * m ^ 2) / (n : ℝ)) *
        (Real.exp (-a * p.1 ^ 2) * Real.exp (-a * p.2 ^ 2)) := by
    rw [schwingerModeOccupation, ← Real.exp_natCast_mul]
    rw [show (n : ℝ) * (-Real.pi * (m ^ 2 + p.1 ^ 2 + p.2 ^ 2) / b) =
      -a * m ^ 2 + -a * p.1 ^ 2 + -a * p.2 ^ 2 by dsimp [a]; ring]
    rw [Real.exp_add, Real.exp_add]
    ring
  simp_rw [hterm, Measure.volume_eq_prod]
  have hGaussian := integrable_exp_neg_mul_sq ha
  refine ⟨(hGaussian.mul_prod hGaussian).const_mul _, ?_⟩
  rw [integral_const_mul,
    integral_prod_mul (fun x : ℝ ↦ Real.exp (-a * x ^ 2)) (fun y : ℝ ↦ Real.exp (-a * y ^ 2)),
    integral_gaussian,
    ← sq, Real.sq_sqrt (div_nonneg Real.pi_pos.le ha.le)]
  dsimp [a]
  field_simp [hb.ne', hnR.ne', Real.pi_ne_zero]

/-- Integrating the n-th logarithmic moment over transverse momenta yields the n-th
term of Schwinger's vacuum-decay series, including the spin and phase-space factor. -/
theorem schwinger_transverse_moment (b m : ℝ) (n : ℕ) (hb : 0 < b) (hn : 0 < n) :
    (2 * b / (2 * Real.pi) ^ 3) *
      (∫ p : ℝ × ℝ, schwingerModeOccupation b m p.1 p.2 ^ n / (n : ℝ)) =
    b ^ 2 / (4 * Real.pi ^ 3) *
      (Real.exp (-(n : ℝ) * Real.pi * m ^ 2 / b) / (n : ℝ) ^ 2) := by
  rcases schwinger_moment_integrable_and_integral b m n hb hn with ⟨_, hIntegral⟩
  rw [hIntegral]
  ring


/-- Integrating the logarithm of the supplied no-pair mode probability gives the
full constant-field spinor vacuum-decay series under the supplied normalization. -/
theorem schwinger_vacuum_decay_series (b m : ℝ) (hb : 0 < b) (hm : 0 < m) :
    (2 * b / (2 * Real.pi) ^ 3) *
      (∫ p : ℝ × ℝ, -Real.log (1 - schwingerModeOccupation b m p.1 p.2)) =
    b ^ 2 / (4 * Real.pi ^ 3) * ∑' n : ℕ,
      Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2 := by
  let term (n : ℕ) (p : ℝ × ℝ) :=
    schwingerModeOccupation b m p.1 p.2 ^ (n + 1) / (n + 1 : ℝ)
  let coeff (n : ℕ) := Real.exp (-(n + 1 : ℝ) * Real.pi * m ^ 2 / b) / (n + 1 : ℝ) ^ 2
  have hmoment (n : ℕ) : Integrable (term n) ∧ (∫ p, term n p) = b * coeff n := by
    simpa [term, coeff] using schwinger_moment_integrable_and_integral b m (n + 1) hb (by omega)
  have hpos (n : ℕ) (p : ℝ × ℝ) : 0 ≤ term n p := by
    dsimp [term, schwingerModeOccupation]
    positivity
  have hcoeff : Summable coeff := by
    have hbase : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by decide)
    refine .of_nonneg_of_le (g := coeff) (f := fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2)
      (fun n ↦ by dsimp [coeff]; positivity) (fun n ↦ ?_) ?_
    · dsimp [coeff]
      gcongr
      apply Real.exp_le_one_iff.mpr
      have hn : 0 ≤ (n + 1 : ℝ) := by positivity
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) Real.pi_pos.le)
          (sq_nonneg m)) hb.le
    · simpa using (summable_nat_add_iff 1).2 hbase
  have hsum : Summable (fun n ↦ ∫ p, ‖term n p‖) := by
    simp_rw [Real.norm_of_nonneg (hpos _ _), (hmoment _).2]
    exact hcoeff.mul_left b
  have hlog (p : ℝ × ℝ) : (∑' n, term n p) =
      -Real.log (1 - schwingerModeOccupation b m p.1 p.2) := by
    have hlt : |schwingerModeOccupation b m p.1 p.2| < 1 := by
      rw [schwingerModeOccupation, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      have hp : 0 < m ^ 2 + p.1 ^ 2 + p.2 ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hp) hb
    simpa [term] using (Real.hasSum_pow_div_log_of_abs_lt_one hlt).tsum_eq
  have hinterchange := integral_tsum_of_summable_integral_norm (fun n ↦ (hmoment n).1) hsum
  simp_rw [hlog, (hmoment _).2, tsum_mul_left] at hinterchange
  rw [← hinterchange]
  change 2 * b / (2 * Real.pi) ^ 3 * (b * ∑' n, coeff n) =
    b ^ 2 / (4 * Real.pi ^ 3) * ∑' n, coeff n
  ring

end Coelestis.QuantumFieldTheory
