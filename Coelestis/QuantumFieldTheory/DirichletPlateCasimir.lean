import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues

/-!
# Scalar Dirichlet parallel-plate Casimir energy (QF-133)

For a massless scalar at zero temperature, take the relative-determinant energy
per area for two infinite Dirichlet plates at separation `a > 0` from
Strohmaier (2024, Section 1), in units with `ℏ = c = 1`. The logarithm
expands into a series whose integrated absolute moments are summable. The
Gamma integral evaluates each moment and Euler's sum for ζ(4) gives the energy.
Differentiating this energy with respect to separation gives the attractive pressure.

The relative spectral formula is an input. The construction of the continuum
field, electromagnetic boundary conditions, and equivalence to other
regularizations are outside this result.
-/

open MeasureTheory Set

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- Scalar interaction energy per area from the supplied relative determinant. -/
noncomputable def dirichletPlateEnergy (a : ℝ) : ℝ :=
  (∫ k : ℝ in Ioi 0, k ^ 2 * Real.log (1 - Real.exp (-(2 * a * k)))) /
    (4 * Real.pi ^ 2)

private theorem dirichletPlateMoment (b : ℝ) (hb : 0 < b) :
    IntegrableOn (fun k : ℝ ↦ k ^ 2 * Real.exp (-(b * k))) (Ioi 0) ∧
    (∫ k : ℝ in Ioi 0, k ^ 2 * Real.exp (-(b * k))) = 2 / b ^ 3 := by
  have hbase : IntegrableOn (fun k : ℝ ↦ Real.exp (-k) * k ^ 2) (Ioi 0) := by
    simpa only [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two] using
      Real.GammaIntegral_convergent (s := 3) (by norm_num)
  have hscaled := (integrableOn_Ioi_comp_mul_left_iff
    (fun k : ℝ ↦ Real.exp (-k) * k ^ 2) 0 hb).2
    (by simpa only [mul_zero] using hbase)
  have hΓ : Real.Gamma 3 = 2 := by
    norm_num [show Real.Gamma 3 = Real.Gamma ((2 : ℕ) + 1) by norm_num,
      Real.Gamma_nat_eq_factorial]
  refine ⟨?_, ?_⟩
  · have heq (k : ℝ) :
        k ^ 2 * Real.exp (-(b * k)) = (1 / b ^ 2) * (Real.exp (-(b * k)) * (b * k) ^ 2) := by
      field_simp
    simp_rw [heq]
    exact hscaled.const_mul _
  · have hm := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hb
    rw [show (3 : ℝ) - 1 = 2 by norm_num, show (1 / b) ^ (3 : ℝ) = (1 / b) ^ (3 : ℕ) from
      Real.rpow_natCast _ 3, hΓ] at hm
    simp only [Real.rpow_two] at hm
    rw [hm]
    ring

/-- The supplied interaction integral is `-π²/(1440 a³)` for positive separation. -/
theorem dirichlet_plate_energy (a : ℝ) (ha : 0 < a) :
    dirichletPlateEnergy a = -Real.pi ^ 2 / (1440 * a ^ 3) := by
  let nR (n : ℕ) : ℝ := n + 1
  let term (n : ℕ) (k : ℝ) :=
    k ^ 2 * Real.exp (-((2 * a * nR n) * k)) / nR n
  have hn (n : ℕ) : 0 < nR n := by dsimp [nR]; positivity
  have hb (n : ℕ) : 0 < 2 * a * nR n := by positivity
  have hmoment (n : ℕ) :
      IntegrableOn (term n) (Ioi 0) ∧
        (∫ k : ℝ in Ioi 0, term n k) = (1 / (4 * a ^ 3)) * (1 / nR n ^ 4) := by
    obtain ⟨hi, he⟩ := dirichletPlateMoment (2 * a * nR n) (hb n)
    refine ⟨hi.div_const _, ?_⟩
    simp only [term, integral_div, he]
    field_simp [(hn n).ne', ha.ne']
    norm_num
  have hpos (n : ℕ) (k : ℝ) : 0 ≤ term n k := by positivity
  have hzeta : HasSum (fun n : ℕ ↦ 1 / nR n ^ 4) (Real.pi ^ 4 / 90) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
    simpa [nR, Nat.cast_add] using h
  have hsum : Summable (fun n ↦ ∫ k : ℝ in Ioi 0, ‖term n k‖) := by
    simp_rw [Real.norm_of_nonneg (hpos _ _), (hmoment _).2]
    exact hzeta.summable.mul_left _
  have hlog (k : ℝ) (hk : k ∈ Ioi (0 : ℝ)) :
      (∑' n, term n k) = k ^ 2 * -Real.log (1 - Real.exp (-(2 * a * k))) := by
    have hkpos : 0 < k := hk
    have hlt : |Real.exp (-(2 * a * k))| < 1 := by
      rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
      exact neg_neg_of_pos (by positivity)
    have hterm (n : ℕ) : term n k =
        k ^ 2 * (Real.exp (-(2 * a * k)) ^ (n + 1) / (n + 1 : ℝ)) := by
      rw [← Real.exp_natCast_mul]
      have hexponent : ((n + 1 : ℕ) : ℝ) * -(2 * a * k) = -(2 * a * nR n * k) := by
        simp only [nR, Nat.cast_add, Nat.cast_one]
        ring
      rw [hexponent]
      exact mul_div_assoc _ _ _
    simp_rw [hterm, tsum_mul_left, (Real.hasSum_pow_div_log_of_abs_lt_one hlt).tsum_eq]
  have hinterchange := integral_tsum_of_summable_integral_norm (fun n ↦ (hmoment n).1) hsum
  rw [setIntegral_congr_fun measurableSet_Ioi hlog] at hinterchange
  simp_rw [(hmoment _).2, tsum_mul_left, hzeta.tsum_eq, mul_neg, integral_neg] at hinterchange
  unfold dirichletPlateEnergy
  rw [show (∫ k : ℝ in Ioi 0, k ^ 2 * Real.log (1 - Real.exp (-(2 * a * k)))) =
    -(1 / (4 * a ^ 3) * (Real.pi ^ 4 / 90)) by linarith only [hinterchange]]
  field_simp [Real.pi_ne_zero, ha.ne']
  norm_num

/-- The pressure, the negative separation derivative of the energy per area,
is `-π²/(480 a⁴)` and is strictly attractive. -/
theorem dirichlet_plate_pressure (a : ℝ) (ha : 0 < a) :
    -deriv dirichletPlateEnergy a = -Real.pi ^ 2 / (480 * a ^ 4) ∧
      -deriv dirichletPlateEnergy a < 0 := by
  have hdenom : 1440 * a ^ 3 ≠ 0 := by positivity
  have h := (hasDerivAt_const a (-Real.pi ^ 2)).div
    ((hasDerivAt_pow 3 a).const_mul 1440) hdenom
  have henergy := h.congr_of_eventuallyEq (f₁ := dirichletPlateEnergy) <| by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact dirichlet_plate_energy x hx
  have hp : -deriv dirichletPlateEnergy a = -Real.pi ^ 2 / (480 * a ^ 4) := by
    rw [henergy.deriv]
    field_simp [ha.ne']
    ring
  refine ⟨hp, ?_⟩
  rw [hp]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)

end Coelestis.QuantumFieldTheory
