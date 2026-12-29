import Coelestis.QuantumFieldTheory.UnruhOccupation

/-!
# QF-24 · Finite-pulse detailed balance for a resonant single-mode detector

A two-level system interacts with one mode in its geometric number mixture
at dimensionless energy x > 0. In the resonant Jaynes–Cummings block, the
transition weights are sin²(τ√n) for absorption from n quanta and
sin²(τ√(n+1)) for emission, where τ includes the coupling strength. The
block transition probabilities are inputs, as in the existing AM-11
resonant Rabi calculation. Shifting the occupation index proves detailed
balance for every pulse. When emission is nonzero the induced population
map has a unique fixed Gibbs population.

This is a single-mode model with an initially independent, diagonal detector
population. It does not derive the continuum accelerated-detector response
from the Minkowski-vacuum two-point function.
Catalogue id: QF-24. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- Resonant single-mode transition weight at scaled pulse duration τ. -/
noncomputable def unruhDetectorPulse (τ : ℝ) (n : ℕ) : ℝ :=
  Real.sin (τ * Real.sqrt n) ^ 2

/-- Excitation probability averaged over the geometric Rindler mode mixture. -/
noncomputable def unruhDetectorExcitation (x τ : ℝ) : ℝ :=
  ∑' n : ℕ, ((1 - Real.exp (-x)) * Real.exp (-x) ^ n) * unruhDetectorPulse τ n

/-- De-excitation probability averaged over the same mixture. -/
noncomputable def unruhDetectorEmission (x τ : ℝ) : ℝ :=
  ∑' n : ℕ, ((1 - Real.exp (-x)) * Real.exp (-x) ^ n) * unruhDetectorPulse τ (n + 1)


private theorem unruh_detector_weighted_summable (x τ : ℝ) (hx : 0 < x) (offset : ℕ) :
    Summable (fun n : ℕ =>
      ((1 - Real.exp (-x)) * Real.exp (-x) ^ n) * unruhDetectorPulse τ (n + offset)) := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have hqLt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hWeight : Summable (fun n : ℕ => (1 - q) * q ^ n) := (rindler_number_law x hx).1.summable
  apply hWeight.of_norm_bounded
  intro n
  have hW : 0 ≤ (1 - q) * q ^ n :=
    mul_nonneg (sub_nonneg.mpr hqLt.le) (pow_nonneg hq.le _)
  have hS : 0 ≤ unruhDetectorPulse τ (n + offset) := sq_nonneg _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hW hS)]
  exact mul_le_of_le_one_right hW (Real.sin_sq_le_one _)

/-- A shift of the thermal occupation index establishes detailed balance for the finite pulse. -/
theorem unruh_detector_single_mode_balance (x τ : ℝ) (hx : 0 < x) :
    unruhDetectorExcitation x τ = Real.exp (-x) * unruhDetectorEmission x τ := by
  let q := Real.exp (-x)
  let u : ℕ → ℝ := fun n => ((1 - q) * q ^ n) * unruhDetectorPulse τ n
  let d : ℕ → ℝ := fun n => ((1 - q) * q ^ n) * unruhDetectorPulse τ (n + 1)
  have hu : HasSum u (unruhDetectorExcitation x τ) := by
    simpa only [u, q, Nat.add_zero, unruhDetectorExcitation] using
      (unruh_detector_weighted_summable x τ hx 0).hasSum
  have hd : HasSum d (unruhDetectorEmission x τ) :=
    (unruh_detector_weighted_summable x τ hx 1).hasSum
  have hTail : HasSum (fun n => u (n + 1)) (unruhDetectorExcitation x τ) := by
    simpa [u, unruhDetectorPulse] using (hasSum_nat_add_iff' 1).2 hu
  have hScaled : HasSum (fun n => u (n + 1)) (q * unruhDetectorEmission x τ) := by
    convert hd.mul_left q using 1
    funext n
    simp only [u, d, pow_succ]
    ring
  exact hTail.unique hScaled

/-- An active vacuum block guarantees positive de-excitation probability. -/
theorem unruh_detector_single_mode_emission_pos (x τ : ℝ) (hx : 0 < x)
    (hPulse : Real.sin τ ≠ 0) : 0 < unruhDetectorEmission x τ := by
  let q := Real.exp (-x)
  have hq : 0 < q := Real.exp_pos _
  have hqLt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have hWeight (n : ℕ) : 0 ≤ ((1 - q) * q ^ n) * unruhDetectorPulse τ (n + 1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hqLt.le) (pow_nonneg hq.le _)) (sq_nonneg _)
  have hVacuum : 0 < ((1 - q) * q ^ (0 : ℕ)) * unruhDetectorPulse τ (0 + 1) := by
    simpa [unruhDetectorPulse] using mul_pos (sub_pos.mpr hqLt) (sq_pos_of_ne_zero hPulse)
  exact (unruh_detector_weighted_summable x τ hx 1).tsum_pos hWeight 0 hVacuum

/-- With nonzero emission, the unique fixed excited-state population is the Gibbs value. -/
theorem unruh_detector_single_mode_gibbs (x τ p : ℝ) (hx : 0 < x)
    (hEmission : 0 < unruhDetectorEmission x τ) :
    p * (1 - unruhDetectorEmission x τ) + (1 - p) * unruhDetectorExcitation x τ = p ↔
      p = 1 / (1 + Real.exp x) := by
  let q := Real.exp (-x)
  let D := unruhDetectorEmission x τ
  have hq : 0 < q := Real.exp_pos _
  have hDen : 0 < 1 + q := by linarith
  have hGibbs : q / (1 + q) = 1 / (1 + Real.exp x) := by
    have hE : 0 < 1 + Real.exp x := by positivity
    apply (div_eq_div_iff hDen.ne' hE.ne').2
    have hProduct : q * Real.exp x = 1 := by
      dsimp [q]
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    linarith only [show q * (1 + Real.exp x) = q + q * Real.exp x by ring, hProduct]
  rw [← hGibbs, unruh_detector_single_mode_balance x τ hx]
  change p * (1 - D) + (1 - p) * (q * D) = p ↔ p = q / (1 + q)
  rw [eq_div_iff hDen.ne']
  constructor
  · intro h
    have hh : D * (p * (1 + q) - q) = 0 := by linear_combination -h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hEmission.ne')
  · intro h
    linear_combination -D * h

end Coelestis.QuantumFieldTheory
