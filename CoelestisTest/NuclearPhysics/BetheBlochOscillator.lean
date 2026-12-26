import Coelestis.NuclearPhysics.BetheBlochOscillator

/-!
# Tests for NP-20.3–NP-20.5 · restricted Bethe law from oscillators

Witness: two oscillators with weights `1/2, 1/2` and energies `1, 2`, longitudinal recoil
scale `R_L = 4`, `γ² = 2`, cutoff `1`, maximum transfer `2` and `β² = 1/4` satisfy every
hypothesis. Known answers: the spin correction with `P = 2`, `β = 1`, `W = 4`, cutoff `2` is
`-1/2`, and the single-oscillator longitudinal loss with `P = 2`, `R_L = 2`, `E = 1`, cutoff `1`
is `ln 2`.
-/

set_option autoImplicit false

open Coelestis.NuclearPhysics

/-- Known answer: `-(P/2) β² ∫₀^c dT/W = -(1)(1)(2/4)`. -/
example : betheSoftSpinCorrection 2 1 4 2 = -1 / 2 := by
  unfold betheSoftSpinCorrection
  rw [intervalIntegral.integral_const, smul_eq_mul]
  norm_num

/-- Known answer: `∫_{1/2}^{1} dQ/Q = ln 2`. -/
example : betheLongitudinalSoft 2 2 1 (fun _ : Unit => 1) (fun _ => 1) = Real.log 2 := by
  rw [bethe_longitudinal_soft_eq 2 2 1 (fun _ : Unit => 1) (fun _ => 1)
    (fun _ => by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- Witness: two distinct oscillators, all hypotheses of the combined theorem hold. -/
example :
    (betheLongitudinalSoft (betheMassPrefactor 1 1 1 1 (1 / 2)) 4 1
        (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1) +
        betheMassPrefactor 1 1 1 1 (1 / 2) / 2 * (Real.log 2 - (1 / 2) ^ 2) +
        betheSoftSpinCorrection (betheMassPrefactor 1 1 1 1 (1 / 2)) (1 / 2) 2 1) +
      (∫ T in (1 : ℝ)..2,
        T * betheHardTransfer (betheMassPrefactor 1 1 1 1 (1 / 2)) (1 / 2) 2 T) =
      betheMassPrefactor 1 1 1 1 (1 / 2) *
        (Real.log (4 * 2 * 2 / betheMeanExcitation (fun _ : Fin 2 => (1 / 2 : ℝ))
          (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1) ^ 2) / 2 - (1 / 2) ^ 2) :=
  bethe_bloch_mass_stopping_of_oscillators (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun i : Fin 2 => ((i : ℕ) : ℝ) + 1) 1 1 1 1 (1 / 2) 4 2 2 1
    (by norm_num [Fin.sum_univ_two]) (fun i => by positivity) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
