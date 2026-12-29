import Coelestis.QuantumInformation.CommutingHolevo

/-!
# Tests for the commuting Holevo bound (QI-113)

Degenerate case: the one-state, one-outcome deterministic measurement satisfies the bound with
equality `0 ≤ 0`.

Non-degenerate witness: two equiprobable, perfectly distinguishable diagonal states
`p₀ = (1, 0)`, `p₁ = (0, 1)` with mean `q = (1/2, 1/2)` (full support, so `hMean` holds strictly),
read out by the noisy binary channel that reports the basis index correctly with probability
`3/4`. Known answers: the right side (the Holevo quantity `S(q) − Σ prior S(p)` of the ensemble)
is `log 2`, the left side is `(3/4) log(3/2) + (1/4) log(1/2)`, and the bound is strict here,
which reduces to `27 < 256`. With the error-free readout the bound is attained: both sides are
`log 2`.
-/

namespace Coelestis.QuantumInformation

example : diagonalRelativeTerm 1 1 = 0 := by simp [diagonalRelativeTerm]

example : diagonalRelativeTerm 1 1 ≤ diagonalRelativeTerm 1 1 := by
  simpa using commuting_holevo_bound
    (fun _ : Unit => 1) (fun (_ _ : Unit) => 1) (fun (_ _ : Unit) => 1)
    (fun _ => zero_le_one) (fun _ _ => zero_le_one) (fun _ _ => zero_le_one)
    (fun _ => by simp) (fun _ => by simp)

namespace Test.CommutingHolevo

/-- Equal prior on two signal states. -/
private noncomputable def prior : Fin 2 → ℝ := fun _ => 1 / 2

/-- The two signal states are the two basis vectors: `p a i = δ_{ai}`. -/
private noncomputable def signal : Fin 2 → Fin 2 → ℝ := fun a i => if a = i then 1 else 0

/-- A binary symmetric readout with error probability `1/4`. -/
private noncomputable def noisy : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 3 / 4 else 1 / 4

/-- The error-free readout. -/
private noncomputable def exact : Fin 2 → Fin 2 → ℝ := fun i j => if i = j then 1 else 0

private lemma mean_eq (i : Fin 2) : ∑ a, prior a * signal a i = 1 / 2 := by
  fin_cases i <;> simp [prior, signal]

private lemma hPrior : ∀ a, 0 ≤ prior a := fun _ => by norm_num [prior]
private lemma hSignal : ∀ a i, 0 ≤ signal a i := fun a i => by
  unfold signal; split_ifs <;> norm_num
private lemma hMean : ∀ i, 0 < ∑ a, prior a * signal a i := fun i => by
  rw [mean_eq]; norm_num

/-- Non-degenerate witness: two distinguishable states, full-support mean, noisy readout. -/
example := commuting_holevo_bound prior signal noisy hPrior hSignal
  (fun i j => by unfold noisy; split_ifs <;> norm_num)
  (fun i => by fin_cases i <;> norm_num [Fin.sum_univ_two, noisy])
  hMean

/-- Known answer: the Holevo quantity of the ensemble is `log 2`. -/
example :
    (∑ a, prior a * ∑ i, diagonalRelativeTerm (signal a i) (∑ b, prior b * signal b i)) =
      Real.log 2 := by
  simp only [mean_eq]
  simp [prior, signal, diagonalRelativeTerm]

/-- Known answer: after the noisy readout the left side is `(3/4) log(3/2) + (1/4) log(1/2)`. -/
example :
    (∑ a, prior a * ∑ j, diagonalRelativeTerm (∑ i, noisy i j * signal a i)
      (∑ i, noisy i j * ∑ b, prior b * signal b i)) =
      3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) := by
  simp only [mean_eq]
  simp [Fin.sum_univ_two, prior, signal, noisy, diagonalRelativeTerm]
  norm_num
  rw [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
  ring

/-- Known answer: the error-free readout attains the bound, with left side `log 2`. -/
example :
    (∑ a, prior a * ∑ j, diagonalRelativeTerm (∑ i, exact i j * signal a i)
      (∑ i, exact i j * ∑ b, prior b * signal b i)) = Real.log 2 := by
  simp only [mean_eq]
  simp [prior, signal, exact, diagonalRelativeTerm]

/-- The noisy bound is strict: `(3/4) log(3/2) + (1/4) log(1/2) < log 2`, i.e. `27 < 256`. -/
example : 3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) < Real.log 2 := by
  have h : 3 / 4 * Real.log (3 / 2) + 1 / 4 * Real.log (1 / 2) - Real.log 2 =
      (Real.log 27 - Real.log 256) / 4 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, show (256 : ℝ) = 2 ^ 8 by norm_num,
      Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    push_cast
    ring
  have hlt : Real.log 27 < Real.log 256 := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

end Test.CommutingHolevo

end Coelestis.QuantumInformation
