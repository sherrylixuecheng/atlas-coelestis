import Coelestis.AdvancedQuantum.RobinMultichannelPhase

/-! QA-07 supplement checks. Boundary eigenvalues `(1, 1, 0)`: a doubly
repeated attractive eigenvalue and one zero eigenvalue. A decaying mode at
rate 1 may carry arbitrary amplitudes on both repeated channels, the rate 2
is rejected, and the threshold phase is `(2 − 2/2)·π = π`. -/

open Filter
open scoped Topology

namespace Coelestis.AdvancedQuantum.RobinMultichannelPhaseTest

/-- Witness: amplitudes `(1, 2, 0)` at rate `κ = 1` meet the boundary
condition, with both repeated channels occupied. -/
example : ∀ i : Fin 3,
    deriv (fun x => (![1, 2, 0] : Fin 3 → ℝ) i * robinDecayMode 1 x) 0 =
      -(![1, 1, 0] : Fin 3 → ℝ) i * (![1, 2, 0] : Fin 3 → ℝ) i := by
  apply (robin_multichannel_decay_support (![1, 1, 0] : Fin 3 → ℝ) ![1, 2, 0] 1 one_pos).mpr
  intro i hi
  fin_cases i <;> simp [robinDecayRates] at hi ⊢

/-- The rate `κ = 2` is not a boundary eigenvalue, so a nonzero amplitude
on channel 0 violates the boundary condition. -/
example : ¬ ∀ i : Fin 3,
    deriv (fun x => (![1, 0, 0] : Fin 3 → ℝ) i * robinDecayMode 2 x) 0 =
      -(![1, 1, 0] : Fin 3 → ℝ) i * (![1, 0, 0] : Fin 3 → ℝ) i := by
  rw [robin_multichannel_decay_support (![1, 1, 0] : Fin 3 → ℝ) ![1, 0, 0] 2 two_pos]
  intro h
  have h0 := h 0 (by simp)
  norm_num [robinDecayRates] at h0

/-- Known answer: the repeated eigenvalue counts twice and the zero
eigenvalue subtracts a half-count for each of the two nonzero channels,
giving total threshold phase `π`. -/
example : Tendsto (fun k => ∑ i, robinPhase ((![1, 1, 0] : Fin 3 → ℝ) i) k)
    (𝓝[>] 0) (𝓝 Real.pi) := by
  have h := (robin_multichannel_levinson (![1, 1, 0] : Fin 3 → ℝ)).2
  have hpos : (Finset.univ.filter (fun i : Fin 3 => 0 < (![1, 1, 0] : Fin 3 → ℝ) i)) =
      {0, 1} := by
    ext i
    fin_cases i <;> simp
  have hnz : (Finset.univ.filter (fun i : Fin 3 => (![1, 1, 0] : Fin 3 → ℝ) i ≠ 0)) =
      {0, 1} := by
    ext i
    fin_cases i <;> simp
  have hc : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  simp only [hpos, hnz, hc] at h
  convert h using 2
  push_cast <;> ring

end Coelestis.AdvancedQuantum.RobinMultichannelPhaseTest
