import Coelestis.ParticlePhysics.SU5ChargeQuantization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# PP-24 · Known-answer and non-vacuity tests

The Georgi–Glashow charge `Q = diagonal (-1/3, -1/3, -1/3, 1, 0)` on the `5` satisfies every
hypothesis of the charge theorems (including the commutation hypothesis of PP-24.1) and gives
the physical charges `Q(e) = -1`, `Q(d) = -1/3`, `Q(u) = 2/3`, `Q(u^c) = -2/3`, `Q(e^c) = 1`,
`Q(p) = 1`, `Q(n) = 0`. The hypercharge `Y = diagonal (-1/3, -1/3, -1/3, 1/2, 1/2)` gives the
cubic anomaly coefficients `A(5) = A(10) = 5/36` and `A(5̄) = -5/36`, computed directly from the
weights.
-/

namespace Coelestis.ParticlePhysics

open Matrix

private noncomputable def ggCharge : Fin 5 → ℝ := ![-1 / 3, -1 / 3, -1 / 3, 1, 0]

private noncomputable def ggHypercharge : Fin 5 → ℝ := ![-1 / 3, -1 / 3, -1 / 3, 1 / 2, 1 / 2]

private lemma ggCharge_traceless : (diagonal ggCharge).trace = 0 := by
  rw [trace_diagonal, Fin.sum_univ_five]; norm_num [ggCharge]

private lemma ggCharge_colourBlind :
    ∀ c c' : Fin 3, ggCharge (gutColourSlot c) = ggCharge (gutColourSlot c') := by
  intro c c'
  fin_cases c <;> fin_cases c' <;> rfl

private lemma ggCharge_neutral : gutChargeNeutrino ggCharge = 0 := by
  norm_num [gutChargeNeutrino, gutFiveBarCharge, ggCharge]

/-- Non-vacuity of PP-24.1: the Georgi–Glashow charge commutes with every symmetric traceless
matrix supported on the colour block. -/
example : ∀ A : Matrix (Fin 5) (Fin 5) ℝ,
    (∀ i j, A i j ≠ 0 → i.val < 3 ∧ j.val < 3) → Aᵀ = A → A.trace = 0 →
      Commute (diagonal ggCharge) A := by
  intro A hSupp _ _
  ext i j
  rw [diagonal_mul, mul_diagonal]
  by_cases hZero : A i j = 0
  · simp [hZero]
  · obtain ⟨hi, hj⟩ := hSupp i j hZero
    have hq : ∀ k : Fin 5, k.val < 3 → ggCharge k = -1 / 3 := by
      intro k hk
      fin_cases k <;> simp_all [ggCharge]
    rw [hq i hi, hq j hj]; ring

/-- A charge that distinguishes colours is excluded by the colour-blindness hypothesis. -/
example : ¬ ∀ c c' : Fin 3, (![1, 0, -1, 0, 0] : Fin 5 → ℝ) (gutColourSlot c) =
    (![1, 0, -1, 0, 0] : Fin 5 → ℝ) (gutColourSlot c') := by
  intro h
  have h01 := h 0 1
  norm_num [gutColourSlot] at h01

example : gutChargeElectron ggCharge = -1 ∧ gutChargeDown ggCharge 0 = -1 / 3 ∧
    gutChargeAntiDown ggCharge 2 = 1 / 3 ∧ gutChargeUp ggCharge 1 = 2 / 3 ∧
    gutChargeAntiUp ggCharge 0 1 = -2 / 3 ∧ gutChargePositron ggCharge = 1 ∧
    gutChargeDownInTen ggCharge 2 = -1 / 3 ∧ gutChargeProton ggCharge = 1 ∧
    gutChargeNeutron ggCharge = 0 := by
  norm_num [gutChargeElectron, gutChargeDown, gutChargeAntiDown, gutChargeUp, gutChargeAntiUp,
    gutChargePositron, gutChargeDownInTen, gutChargeProton, gutChargeNeutron, gutFiveBarCharge,
    gutTenCharge, gutColourSlot, ggCharge]

/-- The theorems apply to the Georgi–Glashow charge. -/
example : gutChargeDown ggCharge 1 = gutChargeElectron ggCharge / 3 ∧
    gutChargeProton ggCharge = -gutChargeElectron ggCharge :=
  ⟨down_charge_eq_third_electron _ ggCharge_traceless ggCharge_colourBlind ggCharge_neutral 1,
    (proton_charge _ ggCharge_traceless ggCharge_colourBlind ggCharge_neutral).1⟩

example : (diagonal ggHypercharge).trace = 0 := by
  rw [trace_diagonal, Fin.sum_univ_five]; norm_num [ggHypercharge]

example : fundAnomaly ggHypercharge ggHypercharge ggHypercharge = 5 / 36 := by
  rw [fundAnomaly, Fin.sum_univ_five]; norm_num [ggHypercharge]

example : antiFundAnomaly ggHypercharge ggHypercharge ggHypercharge = -5 / 36 := by
  rw [antiFundAnomaly, Fin.sum_univ_five]; norm_num [ggHypercharge]

example : antisymSqAnomaly ggHypercharge ggHypercharge ggHypercharge = 5 / 36 := by
  rw [antisymSqAnomaly, antisymSqPairs, Finset.sum_filter, Fintype.sum_prod_type,
    Fin.sum_univ_five]
  simp only [Fin.sum_univ_five]
  norm_num [ggHypercharge]

/-- `Λ²5` has ten weights. -/
example : (antisymSqPairs 5).card = 10 := by decide

end Coelestis.ParticlePhysics
