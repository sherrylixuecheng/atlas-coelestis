import Coelestis.QuantumInformation.DiagonalRelativeEntropyBoundary
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Holevo bound for a commuting ensemble (QI-09)

Simultaneously diagonal states are finite probability vectors. The diagonal
entries of each POVM effect define a stochastic readout of the basis index.
Applying weighted Jensen to x log x for each outcome proves data processing
for the relative entropy of every state against the strictly positive mean.
Averaging gives the Holevo bound in its relative-entropy form.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.QuantumInformation

/-- Stochastic measurement does not increase the mean relative entropy of diagonal states. -/
theorem commuting_holevo_bound {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
    (prior : α → ℝ) (p : α → ι → ℝ) (readout : ι → κ → ℝ)
    (hPrior : ∀ a, 0 ≤ prior a) (hp : ∀ a i, 0 ≤ p a i)
    (hReadout : ∀ i j, 0 ≤ readout i j)
    (hRow : ∀ i, ∑ j, readout i j = 1)
    (hMean : ∀ i, 0 < ∑ a, prior a * p a i) :
    let q := fun i => ∑ a, prior a * p a i
    let output := fun (w : ι → ℝ) j => ∑ i, readout i j * w i
    (∑ a, prior a * ∑ j, diagonalRelativeTerm (output (p a) j) (output q j)) ≤
      ∑ a, prior a * ∑ i, diagonalRelativeTerm (p a i) (q i) := by
  dsimp only
  let q := fun i => ∑ a, prior a * p a i
  change (∑ a, prior a * ∑ j, diagonalRelativeTerm (∑ i, readout i j * p a i)
      (∑ i, readout i j * q i)) ≤ _
  apply Finset.sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (hPrior a)
  have hOutcome (j : κ) :
      diagonalRelativeTerm (∑ i, readout i j * p a i) (∑ i, readout i j * q i) ≤
        ∑ i, readout i j * diagonalRelativeTerm (p a i) (q i) := by
    let out := ∑ i, readout i j * q i
    have hOut : 0 ≤ out := Finset.sum_nonneg fun i _ => mul_nonneg (hReadout i j) (hMean i).le
    rcases hOut.eq_or_lt with hz | hPos
    · have hZero (i : ι) : readout i j = 0 := by
        have hLe : readout i j * q i ≤ out :=
          Finset.single_le_sum (f := fun k => readout k j * q k)
            (fun k _ => mul_nonneg (hReadout k j) (hMean k).le) (Finset.mem_univ i)
        apply le_antisymm _ (hReadout i j)
        by_contra! hPosReadout
        exact (not_lt_of_ge (hLe.trans hz.ge)) (mul_pos hPosReadout (hMean i))
      simp [hZero, diagonalRelativeTerm]
    · let weight := fun i => readout i j * q i / out
      have hSum : ∑ i, weight i = 1 := by
        change (∑ i, (readout i j * q i) / out) = 1
        rw [← Finset.sum_div]
        exact div_self hPos.ne'
      have hTerm (i : ι) : weight i * (p a i / q i) = (readout i j * p a i) / out := by
        have hq : q i ≠ 0 := (hMean i).ne'
        dsimp only [weight]
        rw [div_mul_div_comm, mul_comm out (q i),
          show readout i j * q i * p a i = q i * (readout i j * p a i) by ring]
        exact mul_div_mul_left _ _ hq
      have hScale (i : ι) :
          out * (weight i * (p a i / q i * Real.log (p a i / q i))) =
            readout i j * diagonalRelativeTerm (p a i) (q i) := by
        have hq : q i ≠ 0 := (hMean i).ne'
        dsimp only [weight, diagonalRelativeTerm]
        field_simp [hPos.ne', hq] <;> ring
      have hJ := Real.convexOn_mul_log.map_sum_le (t := Finset.univ)
        (w := weight) (p := fun i => p a i / q i)
        (fun i _ => div_nonneg (mul_nonneg (hReadout i j) (hMean i).le) hPos.le)
        hSum (fun i _ => div_nonneg (hp a i) (hMean i).le)
      have hScaled := mul_le_mul_of_nonneg_left hJ hPos.le
      simp only [smul_eq_mul, hTerm, ← Finset.sum_div, Finset.mul_sum, hScale] at hScaled
      exact hScaled
  calc
    (∑ j, diagonalRelativeTerm (∑ i, readout i j * p a i) (∑ i, readout i j * q i)) ≤
      ∑ j, ∑ i, readout i j * diagonalRelativeTerm (p a i) (q i) := Finset.sum_le_sum fun j _ => hOutcome j
    _ = ∑ i, diagonalRelativeTerm (p a i) (q i) := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hRow, one_mul]

end Coelestis.QuantumInformation
