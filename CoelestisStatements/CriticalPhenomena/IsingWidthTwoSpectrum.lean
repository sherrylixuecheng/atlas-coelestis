import CoelestisStatements.CriticalPhenomena.IsingTransferSymmetric
import CoelestisStatements.CriticalPhenomena.IsingStripPressure
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# CP-05 · Exact leading eigenvalue of the width-two periodic Ising strip

On vectors constant within the global spin-flip classes of aligned
and opposed rows, the symmetric transfer reduces to a two-by-two matrix. The positive root and its positive
eigenvector give the pressure at every real coupling, with the two
horizontal bonds counted as in the periodic torus convention. Larger
widths and the infinite-width limit require a separate spectral analysis.
-/

set_option autoImplicit false
open Filter Matrix
open scoped BigOperators Matrix Topology

namespace Coelestis.CriticalPhenomena

open CondensedMatter (IsingModel)

noncomputable def isingWidthTwoRate (K : ℝ) : ℝ :=
  let A := Real.exp (4 * K) + 1
  let D := Real.exp (-4 * K) + 1
  (A + D + Real.sqrt ((A - D) ^ 2 + 16)) / 2

private theorem isingWidthTwo_entry (K : ℝ) (a b : Fin 2 → Bool) :
    isingTransferSymmetric 1 K a b =
      Real.exp (K * (IsingModel.spin (a 0) * IsingModel.spin (a 1) +
        IsingModel.spin (b 0) * IsingModel.spin (b 1) +
        IsingModel.spin (a 0) * IsingModel.spin (b 0) +
        IsingModel.spin (a 1) * IsingModel.spin (b 1))) := by
  unfold isingTransferSymmetric isingTransferDiagonal
  simp only [← Real.exp_add]
  congr 1
  have sumTwo (f : Fin (1 + 1) → ℝ) : (∑ i, f i) = f 0 + f 1 := Fin.sum_univ_two f
  simp only [sumTwo]
  change
    K / 2 * (IsingModel.spin (a 0) * IsingModel.spin (a 1) +
      IsingModel.spin (a 1) * IsingModel.spin (a 0)) +
    K / 2 * (IsingModel.spin (b 0) * IsingModel.spin (b 1) +
      IsingModel.spin (b 1) * IsingModel.spin (b 0)) +
    K * (IsingModel.spin (a 0) * IsingModel.spin (b 0) +
      IsingModel.spin (a 1) * IsingModel.spin (b 1)) = _
  ring

private theorem isingWidthTwo_action (K u v : ℝ) (a : Fin 2 → Bool) :
    (isingTransferSymmetric 1 K *ᵥ (fun b => if b 0 = b 1 then u else v)) a =
      if a 0 = a 1 then (Real.exp (4 * K) + 1) * u + 2 * v
      else 2 * u + (Real.exp (-4 * K) + 1) * v := by
  obtain ⟨⟨s, t⟩, rfl⟩ := (finTwoArrowEquiv Bool).symm.surjective a
  simp only [Matrix.mulVec, dotProduct, isingWidthTwo_entry]
  rw [← Equiv.sum_comp (finTwoArrowEquiv Bool).symm, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  cases s <;> cases t <;>
    norm_num [finTwoArrowEquiv, Fin.cons, IsingModel.spin, Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> ring_nf

theorem ising_width_two_positive_rate (K : ℝ) :
    0 < isingWidthTwoRate K ∧
      ∃ v : (Fin 2 → Bool) → ℝ, (∀ a, 0 < v a) ∧
        isingTorusTransfer 1 K *ᵥ v = isingWidthTwoRate K • v := by
  let A := Real.exp (4 * K) + 1
  let D := Real.exp (-4 * K) + 1
  let r := isingWidthTwoRate K
  let v := (r - A) / 2
  have h₀ : 0 ≤ (A - D) ^ 2 + 16 := by positivity
  have hs := Real.sq_sqrt h₀
  have hlt : A - D < Real.sqrt ((A - D) ^ 2 + 16) := by
    by_contra! hn
    have h := mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg ((Real.sqrt_nonneg _).trans hn) (Real.sqrt_nonneg ((A - D) ^ 2 + 16)))
    nlinarith only [h, hs]
  have hrFormula : r = (A + D + Real.sqrt ((A - D) ^ 2 + 16)) / 2 := rfl
  have hA : 0 < A := by dsimp [A]; positivity
  have hAr : A < r := by linarith
  have hr : 0 < r := hA.trans hAr
  have hv : 0 < v := by dsimp [v]; linarith
  have hpoly : (r - A) * (r - D) = 4 := by
    rw [hrFormula]
    nlinarith only [hs]
  let w : (Fin 2 → Bool) → ℝ := fun a => if a 0 = a 1 then 1 else v
  have hw : ∀ a, 0 < w a := by intro a; dsimp [w]; split <;> positivity
  have hEigen : isingTransferSymmetric 1 K *ᵥ w = r • w := by
    funext a
    change (isingTransferSymmetric 1 K *ᵥ
      (fun b => if b 0 = b 1 then 1 else v)) a = r * w a
    rw [isingWidthTwo_action]
    by_cases ha : a 0 = a 1
    · simp only [w, ha, if_true, mul_one]
      change A + 2 * v = r
      dsimp [v]
      ring
    · simp only [w, ha, if_false, mul_one]
      change 2 + D * v = r * v
      dsimp [v]
      nlinarith only [hpoly]
  exact ⟨hr, _, ising_transfer_eigenvector_from_symmetric 1 K r w hw hEigen⟩

theorem ising_width_two_pressure (K : ℝ) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition 1 h K) / ((h : ℝ) + 1) / 2)
      atTop (𝓝 (Real.log (isingWidthTwoRate K) / 2)) := by
  obtain ⟨hr, v, hv, he⟩ := ising_width_two_positive_rate K
  simpa only [Nat.cast_one, one_add_one_eq_two] using isingStrip_pressure 1 K (isingWidthTwoRate K) v hr hv he

end CoelestisStatements.CriticalPhenomena
