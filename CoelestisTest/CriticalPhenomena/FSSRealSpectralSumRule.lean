import Coelestis.CriticalPhenomena.FSSRealSpectralSumRule

/-!
# CP-105 · Two-site checks

On the two-site ring, the nonzero momentum is self-inverse and the
sine mode vanishes. Its gap is 4, counted once. A single unit spin
component with inverse temperature 1 gives a zero-mode bound of 3/2.
-/

set_option autoImplicit false
open MeasureTheory
namespace Coelestis.CriticalPhenomena.Test

private theorem twoSiteGap : fssFIEigenvalue (fun _ : Fin 1 => (1 : ZMod 2)) = 4 := by
  classical
  unfold fssFIEigenvalue
  rw [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
  change ∑ a : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  have h0 : ¬ ∃ i : Fin 1, (Equiv.funUnique (Fin 1) (ZMod 2)).symm ((0 : Fin 2) : ZMod 2) =
      Pi.single i 1 ∨ -(Equiv.funUnique (Fin 1) (ZMod 2)).symm ((0 : Fin 2) : ZMod 2) =
      Pi.single i 1 := by decide
  have h1 : ∃ i : Fin 1, (Equiv.funUnique (Fin 1) (ZMod 2)).symm ((1 : Fin 2) : ZMod 2) =
      Pi.single i 1 ∨ -(Equiv.funUnique (Fin 1) (ZMod 2)).symm ((1 : Fin 2) : ZMod 2) =
      Pi.single i 1 := by decide
  rw [ite_eq_right h0, ite_eq_left h1]
  have hp : fssFIPairing (fun _ : Fin 1 => (1 : ZMod 2))
      ((Equiv.funUnique (Fin 1) (ZMod 2)).symm ((1 : Fin 2) : ZMod 2)) = 1 := by decide
  rw [hp, fssFIAngle, show (1 : ZMod 2).val = 1 from rfl]
  rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring,
    Real.cos_pi]
  norm_num

example : ∀ x : Fin 1 → ZMod 2, fssFISinMode (fun _ => 1) x = 0 := by
  intro x
  have hx : x = 0 ∨ x = fun _ => 1 := by revert x; decide
  rcases hx with rfl | rfl
  · simp [fssFISinMode, fssFIAngle, fssFIPairing]
  · rw [fssFISinMode, show fssFIPairing (fun _ : Fin 1 => (1 : ZMod 2)) (fun _ => 1) = 1 by
      decide, fssFIAngle, show (1 : ZMod 2).val = 1 from rfl]
    rw [show 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi by push_cast; ring,
      Real.sin_pi]

example : ∃ (b : OrthonormalBasis (Fin (Fintype.card (Fin 1 → ZMod 2))) ℝ
      (EuclideanSpace ℝ (Fin 1 → ZMod 2))) (gap : Fin (Fintype.card (Fin 1 → ZMod 2)) → ℝ),
    (∑ i, gap i) = 4 ∧
    (3 / 2 : ℝ) ≤ ∫ ω, ∑ i, if gap i = 0 then ∑ k : Fin 1,
      (∑ x, b i x * (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) (ω x) k) ^ 2 else 0
      ∂(fssFIGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
        (fssFITorusCoupling 1)) := by
  obtain ⟨b, gap, hMode⟩ := fssRealEigenbasis_exists (d := 1) (L := 2)
  have herase : Finset.univ.erase (0 : Fin 1 → ZMod 2) = {fun _ => 1} := by decide
  have hz : fssFIEigenvalue (0 : Fin 1 → ZMod 2) = 0 := by
    simp [fssFIEigenvalue, fssFIAngle, fssFIPairing]
  refine ⟨b, gap, ?_, ?_⟩
  · rw [fssRealSpectralSum b gap hMode (fun t => t), ← Finset.sum_erase_add _ _ (Finset.mem_univ 0),
      herase, Finset.sum_singleton]
    simp [hz, twoSiteGap]
  · have h := fssRealZeroModeLower b gap hMode (by decide) (Measure.dirac ())
      (σ := fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) measurable_const (fun _ => by simp) one_pos
    rw [herase, Finset.sum_singleton, twoSiteGap] at h
    norm_num at h ⊢
    exact h

end Coelestis.CriticalPhenomena.Test
