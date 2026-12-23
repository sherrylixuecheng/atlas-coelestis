import Coelestis.CriticalPhenomena.FSSFiniteLongRangeOrder

/-!
# Tests for CP-18 · Finite-volume long-range order from the Fourier infrared bound

* Witness: the hypotheses of `fssTorusGibbs_longRangeOrder` hold together for a one-point
  spin space with the Dirac a priori measure, the unit spin `1` (`N = 1`), `β = 1`, on the
  box `(ZMod 2)^1`.
* Known answers: `θ(1) = π` in `ZMod 2`; `λ_1 = 4` on `(ZMod 2)^1` (the single neighbour
  displacement `z = 1 = -1`, counted once); hence for this system the bound reads
  `3/4 ≤ E[(Σ_x σ_x)²]/|V|²`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena.Test

/-- Hypotheses hold together: Dirac a priori measure, unit spin, `N = 1`, `L = 2`, `β = 1`. -/
example :
    1 - (1 : ℕ) / Fintype.card (Fin 1 → ZMod 2) *
        ∑ p ∈ Finset.univ.erase (0 : Fin 1 → ZMod 2), 2 / 1 / fssLROEigenvalue p ≤
      (∫ ω : (Fin 1 → ZMod 2) → Unit, ∑ k : Fin 1,
          (∑ x, (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) (ω x) k) ^ 2
          ∂(fssLROGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
            (fssLROTorusCoupling 1))) /
        (Fintype.card (Fin 1 → ZMod 2) : ℝ) ^ 2 :=
  fssTorusGibbs_longRangeOrder (by decide) _ measurable_const (fun _ => by simp) one_pos

/-- Known answer: `θ(1) = π` in `ZMod 2`. -/
example : fssLROAngle (1 : ZMod 2) = Real.pi := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp only [fssLROAngle, h1]
  push_cast
  ring

/-- Known answer: `λ_1 = 2(1 - cos π) = 4` on `(ZMod 2)^1`. -/
private theorem lroEigenvalue_two : fssLROEigenvalue (fun _ : Fin 1 => (1 : ZMod 2)) = 4 := by
  classical
  unfold fssLROEigenvalue
  rw [← (Equiv.funUnique (Fin 1) (ZMod 2)).symm.sum_comp]
  change ∑ a : Fin 2, _ = _
  rw [Fin.sum_univ_two]
  have h0 : ¬ ∃ i : Fin 1, (Equiv.funUnique (Fin 1) (ZMod 2)).symm ((0 : Fin 2) : ZMod 2) = Pi.single i 1 ∨
      -(Equiv.funUnique (Fin 1) (ZMod 2)).symm ((0 : Fin 2) : ZMod 2) = Pi.single i 1 := by decide
  have h1 : ∃ i : Fin 1, (Equiv.funUnique (Fin 1) (ZMod 2)).symm ((1 : Fin 2) : ZMod 2) = Pi.single i 1 ∨
      -(Equiv.funUnique (Fin 1) (ZMod 2)).symm ((1 : Fin 2) : ZMod 2) = Pi.single i 1 := by decide
  rw [ite_eq_right h0, ite_eq_left h1]
  have hp : fssLROPairing (fun _ : Fin 1 => (1 : ZMod 2))
      ((Equiv.funUnique (Fin 1) (ZMod 2)).symm ((1 : Fin 2) : ZMod 2)) = 1 := by decide
  have h1v : (1 : ZMod 2).val = 1 := rfl
  rw [hp, fssLROAngle, h1v]
  have : 2 * Real.pi * ((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = Real.pi := by push_cast; ring
  rw [this, Real.cos_pi]
  norm_num

/-- Known answer: for this system the long-range order bound reads `3/4 ≤ E[(Σ_x σ_x)²]/|V|²`. -/
example :
    (3 / 4 : ℝ) ≤
      (∫ ω : (Fin 1 → ZMod 2) → Unit, ∑ k : Fin 1,
          (∑ x, (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) (ω x) k) ^ 2
          ∂(fssLROGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (1 : ℝ))
            (fssLROTorusCoupling 1))) /
        (Fintype.card (Fin 1 → ZMod 2) : ℝ) ^ 2 := by
  have h := fssTorusGibbs_longRangeOrder (d := 1) (L := 2) (by decide) (Measure.dirac ())
    (σ := fun (_ : Unit) (_ : Fin 1) => (1 : ℝ)) measurable_const (fun _ => by simp) one_pos
  have herase : Finset.univ.erase (0 : Fin 1 → ZMod 2) = {fun _ => 1} := by decide
  have hcard : Fintype.card (Fin 1 → ZMod 2) = 2 := by simp
  rw [herase, Finset.sum_singleton, lroEigenvalue_two, hcard] at h
  rw [hcard]
  norm_num at h ⊢
  linarith

end Coelestis.CriticalPhenomena.Test
