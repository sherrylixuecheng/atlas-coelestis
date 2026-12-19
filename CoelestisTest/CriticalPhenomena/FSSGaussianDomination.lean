import Coelestis.CriticalPhenomena.FSSGaussianDomination

/-!
# Tests for CP-18 · Gaussian domination on the periodic box

* Witness: the hypotheses of `fssTorusGibbs_gaussianDomination`,
  `fssTorusGibbs_subgaussianMGF` and `fssGDGibbsMeasure_isProbability` hold together for a
  one-point spin space with the Dirac a priori measure on the box `(ZMod 2)^1`.
* Known answers: the torus coupling between neighbours `x`, `x + e_0` is `β` and the
  self-coupling is `0` on `(ZMod 4)^1`; the Gibbs integral of zero spins with the Dirac a
  priori measure and zero field equals `1`.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena.Test

/-- Hypotheses hold together: Dirac a priori measure, zero spin map, `L = 2`, `β = 1`. -/
example (h : (Fin 1 → ZMod 2) → Fin 1 → ℝ) :
    fssGDGibbsIntegral (Measure.dirac ()) (fun (_ : Unit) _ => (0 : ℝ))
        (fssGDTorusCoupling 1) h ≤
      fssGDGibbsIntegral (Measure.dirac ()) (fun (_ : Unit) _ => (0 : ℝ))
        (fssGDTorusCoupling 1) (0 : (Fin 1 → ZMod 2) → Fin 1 → ℝ) :=
  fssTorusGibbs_gaussianDomination (by decide) _ measurable_const ⟨0, fun _ _ => by simp⟩
    zero_le_one h

example (h : (Fin 1 → ZMod 2) → Fin 1 → ℝ) :
    ProbabilityTheory.HasSubgaussianMGF
      (fssGDBondObservable (fun e : fssGDTorusBond 1 2 => e.1.1) (fun e => e.1.2)
        (fun ω x k => (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ)) (ω x) k)
        (fun e k => h e.1.2 k - h e.1.1 k))
      (Real.toNNReal (2 / 1) *
        fssGDBondNormSq (fun e : fssGDTorusBond 1 2 => fun k => h e.1.2 k - h e.1.1 k))
      (fssGDGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ))
        (fssGDTorusCoupling 1)) :=
  fssTorusGibbs_subgaussianMGF (by decide) _ measurable_const ⟨0, fun _ _ => by simp⟩
    one_pos h

example : IsProbabilityMeasure (fssGDGibbsMeasure (Measure.dirac ())
    (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ))
    (fssGDTorusCoupling 1 : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) → ℝ)) :=
  fssGDGibbsMeasure_isProbability _ measurable_const _ fun x y => by
    unfold fssGDTorusCoupling; split_ifs <;> norm_num

/-- Known answer: neighbours are coupled with strength `β`. -/
example (β : ℝ) (x : Fin 1 → ZMod 4) :
    fssGDTorusCoupling β x (x + Pi.single 0 1) = β := by
  unfold fssGDTorusCoupling
  exact ite_eq_left_iff.mpr fun hn => (hn ⟨0, Or.inl (by simp)⟩).elim

/-- Known answer: no self-coupling. -/
example (β : ℝ) (x : Fin 1 → ZMod 4) : fssGDTorusCoupling β x x = 0 := by
  unfold fssGDTorusCoupling
  refine ite_eq_right_iff.mpr fun hex => ?_
  exfalso
  obtain ⟨i, hi | hi⟩ := hex <;>
  · have := congrFun hi i
    simp only [sub_self, Pi.zero_apply, Pi.single_eq_same] at this
    exact absurd this (by decide : (0 : ZMod 4) ≠ 1)

/-- Known answer: zero spins, Dirac a priori measure and zero field give `Z = 1`. -/
example (β : ℝ) :
    fssGDGibbsIntegral (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ))
      (fssGDTorusCoupling β : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) → ℝ) 0 = 1 := by
  unfold fssGDGibbsIntegral
  simp

end Coelestis.CriticalPhenomena.Test
