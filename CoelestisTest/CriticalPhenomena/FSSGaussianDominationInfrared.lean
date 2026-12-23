import Coelestis.CriticalPhenomena.FSSGaussianDominationInfrared

/-! CP-18 · Tests for the unconditional finite-volume infrared bounds.

Witness (reused from the `FSSGaussianDomination` test): box `(ZMod 2)^1`
(`L = 2` even), one spin component, the Dirac a priori measure on a one-point
spin space, zero spin map (bounded, measurable) and `β = 1`.  The bond bound is
applied to an arbitrary bond field `h`.  The mode bound is applied with the zero
mode, for which the weak eigenvalue equation holds with eigenvalue `4`; a
nonzero eigenmode would need an explicit enumeration of the oriented bonds of
`(ZMod 2)^1`, which is not attempted here. -/

set_option autoImplicit false

open MeasureTheory

namespace CoelestisTest.CriticalPhenomena

open Coelestis.CriticalPhenomena

/-- Non-vacuity of the bond second-moment bound, for every bond field `h`. -/
example (h : (Fin 1 → ZMod 2) → Fin 1 → ℝ) :
    (∫ ω, fssBondObservable (fun e : fssGDTorusBond 1 2 => e.1.1) (fun e => e.1.2)
        (fun ω x k => (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ)) (ω x) k)
        (fun e k => h e.1.2 k - h e.1.1 k) ω ^ 2
        ∂(fssGDGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ))
          (fssGDTorusCoupling 1))) ≤
      2 / 1 * ∑ e : fssGDTorusBond 1 2, ∑ k, (h e.1.2 k - h e.1.1 k) ^ 2 :=
  fssTorusGibbs_bondSecondMoment_le (d := 1) (L := 2) (N := 1) (by decide)
    (Measure.dirac ()) (σ := fun (_ : Unit) (_ : Fin 1) => (0 : ℝ)) measurable_const
    ⟨0, fun _ _ => by simp⟩ one_pos h

/-- Partial non-vacuity of the mode bound: zero mode, eigenvalue `4`. -/
example (k₀ : Fin 1) :
    (∫ ω, (∑ x, (0 : (Fin 1 → ZMod 2) → ℝ) x *
        (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ)) (ω x) k₀) ^ 2
        ∂(fssGDGibbsMeasure (Measure.dirac ()) (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ))
          (fssGDTorusCoupling 1))) ≤
      2 / 1 / 4 * ∑ x, (0 : (Fin 1 → ZMod 2) → ℝ) x ^ 2 :=
  fssTorusGibbs_modeSecondMoment_le (d := 1) (L := 2) (N := 1) (by decide)
    (Measure.dirac ()) (σ := fun (_ : Unit) (_ : Fin 1) => (0 : ℝ)) measurable_const
    ⟨0, fun _ _ => by simp⟩ one_pos k₀ 0 (by norm_num) (fun v => by simp)

/-- Known answer: with zero spins every bond observable vanishes. -/
example (h : (Fin 1 → ZMod 2) → Fin 1 → ℝ) (ω : (Fin 1 → ZMod 2) → Unit) :
    fssBondObservable (fun e : fssGDTorusBond 1 2 => e.1.1) (fun e => e.1.2)
      (fun ω x k => (fun (_ : Unit) (_ : Fin 1) => (0 : ℝ)) (ω x) k)
      (fun e k => h e.1.2 k - h e.1.1 k) ω = 0 := by
  simp [fssBondObservable]

/-- Known answer: neighbours on the periodic box are coupled with strength `β`. -/
example (β : ℝ) (x : Fin 1 → ZMod 4) :
    fssGDTorusCoupling β x (x + Pi.single 0 1) = β := by
  unfold fssGDTorusCoupling
  exact ite_eq_left_iff.mpr fun hn => (hn ⟨0, Or.inl (by simp)⟩).elim

end CoelestisTest.CriticalPhenomena
