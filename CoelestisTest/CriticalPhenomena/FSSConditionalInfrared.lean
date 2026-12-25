import Coelestis.CriticalPhenomena.FSSConditionalInfrared

/-!
# Tests for CP-39

The two-site graph gives a positive eigenmode with an exact bond observable.
A probability law supported on aligned spins witnesses Gaussian domination with
that same nonzero mode and test field, and both second-moment theorems are
applied to it. The law is degenerate (the bond observable vanishes on it); a
Rademacher law on `±mode` would give a non-zero observable via Hoeffding's lemma
but is not attempted here.
-/

set_option autoImplicit false

open Coelestis.CriticalPhenomena
open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

private def tail : Unit → Bool := fun _ => false
private def head : Unit → Bool := fun _ => true

private def mode (x : Bool) : ℝ := if x then 1 else -1

/-- The antisymmetric mode of the two-site, one-bond graph has eigenvalue 2. -/
private theorem mode_eigen (v : Bool → ℝ) :
    (∑ e, (mode (head e) - mode (tail e)) * (v (head e) - v (tail e))) =
      2 * ∑ x, mode x * v x := by
  simp [tail, head, mode]
  ring

example : fssBondObservable tail head (fun (_ : Unit) x (_ : Unit) => mode x)
    (fun e _ => mode (head e) - mode (tail e)) () = 4 := by
  norm_num [fssBondObservable, tail, head, mode]

/-- Known answer: the squared bond norm of the mode gradient is `2² = 4`. -/
example : (fssBondNormSq (fun e (_ : Unit) => mode (head e) - mode (tail e)) : ℝ) = 4 := by
  show (∑ e : Unit, ∑ _k : Unit, (mode (head e) - mode (tail e)) ^ 2 : ℝ) = 4
  norm_num [tail, head, mode]

/-- Gaussian domination holds for the aligned-spin law with the nonzero mode field. -/
private theorem domination :
    HasSubgaussianMGF
      (fssBondObservable tail head (fun (_ : Unit) (_ : Bool) (_ : Unit) => (1 : ℝ))
        (fun e (_ : Unit) => mode (head e) - mode (tail e)))
      (1 * fssBondNormSq (fun e (_ : Unit) => mode (head e) - mode (tail e)))
      (Measure.dirac ()) := by
  have hZero : fssBondObservable tail head (fun (_ : Unit) (_ : Bool) (_ : Unit) => (1 : ℝ))
        (fun e (_ : Unit) => mode (head e) - mode (tail e)) = fun _ => 0 := by
    funext ω
    simp [fssBondObservable]
  rw [hZero]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simp
  · rw [mgf_const, mul_zero, Real.exp_zero]
    exact Real.one_le_exp (by positivity)

/-- Witness for `fssBondSecondMoment_le`: the bound is `1 · 4`. -/
example :
    (∫ ω, fssBondObservable tail head (fun (_ : Unit) (_ : Bool) (_ : Unit) => (1 : ℝ))
        (fun e (_ : Unit) => mode (head e) - mode (tail e)) ω ^ 2 ∂(Measure.dirac ())) ≤
      ((1 : ℝ≥0) : ℝ) * ∑ e, ∑ k : Unit, (fun e (_ : Unit) => mode (head e) - mode (tail e)) e k ^ 2 :=
  fssBondSecondMoment_le tail head _ _ 1 domination

/-- Witness for `fssModeSecondMoment_le` with eigenvalue `2`, the antisymmetric
mode and `invJ = 1`: all hypotheses hold together. -/
example :
    (∫ ω, (∑ x, mode x * (fun (_ : Unit) (_ : Bool) => (1 : ℝ)) ω x) ^ 2 ∂(Measure.dirac ())) ≤
      ((1 : ℝ≥0) : ℝ) / 2 * ∑ x, mode x ^ 2 :=
  fssModeSecondMoment_le tail head (fun _ _ => 1) mode 1 (by norm_num) mode_eigen domination

/-! Torus Gibbs corollaries. Witness: box `(ZMod 2)^1` (`L = 2` even), one spin
component, the Dirac a priori measure on a one-point spin space, zero spin map and `β = 1`.
The mode bound uses the zero mode (weak eigenvalue equation with eigenvalue `4`). -/

section TorusGibbs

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

end TorusGibbs
