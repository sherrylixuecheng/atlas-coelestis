import Coelestis.CriticalPhenomena.FSSConditionalInfrared

/-!
# Tests for CP-39

The two-site graph gives a positive eigenmode with an exact bond observable.
A probability law supported on aligned spins witnesses Gaussian domination with
that same nonzero mode and test field.
-/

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

/-- A nonzero test field and positive eigenvalue with a probability law
supported on aligned spins satisfy the hypotheses simultaneously. -/
example :
    letI : MeasurableSpace Unit := ⊤
    let μ : Measure Unit := Measure.dirac ()
    let spin : Unit → Bool → ℝ := fun _ _ => 1
    let field : Unit → Unit → ℝ := fun e _ => mode (head e) - mode (tail e)
    (∀ v : Bool → ℝ,
      (∑ e, (mode (head e) - mode (tail e)) * (v (head e) - v (tail e))) =
        2 * ∑ x, mode x * v x) ∧
    HasSubgaussianMGF (fssBondObservable tail head (fun ω x (_ : Unit) => spin ω x) field)
      (1 * fssBondNormSq field) μ := by
  dsimp only
  refine ⟨mode_eigen, ?_⟩
  have hZero : fssBondObservable tail head (fun (_ : Unit) (_ : Bool) (_ : Unit) => 1)
        (fun e (_ : Unit) => mode (head e) - mode (tail e)) = fun _ => 0 := by
    funext ω
    simp [fssBondObservable]
  rw [hZero]
  refine ⟨fun t => ?_, fun t => ?_⟩
  · simp
  · rw [mgf_const, mul_zero, Real.exp_zero]
    exact Real.one_le_exp (by positivity)
