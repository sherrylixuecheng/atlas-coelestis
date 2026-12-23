import Coelestis.GeneralRelativity.NullCutAreaEquality

set_option autoImplicit false

open Coelestis.GeneralRelativity

open MeasureTheory

example : (fun _ : Unit => (0 : ℝ)) =ᵐ[Measure.dirac ()] 0 := by
  have h := null_cut_area_eq_iff_ae (Measure.dirac ()) (Measure.dirac ())
    (fun _ => (2 : ℝ)) (fun _ => (2 : ℝ)) (fun _ => 0)
    (integrable_const _) (integrable_const _) (integrable_const _)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl)
  exact (h.mp (by simp)).2

/-- Equal total area with a later density that differs from the earlier one off the
support of the reference measure `δ_true` and a new-generator density that is nonzero
off the support of `δ_true`: the theorem yields agreement only almost everywhere,
although `later false = 7 ≠ 1 = first false` and `new false = 5 ≠ 0`. -/
example :
    (fun b : Bool => if b then (2 : ℝ) else 7) =ᵐ[Measure.dirac true]
        (fun b : Bool => if b then (2 : ℝ) else 1) ∧
      (fun b : Bool => if b then (0 : ℝ) else 5) =ᵐ[Measure.dirac true] 0 := by
  have hint : ∀ (f : Bool → ℝ), Integrable f (Measure.dirac true) :=
    fun _ => Integrable.of_finite
  refine (null_cut_area_eq_iff_ae (Measure.dirac true) (Measure.dirac true)
    (fun b : Bool => if b then (2 : ℝ) else 1) (fun b : Bool => if b then (2 : ℝ) else 7)
    (fun b : Bool => if b then (0 : ℝ) else 5) (hint _) (hint _) (hint _)
    (Filter.Eventually.of_forall fun b => by cases b <;> norm_num)
    (Filter.Eventually.of_forall fun b => by cases b <;> norm_num)).mp ?_
  simp [integral_dirac]

/-- Known answer: a strict gain of new area (`new true = 1`) breaks the area equality,
`∫ first = 2 ≠ 3 = ∫ later + ∫ new`. -/
example :
    ¬ ((∫ b, (if b then (2 : ℝ) else 1) ∂Measure.dirac true) =
      (∫ b, (if b then (2 : ℝ) else 7) ∂Measure.dirac true) +
        ∫ b, (if b then (1 : ℝ) else 0) ∂Measure.dirac true) := by
  intro hArea
  have hint : ∀ (f : Bool → ℝ), Integrable f (Measure.dirac true) :=
    fun _ => Integrable.of_finite
  have h := ((null_cut_area_eq_iff_ae (Measure.dirac true) (Measure.dirac true)
    (fun b : Bool => if b then (2 : ℝ) else 1) (fun b : Bool => if b then (2 : ℝ) else 7)
    (fun b : Bool => if b then (1 : ℝ) else 0) (hint _) (hint _) (hint _)
    (Filter.Eventually.of_forall fun b => by cases b <;> norm_num)
    (Filter.Eventually.of_forall fun b => by cases b <;> norm_num)).mp hArea).2
  rw [Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure] at h
  norm_num at h
