import Coelestis.CriticalPhenomena.FSSMeasureReflection

/-!
# Tests for CP-18 · reflection positivity of the O(N) Gibbs integral

Witnesses that the hypotheses of the main theorems can hold together, and known-answer
checks of the definitions.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena.Test

/-- Known answer: the reflection `x ↦ -1 - x` on `ZMod 4` sends `0` to `3` and `1` to `2`. -/
example : fssTorusReflect (d := 1) (L := 4) 0 (fun _ => 0) = fun _ => 3 := by decide

example : fssTorusReflect (d := 1) (L := 4) 0 (fun _ => 1) = fun _ => 2 := by decide

/-- Known answer: neighbouring sites carry the coupling `β`. -/
example (β : ℝ) :
    fssTorusCoupling (d := 1) (L := 4) β (fun _ => 0) (fun _ => 1) = β := by
  unfold fssTorusCoupling
  rw [ite_eq_left_iff]
  intro hn
  exact absurd ⟨0, Or.inl (by decide)⟩ hn

/-- Known answer: sites at distance two on `ZMod 4` are not coupled. -/
example (β : ℝ) :
    fssTorusCoupling (d := 1) (L := 4) β (fun _ => 0) (fun _ => 2) = 0 := by
  unfold fssTorusCoupling
  rw [ite_eq_right_iff]
  intro hadj
  exact absurd hadj (by decide)

/-- Known answer: under a point mass, with no kernel and `A = 0`, the reflection form of
the constant `1` is `1`. -/
example : fssRPForm (Measure.dirac ()) (fun _ => 0) (fun (_ : Fin 0) _ => (0 : ℝ))
    (fun _ => 1) (fun _ => 1) = 1 := by
  simp [fssRPForm]

/-- Known answer: a single trivial spin with zero field has Gibbs integral `1`. -/
example : fssGibbsIntegral (V := Fin 2) (Measure.dirac ()) (N := 1) (fun _ _ => 0)
    (fun _ _ => 1) (fun _ _ => 0) = 1 := by
  simp [fssGibbsIntegral]

/-- Witness: all hypotheses of the torus theorem hold together, for unit spins `±1` on
`ZMod 4` with the uniform a priori measure on `Bool` and a nonzero field. -/
example :
    fssGibbsIntegral (Measure.count : Measure Bool) (fun s (_ : Fin 1) => if s then (1 : ℝ) else -1)
        (fssTorusCoupling (d := 1) (L := 4) 1) (fun (x : Fin 1 → ZMod 4) (_ : Fin 1) => ((x 0).val : ℝ)) ^ 2 ≤
      fssGibbsIntegral (Measure.count : Measure Bool) (fun s (_ : Fin 1) => if s then (1 : ℝ) else -1)
          (fssTorusCoupling 1)
          (fssReflectFieldLeft (fssTorusReflect 0) (fun (x : Fin 1 → ZMod 4) => 2 * (x 0).val < 4)
            (fun (x : Fin 1 → ZMod 4) (_ : Fin 1) => ((x 0).val : ℝ))) *
        fssGibbsIntegral (Measure.count : Measure Bool) (fun s (_ : Fin 1) => if s then (1 : ℝ) else -1)
          (fssTorusCoupling 1)
          (fssReflectFieldRight (fssTorusReflect 0) (fun (x : Fin 1 → ZMod 4) => 2 * (x 0).val < 4)
            (fun (x : Fin 1 → ZMod 4) (_ : Fin 1) => ((x 0).val : ℝ))) :=
  fssTorusGibbs_reflection_sq_le (L := 4) ⟨2, rfl⟩ 0 _ (measurable_of_finite _)
    ⟨1, fun s _ => by cases s <;> simp⟩ zero_le_one _

/-- Witness: the abstract Cauchy–Schwarz inequality applies to a genuinely nonconstant
kernel on a two-point space. -/
example (F G : Bool → ℝ) :
    fssRPForm (Measure.count : Measure Bool) (fun x => if x then 1 else 0)
        (fun (_ : Fin 1) x => if x then 1 else -1) F G ^ 2 ≤
      fssRPForm Measure.count (fun x => if x then 1 else 0)
          (fun (_ : Fin 1) x => if x then 1 else -1) F F *
        fssRPForm Measure.count (fun x => if x then 1 else 0)
          (fun (_ : Fin 1) x => if x then 1 else -1) G G :=
  fssRPForm_sq_le (measurable_of_finite _) ⟨1, fun x => by cases x <;> simp⟩
    (fun _ => measurable_of_finite _) ⟨1, fun _ x => by cases x <;> simp⟩
    (Integrable.of_finite) (Integrable.of_finite)

end Coelestis.CriticalPhenomena.Test
