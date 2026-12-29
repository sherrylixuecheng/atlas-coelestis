import Coelestis.GeneralRelativity.NullCutScreenMetricArea

/-!
# Tests for GR-27 screen-metric area density

Known answers for the screen expansion, a Jacobi-formula check on a scaled
2 × 2 metric, and a witness that the hypotheses of
`null_cut_area_le_of_screen_metric` hold together for a static unit screen.
-/

set_option autoImplicit false

open Set MeasureTheory Matrix

namespace CoelestisTest.GeneralRelativity

open Coelestis.GeneralRelativity

/-- Known answer: the unit 2 × 2 screen growing at unit rate has expansion `½ tr 1 = 1`. -/
example : screenExpansion (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 = 1 := by
  simp [screenExpansion]

/-- Known answer: the static screen has zero expansion. -/
example : screenExpansion (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 = 0 := by
  simp [screenExpansion]

/-- Jacobi check: `h(r) = (1 + r) • 1` on `Fin 2` has `det h = (1 + r)²` with derivative `2` at `r = 0`. -/
example : HasDerivAt (fun r : ℝ => ((1 + r) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det) 2 0 := by
  have hDiff : ∀ i j : Fin 2, HasDerivAt (fun r : ℝ => ((1 + r) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j)
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j) 0 := by
    intro i j
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
  have hJ := screen_det_hasDerivAt (fun r : ℝ => (1 + r) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) 1 0 hDiff
    (by simp)
  simpa [Matrix.trace_fin_two] using hJ

/-- Witness: a static unit screen on a one-point label space satisfies every hypothesis. -/
example : (∫ _x : Unit, Real.sqrt ((1 : Matrix (Fin 2) (Fin 2) ℝ)).det
      ∂(Measure.dirac ())) ≤
    ∫ _x : Unit, Real.sqrt ((1 : Matrix (Fin 2) (Fin 2) ℝ)).det ∂(Measure.dirac ()) :=
  null_cut_area_le_of_screen_metric (Measure.dirac ())
    (fun _ _ => (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (fun _ => 1) (m := 2) two_pos
    (fun _ => zero_le_one)
    (fun _ s _ => hasDerivAt_const s 0)
    (fun _ s _ => by norm_num)
    (fun _ _ _ => continuousOn_const)
    (fun _ s _ _ _ => hasDerivAt_const s _)
    (fun _ _ _ => by simp)
    (fun _ _ _ => by simp [screenExpansion])
    (integrable_const _) (integrable_const _)

end CoelestisTest.GeneralRelativity
