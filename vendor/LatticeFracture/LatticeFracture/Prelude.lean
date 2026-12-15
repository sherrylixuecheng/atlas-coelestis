import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-- `field_simp` followed by `ring` when something is left to do. -/
macro "field_ring" : tactic =>
  `(tactic| first | (field_simp; ring) | field_simp | ring)
