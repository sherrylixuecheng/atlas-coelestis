import Coelestis.QuantumFieldTheory.SmearedHaagBoundary

set_option autoImplicit false

open Filter MeasureTheory
open scoped Topology

namespace Coelestis.QuantumFieldTheory

example (a b : ℂ) (ha : Tendsto (fun _ : ℕ => (2 : ℂ)) atTop (𝓝 a))
    (hb : Tendsto (fun _ : ℕ => (2 : ℂ)) atTop (𝓝 b)) : a = b := by
  refine haag_smeared_boundary_unique (Measure.dirac (0 : ℝ)) (atTop : Filter ℕ) Set.univ
    (fun _ => 2) (fun _ => 2) (fun _ _ => 0) (fun _ => 1) a b
    (by intro x hx; rfl) (by simp) ?_ ?_
  · simpa using ha
  · simpa using hb

end Coelestis.QuantumFieldTheory
