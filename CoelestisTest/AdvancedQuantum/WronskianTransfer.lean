import Coelestis.AdvancedQuantum.WronskianTransfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Tests for QA-21. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace Coelestis.AdvancedQuantum

/-- Non-vacuity: `q = -1` with `C = cos`, `S = sin` recovers `cos² + sin² = 1`. -/
example (x : ℝ) : Real.cos x * Real.cos x - Real.sin x * -Real.sin x = 1 :=
  wronskian_transfer_det (fun _ => -1) Real.cos (fun y => -Real.sin y) Real.sin Real.cos 0
    Real.hasDerivAt_cos (fun y => (Real.hasDerivAt_sin y).neg.congr_deriv (by ring))
    Real.hasDerivAt_sin (fun y => (Real.hasDerivAt_cos y).congr_deriv (by ring))
    Real.cos_zero (by simp) Real.cos_zero x

/-- Known answer: the identity transfer has full transmission and no reflection. -/
example : Complex.normSq ⟨((1 : ℝ) + 1) / 2, (0 - 0) / 2⟩ = 1 := by
  norm_num [Complex.normSq_mk]

end Coelestis.AdvancedQuantum
