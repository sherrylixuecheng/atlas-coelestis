import Coelestis.SoftMatter.EntropicSpring1D

/-! Tests for `Coelestis.SoftMatter.EntropicSpring1D`. -/

set_option autoImplicit false

namespace CoelestisTest.SoftMatter

open Finset Coelestis.SoftMatter

/-- Known answer: a fully stretched two-link chain has extension `2b`. -/
example (b : ℝ) : chainExtension 2 b (fun _ => true) = 2 * b := by
  simp [chainExtension, linkSign]
  ring

/-- Known answer: without force the partition function counts all `2^N` conformations. -/
example (N : ℕ) (b kT : ℝ) : chainPartition N b 0 kT = 2 ^ N := by
  rw [chainPartition_eq]
  simp

/-- Known answer: without force the mean extension vanishes. -/
example (N : ℕ) (b kT : ℝ) : meanExtension N b 0 kT = 0 := by
  rw [meanExtension_eq]
  simp

/-- Known answer: a four-link chain has `C(4,2) = 6` conformations of zero extension. -/
example : #{s : Fin 4 → Bool | #{k | s k = true} = 2} = 6 := by
  rw [count_forward_links]
  rfl

/-- A single link (N = 1, b = 1, kT = 1): `⟨x⟩ = tanh f`, bounded by the contour length. -/
example (f : ℝ) : |meanExtension 1 1 f 1| < 1 := by
  rw [meanExtension_eq]
  simpa using Real.abs_tanh_lt_one f

/-- Spring constant at room temperature in reduced units: `N = 10`, `b = 1`, `kT = 2`
gives `d⟨x⟩/df = 5` at zero force. -/
example : HasDerivAt (fun f => meanExtension 10 1 f 2) 5 0 := by
  have h := meanExtension_hasDerivAt_zero 10 1 2
  norm_num at h
  exact h

end CoelestisTest.SoftMatter
