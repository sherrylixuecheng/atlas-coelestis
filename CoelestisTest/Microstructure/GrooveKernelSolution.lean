import Coelestis.Microstructure.GrooveKernelSolution

/-!
Known answers for the kernel solution. A concrete non-vacuity witness for
`groove_solution_from_kernel` would need the normalized biharmonic heat kernel
(`4 K''' = x K`, mass one half on each side, decaying second derivative), which has
no closed form in Mathlib; the hypotheses are not vacuous but are not instantiated here.
-/

set_option autoImplicit false
open Coelestis.Microstructure

example (K : ℝ → ℝ) (B t x : ℝ) : grooveFromKernel K B 0 t x = 0 := by
  simp [grooveFromKernel, grooveProfile]

example (K : ℝ → ℝ) (s x : ℝ) :
    grooveFromKernel K 1 s 1 x = grooveProfile K s x := by
  simp [grooveFromKernel, grooveScale]

/-- The similarity length at `B t = 16` is `16^(1/4) = 2`, so the solution is the
profile rescaled by two. -/
example (K : ℝ → ℝ) (s x : ℝ) :
    grooveFromKernel K 16 s 1 x = 2 * grooveProfile K s (x / 2) := by
  have hScale : grooveScale 16 1 = 2 := by
    rw [grooveScale, mul_one,
      (show (16 : ℝ) = 2 ^ ((4 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  simp only [grooveFromKernel, hScale]

/-- At time zero the similarity length vanishes, so the solution is identically zero. -/
example (K : ℝ → ℝ) (B s x : ℝ) : grooveFromKernel K B s 0 x = 0 := by
  simp [grooveFromKernel, grooveScale, Real.zero_rpow]
