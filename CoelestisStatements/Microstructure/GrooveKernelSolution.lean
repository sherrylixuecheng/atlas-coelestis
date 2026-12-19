import CoelestisStatements.Microstructure.GrooveKernelProfile

/-!
# MK-22 · Nonhomogeneous half-line solution from a normalized kernel

The self-similar scaling preserves the prescribed derivative at zero.
Kernel decay supplies both far-field decay and the initial condition,
including the endpoint where the similarity coordinate remains zero.
-/

set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
namespace Coelestis.Microstructure

noncomputable def grooveFromKernel (K : ℝ → ℝ) (B s t x : ℝ) : ℝ :=
  grooveScale B t * grooveProfile K s (x / grooveScale B t)

theorem groove_solution_from_kernel {K : ℝ → ℝ} (hc : ContDiff ℝ 2 K)
    (hi : Integrable K) (hm : Integrable (fun y => y * K y)) (hzero : deriv K 0 = 0)
    (hmass : grooveTail K 0 = 1/2)
    (hode : ∀ x, HasDerivAt (deriv (deriv K)) (x * K x / 4) x)
    (hdecay : Tendsto (deriv (deriv K)) atTop (𝓝 0)) {B : ℝ}
    (hB : 0 < B) (s : ℝ) : GrooveSolution B s (grooveFromKernel K B s) := by
  sorry

end Coelestis.Microstructure
