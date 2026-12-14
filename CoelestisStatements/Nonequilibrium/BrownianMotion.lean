import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# NE-02 · Einstein theory of Brownian motion (statement)

**Theory.** Einstein (1905) showed that the displacement of a suspended particle undergoing
Brownian motion obeys the diffusion equation `∂ₜ p = D ∂ₓ² p`, whose solution starting from a
particle at the origin is the Gaussian kernel `p(x, t) = exp(−x²/(4Dt)) / √(4πDt)`. Its second
moment gives the mean-square displacement `⟨x²⟩ = 2 D t` along one axis, and `⟨r²⟩ = 6 D t` in
three dimensions: the displacement grows like `√t`, not like `t`.

**Setting.** Continuum, one spatial dimension and `d`-dimensional Euclidean space
`EuclideanSpace ℝ (Fin d)` with its Lebesgue measure. The diffusion coefficient `D > 0` and the
time `t > 0` are explicit hypotheses. The statements are: the kernel is positive and solves the
diffusion equation (as a pointwise derivative in `t` and a second derivative in `x`); it has total
mass `1` and mean `0`; its second moment is `2Dt`; in `d` dimensions the mass is `1` and the
second moment of `‖r‖` is `2dDt`, so `6Dt` for `d = 3`.

**Not covered here.** The derivation of the diffusion equation from a random walk or from the
osmotic-pressure argument; the Stokes–Einstein relation `D = k_B T / (6 π η a)` (the vendored
FormalChem `StokesEinstein` file takes `⟨x²⟩ = 2Dt` as a definition, while here it is derived
from the kernel); the initial condition `p(·, t) → δ` as `t → 0`; uniqueness of the solution of
the diffusion equation; the diffusion equation in `d` dimensions (only mass and second moment are
stated there); the probabilistic Wiener process (Mathlib, entry NE-05).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Nonequilibrium/BrownianMotion.lean` under the same names.
Catalogue id NE-02.
-/

namespace Coelestis.Nonequilibrium

open Real MeasureTheory ProbabilityTheory

/-- The one-dimensional diffusion (heat) kernel
`p(x, t) = exp(−x² / (4 D t)) / √(4 π D t)`: the probability density of the displacement `x` of a
Brownian particle with diffusion coefficient `D` after time `t`, started at the origin. -/
noncomputable def heatKernel (D t x : ℝ) : ℝ :=
  Real.exp (-x ^ 2 / (4 * D * t)) / Real.sqrt (4 * π * D * t)

/-- The `d`-dimensional diffusion kernel
`p(r, t) = exp(−‖r‖² / (4 D t)) / (4 π D t)^{d/2}` on Euclidean space `ℝ^d` (written with
`(√(4 π D t))^d`). For `d = 3` this is the density of the displacement of a Brownian particle in
space. -/
noncomputable def heatKernelEuclid (d : ℕ) (D t : ℝ) (r : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖r‖ ^ 2 / (4 * D * t)) / Real.sqrt (4 * π * D * t) ^ d

/-- The diffusion kernel is a strictly positive function. -/
theorem heatKernel_pos {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) : 0 < heatKernel D t x := by
  sorry

/-- **Diffusion equation.** For `D > 0` and `t > 0` the kernel is twice continuously
differentiable in `x` and solves Fick's second law `∂ₜ p = D ∂ₓ² p` at every point `(x, t)`. -/
theorem heatKernel_diffusion_equation {D t : ℝ} (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    ContDiff ℝ 2 (heatKernel D t) ∧
      HasDerivAt (fun s => heatKernel D s x) (D * deriv (deriv (heatKernel D t)) x) t := by
  sorry

/-- **Normalization.** The kernel has total mass `1`: the particle is somewhere on the line. -/
theorem heatKernel_integral {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x, heatKernel D t x = 1 := by
  sorry

/-- **No drift.** The mean displacement `⟨x⟩` is `0`. -/
theorem heatKernel_mean {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x, x * heatKernel D t x = 0 := by
  sorry

/-- **Einstein's mean-square displacement.** In one dimension `⟨x²⟩ = 2 D t`. -/
theorem heatKernel_msd {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ x, x ^ 2 * heatKernel D t x = 2 * D * t := by
  sorry

/-- **Normalization in `d` dimensions.** The `d`-dimensional kernel has total mass `1`. -/
theorem heatKernelEuclid_integral (d : ℕ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ r, heatKernelEuclid d D t r = 1 := by
  sorry

/-- **Mean-square displacement in `d` dimensions.** `⟨‖r‖²⟩ = 2 d D t`. -/
theorem heatKernelEuclid_msd (d : ℕ) {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ r, ‖r‖ ^ 2 * heatKernelEuclid d D t r = 2 * d * D * t := by
  sorry

/-- **Einstein's mean-square displacement in space.** In three dimensions `⟨r²⟩ = 6 D t`. -/
theorem heatKernel3_msd {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    ∫ r, ‖r‖ ^ 2 * heatKernelEuclid 3 D t r = 6 * D * t := by
  sorry

end Coelestis.Nonequilibrium
