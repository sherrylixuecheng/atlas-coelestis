import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# DF-18 · Harriman phases for an arbitrary, nonseparable density

Let `ν` be the probability measure `ρ/N` on any space, for instance `ℝ³`, and let `F` be a real
function whose distribution under `ν` is uniform on `(0,1]`; for a density on `ℝ³` take the
cumulative distribution of its first marginal. The phases `exp(2π i k F)`, `k ∈ ℤ`, are
orthonormal in `L²(ν)`. Equivalently the orbitals `√(ρ/N) exp(2π i k F)` are orthonormal for the
base measure, and any `N` of them have summed density `ρ`. No product structure of `ρ` is used,
in contrast to DF-31.

Proof sketch: push the overlap forward to `(0,1]` and integrate an exponential.
Not covered here: H¹ regularity and the kinetic bound, and the Slater determinant.
Catalogue id: DF-18. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open MeasureTheory Set

/-- The phase `exp(2π i k F(x))`. -/
noncomputable def cumulativePhase {X : Type*} (F : X → ℝ) (k : ℤ) (x : X) : ℂ :=
  Complex.exp (((2 * Real.pi * k * F x : ℝ) : ℂ) * Complex.I)

/-- Overlaps of the phases for a function with uniform distribution. -/
theorem cumulativePhase_overlap {X : Type*} [MeasurableSpace X] (ν : Measure X) (F : X → ℝ)
    (hF : AEMeasurable F ν) (hUniform : ν.map F = volume.restrict (Ioc (0 : ℝ) 1)) (k l : ℤ) :
    (∫ x, star (cumulativePhase F k x) * cumulativePhase F l x ∂ν) = if k = l then 1 else 0 := by
  sorry

/-- Any finite set of phase orbitals built on `√(ρ/N)` has summed density `ρ`. -/
theorem cumulativePhase_density {X : Type*} (F : X → ℝ) (ρ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x)
    (S : Finset ℤ) (hS : 0 < S.card) (x : X) :
    ∑ k ∈ S, ‖((Real.sqrt (ρ x / S.card) : ℝ) : ℂ) * cumulativePhase F k x‖ ^ 2 = ρ x := by
  sorry

end Coelestis.DFT
