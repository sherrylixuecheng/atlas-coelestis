import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import CoelestisStatements.Microstructure.AllenCahnRadialAnnulusBarrier

/-!
# MK-14 · Radial drift conjugation and homogeneous Dirichlet lifting

On a positive annulus put `u(t,x)=f(x)+x^{-m/2}v(t,x)`, where the
time-independent lift `f` takes the prescribed pure-phase endpoint
values. The first spatial derivative of `v` cancels. The conjugated
equation has the one-dimensional heat operator, the potential
`m(2-m)/(4x^2)`, and an explicit forcing from the background and the
cubic reaction. The physical Dirichlet values become homogeneous
Dirichlet values for `v`. Initial data matching `f` become zero
initial data for `v`.

This is an exact classical residual and data transformation for the
radial Allen–Cahn equation used in the local MK-14 annulus results
(Evans, Soner and Souganidis 1992, `evans1992phase`,
doi:10.1002/cpa.3160450903). The homogeneous linear interval heat
theorem from PDEAtlas is a prospective linear input. Classical
existence for the transformed nonlinear forced equation remains a
separate problem.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set
open scoped Topology

namespace Coelestis.Microstructure

/-- Recover the physical field from the time-independent lift and the
homogeneous Dirichlet unknown. -/
noncomputable def allenCahnAnnulusLift (m : ℝ) (f : ℝ → ℝ) (v : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  f p.2 + p.2 ^ (-m / 2) * v p

/-- The lower-order source for the one-dimensional conjugated heat equation. -/
noncomputable def allenCahnAnnulusLiftSource (ε m : ℝ) (f : ℝ → ℝ)
    (x z : ℝ) : ℝ :=
  let w := x ^ (-m / 2)
  let u := f x + w * z
  m * (2 - m) / (4 * x ^ 2) * z +
    (deriv (deriv f) x + m / x * deriv f x + 1 / ε ^ 2 * (u - u ^ 3)) / w

/-- At a positive radius the radial residual is the nonzero weight times
the forced one-dimensional heat residual. -/
theorem allenCahn_annulus_lift_residual (ε m t x : ℝ)
    (f : ℝ → ℝ) (v : ℝ × ℝ → ℝ) (hx : 0 < x)
    (hf : Differentiable ℝ f) (hfSecond : DifferentiableAt ℝ (deriv f) x)
    (hvTime : DifferentiableAt ℝ (fun s : ℝ => v (s, x)) t)
    (hvSpace : Differentiable ℝ (fun y : ℝ => v (t, y)))
    (hvSecond : DifferentiableAt ℝ (deriv (fun y : ℝ => v (t, y))) x) :
    allenCahnAnnulusResidual ε m (allenCahnAnnulusLift m f v) t x =
      x ^ (-m / 2) *
        (deriv (fun s : ℝ => v (s, x)) t -
          deriv (deriv (fun y : ℝ => v (t, y))) x -
          allenCahnAnnulusLiftSource ε m f x (v (t, x))) := by
  sorry

/-- Pure-phase Dirichlet values and the lifted initial profile correspond
exactly to homogeneous Dirichlet and zero initial values. -/
theorem allenCahn_annulus_lift_data (a b m t : ℝ) (f : ℝ → ℝ)
    (v : ℝ × ℝ → ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hLeft : f a = -1) (hRight : f b = 1) :
    let u := allenCahnAnnulusLift m f v
    ((u (t, a) = -1 ∧ u (t, b) = 1) ↔ (v (t, a) = 0 ∧ v (t, b) = 0)) ∧
      ∀ x ∈ Icc a b, (u (0, x) = f x ↔ v (0, x) = 0) := by
  sorry

end Coelestis.Microstructure
