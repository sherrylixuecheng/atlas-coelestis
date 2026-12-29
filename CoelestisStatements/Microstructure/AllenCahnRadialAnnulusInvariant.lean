import CoelestisStatements.Microstructure.AllenCahnRadialAnnulusBarrier
import CoelestisStatements.Microstructure.AllenCahnMovingInterval

/-!
# MK-14 · Invariant pure-phase interval for clipped radial Allen–Cahn

The clipped cubic reaction vanishes at every value outside the
physical interval from minus one to one. At a positive excursion of
either signed excess, the existing moving-interval comparison theorem
therefore applies with zero reaction coefficient and with the radial
drift `m/x`. Classical solutions with initial and boundary values in
the phase interval stay there. They consequently satisfy the original
radial Allen–Cahn equation.

The result applies to an existing classical solution on a fixed positive
annulus. Establishing such a solution is a separate existence step.
For the sharp-interface setting see Evans, Soner and Souganidis (1992),
`evans1992phase`, doi:10.1002/cpa.3160450903.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set

namespace Coelestis.Microstructure

/-- The physical-coordinate radial residual with only the cubic reaction clipped. -/
noncomputable def allenCahnAnnulusClippedResidual (ε m : ℝ) (u : ℝ × ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  let z := max (-1) (min 1 (u (t, x)))
  deriv (fun s => u (s, x)) t -
    (deriv (deriv (fun y => u (t, y))) x + m / x * deriv (fun y => u (t, y)) x +
      1 / ε ^ 2 * (z - z ^ 3))

/-- The pure-phase interval is invariant for the clipped classical equation,
and on that interval the physical equation follows. -/
theorem allenCahn_annulus_clipped_invariant (u : ℝ × ℝ → ℝ) (ε a b m T : ℝ)
    (ha : 0 < a) (hab : a < b) (hT : 0 < T)
    (hu : Continuous u)
    (huTime : ∀ x, Differentiable ℝ (fun t => u (t, x)))
    (huSpace : ∀ t, Differentiable ℝ (fun x => u (t, x)))
    (huSecond : ∀ t, Differentiable ℝ (deriv (fun x => u (t, x))))
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b,
      allenCahnAnnulusClippedResidual ε m u t x = 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, |u (t, a)| ≤ 1 ∧ |u (t, b)| ≤ 1)
    (hInitial : ∀ x ∈ Icc a b, |u (0, x)| ≤ 1) :
    (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Icc a b, |u (t, x)| ≤ 1) ∧
    ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ioo a b, allenCahnAnnulusResidual ε m u t x = 0 := by
  sorry

end Coelestis.Microstructure
