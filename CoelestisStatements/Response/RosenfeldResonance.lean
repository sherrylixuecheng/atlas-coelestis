import CoelestisStatements.Response.Rosenfeld
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# RS-14 · The resonant defect of the Rosenfeld sum with totalized division

`rosenfeld_rotation_eq_sum` assumes that the probe avoids every pole. With Lean's convention
`x / 0 = 0` both sides are still defined at a pole, and this file computes their difference for
nonzero frequency: it is minus one quarter of the sum of the rotatory strengths of the resonant
levels. The identity therefore holds at a resonance exactly when those strengths add to zero. This
is a statement about the totalized formula, not about a physical response, which diverges there.

Proof idea: at `e n - e g = ± ω` one of the two fractions vanishes by convention and the other
has denominator `± 2ω`; Hermiticity makes the two cases agree.

Not covered: damping and the adiabatic limit.
Catalogue id RS-14.

Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Response

open scoped BigOperators ComplexConjugate

/-- Exact defect of the Rosenfeld formula at arbitrary nonzero frequency. -/
theorem rosenfeld_resonant_defect {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → ℝ)
    (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (ω : ℝ) (hω : ω ≠ 0)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian) :
    (ω / 2) * (mixedDipoleResponseTrace e μ m g ω).im =
      ∑ n ∈ Finset.univ.erase g, (ω ^ 2 * rotatoryStrength μ m g n / ((e n - e g) ^ 2 - ω ^ 2) -
        if (e n - e g) ^ 2 = ω ^ 2 then rotatoryStrength μ m g n / 4 else 0) := by
  sorry

/-- At nonzero frequency the undamped formula holds exactly when the rotatory strengths of the
resonant levels add to zero. -/
theorem rosenfeld_formula_iff_resonant_strength_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℝ) (μ m : Fin 3 → Matrix ι ι ℂ) (g : ι) (ω : ℝ) (hω : ω ≠ 0)
    (hμ : ∀ a, (μ a).IsHermitian) (hm : ∀ a, (m a).IsHermitian) :
    ((ω / 2) * (mixedDipoleResponseTrace e μ m g ω).im =
      ∑ n ∈ Finset.univ.erase g, ω ^ 2 * rotatoryStrength μ m g n / ((e n - e g) ^ 2 - ω ^ 2)) ↔
    (∑ n ∈ Finset.univ.erase g,
      if (e n - e g) ^ 2 = ω ^ 2 then rotatoryStrength μ m g n else 0) = 0 := by
  sorry

end Coelestis.Response
