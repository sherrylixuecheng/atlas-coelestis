import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# KN-30 · Integrated rate laws for second-order kinetics

**Theory.** Two textbook second-order rate laws in a closed, isothermal, well-mixed batch
system at constant volume, written as ordinary differential equations in time.

* *Equal reactants*, `2 A → P`, with the IUPAC rate of reaction `v = -(1/2) d[A]/dt = k [A]²`,
  that is `d[A]/dt = -2 k [A]²`. The integrated law is `1/[A] = 1/[A]₀ + 2 k t`, with the
  explicit solution `[A](t) = [A]₀ / (1 + 2 k [A]₀ t)`. (Texts that write `d[A]/dt = -k [A]²`
  obtain `1/[A] = 1/[A]₀ + k t`; that is the case `k ↦ k/2` here.)
* *Two reactants*, `A + B → P`, with `d[A]/dt = d[B]/dt = -k [A][B]`. Then `[B] - [A]` is
  conserved, and the integrated law is `ln([B][A]₀ / ([A][B]₀)) = ([B]₀ - [A]₀) k t`. The
  explicit solution for `[A]₀ ≠ [B]₀` is
  `[A](t) = [A]₀ ([B]₀ - [A]₀) / ([B]₀ e^{([B]₀ - [A]₀) k t} - [A]₀)` and
  `[B](t) = [A](t) + [B]₀ - [A]₀`.

**Setting and assumptions.** Mass-action rate laws with a constant rate coefficient `k` are
the hypotheses `hRate…` (a function with the stated derivative at every `t ≥ 0`). Positivity
of the concentrations on `t ≥ 0` is the explicit hypothesis `hPos…`; it is needed to divide by
and take logarithms of concentrations. No sign of `k` is assumed. The explicit solutions are
stated wherever their denominator is nonzero (hypothesis `hDen`).

**Version.** Forward in time on `[0, ∞)` only: the integrated laws hold for every positive
solution, which gives uniqueness of the positive solution of `2 A → P`
(`secondOrder_unique`). For `A + B → P` the integrated law determines the solution through the
conserved difference; this file states the law and that the explicit pair solves the system.

**Proof sketch.** `1/[A] - 2 k t` and `ln [B] - ln [A] - ([B]₀ - [A]₀) k t` have zero derivative
on `[0, ∞)` (using `[B] - [A] = [B]₀ - [A]₀`), so they are constant by the mean value theorem.

**Not covered.** Reversible reactions, non-isothermal or open systems, variable volume, rate
laws with orders other than one in each reactant, and backward-in-time behaviour (solutions of
`d[A]/dt = -2 k [A]²` blow up in finite negative time).

Direction 16 (chemical kinetics). Written by Claude Opus 5.5 medium.

This file is a statement only: the proofs are `sorry` and it is never part of the default
build. The proofs live in `Coelestis/Kinetics/SecondOrderRateLaws.lean` under the same names.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open Set

/-- Explicit concentration `[A](t) = [A]₀ / (1 + 2 k [A]₀ t)` for `2 A → P`. -/
noncomputable def secondOrderConc (k a₀ t : ℝ) : ℝ := a₀ / (1 + 2 * k * a₀ * t)

/-- The explicit concentration solves `d[A]/dt = -2 k [A]²` wherever it is defined. -/
theorem secondOrderConc_hasDerivAt {k a₀ t : ℝ} (hDen : 1 + 2 * k * a₀ * t ≠ 0) :
    HasDerivAt (secondOrderConc k a₀) (-2 * k * secondOrderConc k a₀ t ^ 2) t := by
  sorry

/-- **Integrated second-order law** for `2 A → P`: every solution of `d[A]/dt = -2 k [A]²` that
stays positive on `[0, ∞)` satisfies `1/[A](t) = 1/[A]₀ + 2 k t` for `t ≥ 0`. -/
theorem secondOrder_integrated_law {k a₀ : ℝ} {a : ℝ → ℝ} (hInit : a 0 = a₀)
    (hPos : ∀ t, 0 ≤ t → 0 < a t)
    (hRate : ∀ t, 0 ≤ t → HasDerivAt a (-2 * k * a t ^ 2) t) :
    ∀ t, 0 ≤ t → (a t)⁻¹ = a₀⁻¹ + 2 * k * t := by
  sorry

/-- **Uniqueness** for `2 A → P`: a solution that stays positive on `[0, ∞)` is the explicit
one there. -/
theorem secondOrder_unique {k a₀ : ℝ} {a : ℝ → ℝ} (hInit : a 0 = a₀)
    (hPos : ∀ t, 0 ≤ t → 0 < a t)
    (hRate : ∀ t, 0 ≤ t → HasDerivAt a (-2 * k * a t ^ 2) t) :
    ∀ t, 0 ≤ t → a t = secondOrderConc k a₀ t := by
  sorry

/-- Explicit concentration of `A` for `A + B → P` with initial values `a₀ ≠ b₀`. -/
noncomputable def mixedConcA (k a₀ b₀ t : ℝ) : ℝ :=
  a₀ * (b₀ - a₀) / (b₀ * Real.exp ((b₀ - a₀) * k * t) - a₀)

/-- Explicit concentration of `B` for `A + B → P` with initial values `a₀ ≠ b₀`. -/
noncomputable def mixedConcB (k a₀ b₀ t : ℝ) : ℝ :=
  b₀ * (b₀ - a₀) * Real.exp ((b₀ - a₀) * k * t) / (b₀ * Real.exp ((b₀ - a₀) * k * t) - a₀)

/-- The explicit pair solves `d[A]/dt = d[B]/dt = -k [A][B]` wherever it is defined. -/
theorem mixedConc_hasDerivAt {k a₀ b₀ t : ℝ}
    (hDen : b₀ * Real.exp ((b₀ - a₀) * k * t) - a₀ ≠ 0) :
    HasDerivAt (mixedConcA k a₀ b₀)
        (-k * mixedConcA k a₀ b₀ t * mixedConcB k a₀ b₀ t) t ∧
      HasDerivAt (mixedConcB k a₀ b₀)
        (-k * mixedConcA k a₀ b₀ t * mixedConcB k a₀ b₀ t) t := by
  sorry

/-- **Integrated law for `A + B → P`**: for every solution of `d[A]/dt = d[B]/dt = -k [A][B]`
with both concentrations positive on `[0, ∞)`,
`ln([B](t) [A]₀ / ([A](t) [B]₀)) = ([B]₀ - [A]₀) k t` for `t ≥ 0`. -/
theorem mixedSecondOrder_integrated_law {k a₀ b₀ : ℝ} {a b : ℝ → ℝ}
    (hInitA : a 0 = a₀) (hInitB : b 0 = b₀)
    (hPosA : ∀ t, 0 ≤ t → 0 < a t) (hPosB : ∀ t, 0 ≤ t → 0 < b t)
    (hRateA : ∀ t, 0 ≤ t → HasDerivAt a (-k * a t * b t) t)
    (hRateB : ∀ t, 0 ≤ t → HasDerivAt b (-k * a t * b t) t) :
    ∀ t, 0 ≤ t → Real.log (b t * a₀ / (a t * b₀)) = (b₀ - a₀) * k * t := by
  sorry

end Coelestis.Kinetics
