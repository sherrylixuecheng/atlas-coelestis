import CoelestisStatements.QuantumFieldTheory.FiniteElitzur
import Mathlib.Tactic

/-!
# QF-29 · Weighted orthogonal projection by a finite local gauge average

With invariant configuration weights, uniform local group averaging maps
observables onto invariant observables and is idempotent. The discarded
part has zero weighted inner product with every invariant observable.
The resulting Pythagorean formula makes the average the unique
least-squares invariant approximation when all weights are positive.

The finite configuration set, local group action and invariant weights
are inputs. No infinite-volume Gibbs construction is asserted.
Source framework: Elitzur (1975), DOI 10.1103/PhysRevD.12.3978.
Catalogue id: QF-29. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

/-- The local orbit average is invariant under the acting group. -/
theorem local_gauge_average_invariant {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω]
    (F : Ω → ℝ) (g : G) (x : Ω) :
    localGaugeAverage G F (g • x) = localGaugeAverage G F x := by
  sorry

/-- Gauge averaging is idempotent. -/
theorem local_gauge_average_idempotent {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω]
    (F : Ω → ℝ) (x : Ω) :
    localGaugeAverage G (localGaugeAverage G F) x = localGaugeAverage G F x := by
  sorry

/-- The discarded component is weighted-orthogonal to every invariant observable. -/
theorem local_gauge_average_orthogonal {G Ω : Type*}
    [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (weight F B : Ω → ℝ) (hWeight : ∀ (g : G) x, weight (g • x) = weight x)
    (hPart : (∑ x, weight x) ≠ 0) (hInvariant : ∀ (g : G) x, B (g • x) = B x) :
    (∑ x, weight x * ((F x - localGaugeAverage G F x) * B x)) = 0 := by
  sorry

/-- Squared approximation error splits into a noninvariant and an invariant part. -/
theorem local_gauge_average_pythagoras {G Ω : Type*}
    [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (weight F B : Ω → ℝ) (hWeight : ∀ (g : G) x, weight (g • x) = weight x)
    (hPart : (∑ x, weight x) ≠ 0) (hInvariant : ∀ (g : G) x, B (g • x) = B x) :
    (∑ x, weight x * (F x - B x) ^ 2) =
      (∑ x, weight x * (F x - localGaugeAverage G F x) ^ 2) +
      (∑ x, weight x * (localGaugeAverage G F x - B x) ^ 2) := by
  sorry

/-- For strictly positive weights the averaged observable uniquely minimizes squared error. -/
theorem local_gauge_average_unique_approximation {G Ω : Type*}
    [Group G] [Fintype G] [Fintype Ω] [Nonempty Ω] [MulAction G Ω]
    (weight F B : Ω → ℝ) (hWeight : ∀ (g : G) x, weight (g • x) = weight x)
    (hPositive : ∀ x, 0 < weight x) (hInvariant : ∀ (g : G) x, B (g • x) = B x) :
    (∑ x, weight x * (F x - localGaugeAverage G F x) ^ 2) ≤
      (∑ x, weight x * (F x - B x) ^ 2) ∧
    ((∑ x, weight x * (F x - localGaugeAverage G F x) ^ 2) =
      (∑ x, weight x * (F x - B x) ^ 2) ↔ B = localGaugeAverage G F) := by
  sorry

end Coelestis.QuantumFieldTheory
