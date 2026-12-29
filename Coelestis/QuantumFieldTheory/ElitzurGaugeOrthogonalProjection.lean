import Coelestis.QuantumFieldTheory.FiniteElitzur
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
  unfold localGaugeAverage
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun h => by simp [mul_smul])

/-- Gauge averaging is idempotent. -/
theorem local_gauge_average_idempotent {G Ω : Type*} [Group G] [Fintype G] [MulAction G Ω]
    (F : Ω → ℝ) (x : Ω) :
    localGaugeAverage G (localGaugeAverage G F) x = localGaugeAverage G F x := by
  have hCard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (∑ g : G, localGaugeAverage G F (g • x)) / (Fintype.card G : ℝ) =
    localGaugeAverage G F x
  simp only [local_gauge_average_invariant, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hCard

/-- The discarded component is weighted-orthogonal to every invariant observable. -/
theorem local_gauge_average_orthogonal {G Ω : Type*}
    [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (weight F B : Ω → ℝ) (hWeight : ∀ (g : G) x, weight (g • x) = weight x)
    (hPart : (∑ x, weight x) ≠ 0) (hInvariant : ∀ (g : G) x, B (g • x) = B x) :
    (∑ x, weight x * ((F x - localGaugeAverage G F x) * B x)) = 0 := by
  let C : Ω → ℝ := fun x => (F x - localGaugeAverage G F x) * B x
  have hCard : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hZero (x : Ω) : localGaugeAverage G C x = 0 := by
    calc
      _ = (((∑ g : G, F (g • x)) - (Fintype.card G : ℝ) * localGaugeAverage G F x) * B x) /
          (Fintype.card G : ℝ) := by
        change ((∑ g : G, (F (g • x) - localGaugeAverage G F (g • x)) * B (g • x)) /
          (Fintype.card G : ℝ)) = _
        simp only [local_gauge_average_invariant, hInvariant, sub_mul, Finset.sum_sub_distrib,
          ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        <;> ring
      _ = 0 := by
        unfold localGaugeAverage
        field_simp [hCard]
        <;> ring
  have h := finite_elitzur_zero_of_local_average (G := G) weight C hWeight hPart hZero
  unfold finiteGaugeExpectation at h
  exact ((div_eq_iff hPart).mp h).trans (zero_mul _)

/-- Squared approximation error splits into a noninvariant and an invariant part. -/
theorem local_gauge_average_pythagoras {G Ω : Type*}
    [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (weight F B : Ω → ℝ) (hWeight : ∀ (g : G) x, weight (g • x) = weight x)
    (hPart : (∑ x, weight x) ≠ 0) (hInvariant : ∀ (g : G) x, B (g • x) = B x) :
    (∑ x, weight x * (F x - B x) ^ 2) =
      (∑ x, weight x * (F x - localGaugeAverage G F x) ^ 2) +
      (∑ x, weight x * (localGaugeAverage G F x - B x) ^ 2) := by
  let P := localGaugeAverage G F
  let D : Ω → ℝ := fun x => P x - B x
  have hD : ∀ (g : G) x, D (g • x) = D x := by
    intro g x
    simp only [D, P, local_gauge_average_invariant, hInvariant]
  have hOrth := local_gauge_average_orthogonal weight F D hWeight hPart hD
  calc
    _ = ∑ x, (weight x * (F x - P x) ^ 2 + weight x * (P x - B x) ^ 2 +
      2 * (weight x * ((F x - P x) * D x))) := by
      apply Finset.sum_congr rfl
      intro x _
      dsimp [D]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      change (∑ x, weight x * (F x - P x) ^ 2) +
        (∑ x, weight x * (P x - B x) ^ 2) +
        2 * (∑ x, weight x * ((F x - P x) * D x)) = _
      rw [hOrth, mul_zero, add_zero]

/-- For strictly positive weights the averaged observable uniquely minimizes squared error. -/
theorem local_gauge_average_unique_approximation {G Ω : Type*}
    [Group G] [Fintype G] [Fintype Ω] [Nonempty Ω] [MulAction G Ω]
    (weight F B : Ω → ℝ) (hWeight : ∀ (g : G) x, weight (g • x) = weight x)
    (hPositive : ∀ x, 0 < weight x) (hInvariant : ∀ (g : G) x, B (g • x) = B x) :
    (∑ x, weight x * (F x - localGaugeAverage G F x) ^ 2) ≤
      (∑ x, weight x * (F x - B x) ^ 2) ∧
    ((∑ x, weight x * (F x - localGaugeAverage G F x) ^ 2) =
      (∑ x, weight x * (F x - B x) ^ 2) ↔ B = localGaugeAverage G F) := by
  classical
  have hPart : (∑ x, weight x) ≠ 0 :=
    (Finset.sum_pos (fun x _ => hPositive x) Finset.univ_nonempty).ne'
  have hP := local_gauge_average_pythagoras weight F B hWeight hPart hInvariant
  have hNonneg (x : Ω) : 0 ≤ weight x * (localGaugeAverage G F x - B x) ^ 2 :=
    mul_nonneg (hPositive x).le (sq_nonneg _)
  rw [hP]
  constructor
  · linarith only [Finset.sum_nonneg (s := Finset.univ) (fun x _ => hNonneg x)]
  · constructor
    · intro h
      have hZero : (∑ x, weight x * (localGaugeAverage G F x - B x) ^ 2) = 0 := by
        linarith only [h]
      funext x
      have hPoint :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hNonneg y)).mp hZero x (Finset.mem_univ x)
      have hSq := (mul_eq_zero.mp hPoint).resolve_left (hPositive x).ne'
      exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hSq)).symm
    · intro h
      rw [h]
      simp

end Coelestis.QuantumFieldTheory
