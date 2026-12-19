import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Action.End
import Mathlib.Basic.Real.Basic

/-!
# Finite-group orbit cancellation for Elitzur's theorem

At zero external source, let a finite group of gauge transformations at a chosen site
act on a finite configuration space. Assume the real configuration weight is invariant
under that action and has nonzero total weight. Reindex the configuration sum by each
gauge transformation, then average over the site group. Only the orbit average of an
observable contributes, so an observable with zero orbit average has zero expectation.

This is the finite, zero-source cancellation underlying QF-29 (QF-136). The action and invariant
weight are supplied. Compact infinite groups and source-removal limits are outside
this formulation.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open scoped BigOperators

/-- Uniform average over the transformations acting at the chosen site. -/
noncomputable def localGaugeAverage (G : Type*) {Ω : Type*}
    [Group G] [Fintype G] [MulAction G Ω] (observable : Ω → ℝ) (x : Ω) : ℝ :=
  (∑ g : G, observable (g • x)) / (Fintype.card G : ℝ)

/-- Normalized expectation over finite weighted configurations. -/
noncomputable def finiteGaugeExpectation {Ω : Type*} [Fintype Ω]
    (weight observable : Ω → ℝ) : ℝ :=
  (∑ x, weight x * observable x) / (∑ x, weight x)

/-- Taking the local orbit average preserves an invariant state's expectation. -/
theorem finite_gauge_expectation_eq_average {G Ω : Type*}
    [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (weight observable : Ω → ℝ) (hInvariant : ∀ (g : G) (x : Ω), weight (g • x) = weight x)
    (hPartition : (∑ x, weight x) ≠ 0) :
    finiteGaugeExpectation weight observable =
      finiteGaugeExpectation weight (localGaugeAverage G observable) := by
  have hReindex (g : G) :
      (∑ x : Ω, weight x * observable (g • x)) = ∑ x : Ω, weight x * observable x :=
    Fintype.sum_equiv (MulAction.toPerm g) _ _ (fun x => by
      change weight x * observable (g • x) = weight (g • x) * observable (g • x)
      rw [hInvariant])
  have hCard : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  unfold finiteGaugeExpectation localGaugeAverage
  apply (div_left_inj₀ hPartition).2
  symm
  calc
    _ = (∑ x : Ω, ∑ g : G, weight x * observable (g • x)) / (Fintype.card G : ℝ) := by
      simp only [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, mul_assoc]
    _ = (∑ g : G, ∑ x : Ω, weight x * observable (g • x)) / (Fintype.card G : ℝ) := by
      rw [Finset.sum_comm]
    _ = ∑ x : Ω, weight x * observable x := by
      simp only [hReindex, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel_left₀ _ hCard

/-- An observable with zero orbit average at each configuration has zero expectation. -/
theorem finite_elitzur_zero_of_local_average {G Ω : Type*}
    [Group G] [Fintype G] [Fintype Ω] [MulAction G Ω]
    (weight observable : Ω → ℝ) (hInvariant : ∀ (g : G) (x : Ω), weight (g • x) = weight x)
    (hPartition : (∑ x, weight x) ≠ 0)
    (hAverage : ∀ x, localGaugeAverage G observable x = 0) :
    finiteGaugeExpectation weight observable = 0 := by
  rw [finite_gauge_expectation_eq_average weight observable hInvariant hPartition]
  simp [finiteGaugeExpectation, hAverage]

end Coelestis.QuantumFieldTheory
