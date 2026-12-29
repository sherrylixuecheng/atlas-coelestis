import Coelestis.AdvancedQuantum.WeylOneDimensional

/-!
# Tests for the one-dimensional Weyl lemma (QA-19)

1. **The hypotheses can hold together** for a function that is not continuous: on `U = ℝ` with
   `Q = 0`, the indicator of `{0}` is locally integrable and solves `u'' = 0` weakly (it vanishes
   almost everywhere).
2. **Known answer**: for that `u` the lemma returns a classical solution of `v'' = 0`; since
   `u = 0` a.e., `v` must vanish almost everywhere, i.e. the classical representative of the
   indicator of `{0}` is `0` a.e. (the a.e. conclusion cannot be strengthened to everywhere:
   `u 0 = 1`).
-/

open MeasureTheory Set
open scoped ContDiff

namespace Coelestis.AdvancedQuantum.Test

open Coelestis.AdvancedQuantum

private lemma ae_ne_zero : ∀ᵐ x : ℝ, x ≠ 0 := by
  rw [ae_iff]
  simp

/-- The indicator of `{0}` and `Q = 0` satisfy the hypotheses on `U = ℝ`. -/
private lemma indicator_weak :
    LocallyIntegrableOn (({0} : Set ℝ).indicator fun _ => (1 : ℂ)) univ ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ univ →
        ∫ x, ((deriv (deriv φ) x : ℝ) : ℂ) * ({0} : Set ℝ).indicator (fun _ => (1 : ℂ)) x =
          ∫ x, (φ x : ℂ) * ((fun _ => (0 : ℂ)) x * ({0} : Set ℝ).indicator (fun _ => (1 : ℂ)) x) := by
  refine ⟨((locallyIntegrable_const (1 : ℂ)).indicator (measurableSet_singleton 0)).locallyIntegrableOn _,
    fun φ _ _ _ => ?_⟩
  simp only [zero_mul, mul_zero, integral_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_ne_zero] with x hx
  simp [Set.indicator_of_notMem (show x ∉ ({0} : Set ℝ) from hx)]

/-- Witness and known answer: the lemma applies to the discontinuous indicator of `{0}`, and the
classical solution it returns vanishes almost everywhere. -/
example : ∃ v : ℝ → ℂ, ContDiffOn ℝ 2 v univ ∧ (∀ x ∈ univ, deriv (deriv v) x = 0) ∧
    ∀ᵐ x, v x = 0 := by
  obtain ⟨v, hv, hode, hae⟩ := weyl_second_order_ode isOpen_univ ordConnected_univ
    continuousOn_const indicator_weak.1 indicator_weak.2
  refine ⟨v, hv, fun x hx => by simpa using hode x hx, ?_⟩
  filter_upwards [hae, ae_ne_zero] with x hx hx0
  rw [← hx (mem_univ x), Set.indicator_of_notMem (show x ∉ ({0} : Set ℝ) from hx0)]

end Coelestis.AdvancedQuantum.Test
