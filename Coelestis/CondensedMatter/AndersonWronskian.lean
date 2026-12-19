import Mathlib

/-!
# CD-07 · Discrete Wronskian and simplicity for decaying half-line states

The nearest-neighbor Anderson recurrence preserves the two-solution
Wronskian for every potential, including each realization of a random
potential. Two solutions vanishing at infinity have zero Wronskian.
Uniqueness of the recurrence from its two initial values then gives
simplicity among decaying states. The probabilistic proof that the
spectrum consists of such states and that their decay is exponential
is separate.
-/

open Filter
open scoped Topology
set_option autoImplicit false
namespace Coelestis.CondensedMatter

/-- The Wronskian of two solutions of the same second-order recurrence. -/
def andersonWronskian (u v : ℕ → ℝ) (n : ℕ) : ℝ :=
  u n * v (n + 1) - u (n + 1) * v n

/-- Conservation uses only equality of the two local transfer equations. -/
theorem anderson_wronskian_constant (V : ℕ → ℝ) (E : ℝ) (u v : ℕ → ℝ)
    (hu : ∀ n, u (n + 2) = (E - V (n + 1)) * u (n + 1) - u n)
    (hv : ∀ n, v (n + 2) = (E - V (n + 1)) * v (n + 1) - v n) :
    ∀ n, andersonWronskian u v n = andersonWronskian u v 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      have hs : andersonWronskian u v (n + 1) = andersonWronskian u v n := by
        change u (n + 1) * v (n + 2) - u (n + 2) * v (n + 1) =
          u n * v (n + 1) - u (n + 1) * v n
        rw [hu n, hv n]
        ring
      exact hs.trans ih

/-- Two decaying half-line solutions at the same energy are proportional
when one has a nonzero initial pair. -/
theorem anderson_decaying_solution_unique (V : ℕ → ℝ) (E : ℝ) (u v : ℕ → ℝ)
    (hu : ∀ n, u (n + 2) = (E - V (n + 1)) * u (n + 1) - u n)
    (hv : ∀ n, v (n + 2) = (E - V (n + 1)) * v (n + 1) - v n)
    (hu₀ : Tendsto u atTop (𝓝 0)) (hv₀ : Tendsto v atTop (𝓝 0))
    (hNonzero : u 0 ≠ 0 ∨ u 1 ≠ 0) :
    ∃ c : ℝ, ∀ n, v n = c * u n := by
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have hlim : Tendsto (andersonWronskian u v) atTop (𝓝 0) := by
    change Tendsto (fun n => u n * v (n + 1) - u (n + 1) * v n) atTop (𝓝 0)
    simpa [Function.comp_def] using
      (hu₀.mul (hv₀.comp hshift)).sub ((hu₀.comp hshift).mul hv₀)
  have hlim' : Tendsto (andersonWronskian u v) atTop (𝓝 (andersonWronskian u v 0)) :=
    tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n =>
      (anderson_wronskian_constant V E u v hu hv n).symm)
  have hz : u 0 * v 1 - u 1 * v 0 = 0 := tendsto_nhds_unique hlim' hlim
  have hinit : ∃ c, v 0 = c * u 0 ∧ v 1 = c * u 1 := by
    rcases hNonzero with h | h
    · refine ⟨v 0 / u 0, by field_simp [h], ?_⟩
      field_simp [h]
      linear_combination hz
    · refine ⟨v 1 / u 1, ?_, by field_simp [h]⟩
      field_simp [h]
      linear_combination -hz
  obtain ⟨c, h₀, h₁⟩ := hinit
  refine ⟨c, fun n => ?_⟩
  have hp (j : ℕ) : v j = c * u j ∧ v (j + 1) = c * u (j + 1) := by
    induction j with
    | zero => exact ⟨h₀, h₁⟩
    | succ j ih =>
      refine ⟨ih.2, ?_⟩
      change v (j + 2) = c * u (j + 2)
      rw [hv, hu, ih.1, ih.2]
      ring
  exact (hp n).1

end Coelestis.CondensedMatter
