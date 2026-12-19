import Coelestis.DefectsDiffusion.Electromigration

/-!
# Tests for electromigration flux and the Blech criterion

1. **Non-vacuity**: `c = B = L = Ω = 1`, `Z* e ρ = 2 > 0`, `Δσ_max = 4`; then
   `(jL)_c = 4 · 1 / 2 = 2`.
2. **Known answers**: wind force `2 · 1 · 1 · 3 = 6`; Huntington–Grone flux with `D = B k T`,
   `k = T = 1`; a line with `j L = 1 ≤ 2` has a flux-free state (`σc = 2`, `σa = 0`), one with
   `j L = 3 > 2` has none.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

example : windForce 2 1 1 3 = 6 := by norm_num [windForce]

example : blechProduct 4 1 2 1 1 = 2 := by norm_num [blechProduct]

example : emFlux 1 1 2 1 1 3 = 1 * (1 / (1 * 1)) * (2 * 1 * 1 * 3) :=
  emFlux_eq_huntingtonGrone (by norm_num) (by norm_num) (by norm_num)

/-- A flux-free state exists for `j = 1`, `L = 1` (below threshold). -/
example : netFlux 1 1 2 1 1 1 1 2 0 1 = 0 := by norm_num [netFlux, windForce]

example : ∃ σc σa : ℝ, σc - σa ≤ 4 ∧ netFlux 1 1 2 1 1 1 1 σc σa 1 = 0 :=
  (blech_criterion (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
    (by norm_num [blechProduct])

/-- No flux-free state for `j = 3`, `L = 1` (above threshold). -/
example : ¬ ∃ σc σa : ℝ, σc - σa ≤ 4 ∧ netFlux 1 1 2 1 1 3 1 σc σa 1 = 0 := by
  rw [blech_criterion (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  norm_num [blechProduct]

end Coelestis.DefectsDiffusion.Test
