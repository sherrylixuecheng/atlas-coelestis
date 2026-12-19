import Coelestis.Microstructure.SoluteDrag

/-!
# Tests for Cahn solute drag

1. **Non-vacuity**: `α = 4`, `β = 1`, `M = 1` satisfy the hypotheses with `α M = 4 ≤ 8`
   (monotone branch); `α = 12`, `M = 1` give `α M = 12 > 8` (multivalued branch).
2. **Known answers**: `P(1) = 4 · 1 / 2 = 2 = α/(2β)` for `α = 4`, `β = 1`; `P(2) = 8/5 < 2`;
   for `α = 12`, `β = M = 1`: `F(1) = 7 > F(2) = 2 + 24/5 = 34/5`.
-/

namespace Coelestis.Microstructure.Test

open Coelestis.Microstructure

example : soluteDrag 4 1 1 = 2 ∧ soluteDrag 4 1 2 = 8 / 5 := by norm_num [soluteDrag]

example : soluteDrag 4 1 1 = 4 / (2 * 1) := by
  simpa using soluteDrag_inv (α := 4) (by norm_num : (0 : ℝ) < 1)

example : drivingForce 1 12 1 1 = 7 ∧ drivingForce 1 12 1 2 = 34 / 5 := by
  norm_num [drivingForce, soluteDrag]

example : StrictMonoOn (drivingForce 1 4 1) (Set.Ici 0) :=
  (drivingForce_strictMonoOn_iff (by norm_num) (by norm_num) (by norm_num)).mpr (by norm_num)

example : ¬ StrictMonoOn (drivingForce 1 12 1) (Set.Ici 0) := by
  rw [drivingForce_strictMonoOn_iff (by norm_num) (by norm_num) (by norm_num)]; norm_num

example : ∃ F v₀ v₂ : ℝ, 0 < v₀ ∧ v₀ < v₂ ∧ drivingForce 1 12 1 v₀ = F ∧
    drivingForce 1 12 1 v₂ = F :=
  drivingForce_multivalued (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Coelestis.Microstructure.Test
