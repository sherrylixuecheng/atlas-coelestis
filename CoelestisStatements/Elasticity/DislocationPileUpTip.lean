import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic

/-!
# EA-13 · Effective stress on the pinned leader of a finite dislocation pile-up

Use the discrete Eshelby–Frank–Nabarro model with `n + 1` like dislocations on a single slip line.
Index `0` is the fixed dislocation at the left obstacle, and the strictly ordered positions increase
to the right. The constant resolved shear `τ` drives leftward. The pair coefficient `A` is positive,
and every mobile dislocation is in glide equilibrium under the applied and pair stresses.

Summing the net leftward stresses cancels the reciprocal pair terms. Only the pinned dislocation
contributes to the sum, giving an effective driving stress of `(n + 1) * τ`, including the applied
stress on the pinned dislocation itself. This is the load on the pinned dislocation divided by its
Burgers magnitude. The equilibrium positions, continuum limit, grain-size law for the count, and
stress field ahead of the obstacle are outside the scope of the calculation.

Source model: Eshelby, Frank and Nabarro (1951), DOI `10.1080/14786445108561060`.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

open scoped BigOperators

/-- Net leftward driving stress before the obstacle reaction. The diagonal summand is zero,
so the sum counts only the stresses due to the other dislocations. -/
noncomputable def discretePileUpDrive {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (i : Fin (n + 1)) : ℝ :=
  τ - ∑ j : Fin (n + 1), A / (x i - x j)

/-- The pinned leader carries the applied load on the entire pile-up in glide equilibrium. -/
theorem discretePileUp_leaderStress {n : ℕ} (x : Fin (n + 1) → ℝ) (A τ : ℝ)
    (_hPositions : StrictMono x) (_hInteraction : 0 < A)
    (hMobile : ∀ i : Fin (n + 1), i ≠ 0 → discretePileUpDrive x A τ i = 0) :
    discretePileUpDrive x A τ 0 = (↑(n + 1) : ℝ) * τ := by
  sorry

end Coelestis.Elasticity
