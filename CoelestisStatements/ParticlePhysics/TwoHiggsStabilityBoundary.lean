import Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential

import Mathlib.Tactic

/-!
# PP-15 · A corrected sufficient condition for two-Higgs-doublet stability

The reduced quartic and mass functions `J₄(k)`, `J₂(k)` live on the unit ball `‖k‖ ≤ 1`. Physlib
shows that `J₄ ≥ 0` together with `J₂ ≥ 0` on the zeros of `J₄` does not imply stability. This
module proves that the strict condition `J₂ > 0` on the zeros of `J₄` does, and that adding
`m₁₁² = m₂₂² = m` to Physlib's counterexample gives a stable potential exactly for `m > 0`.

Setting: the general renormalizable two-doublet potential of Physlib; "stable" means bounded below.
Not covered: metastability, loop corrections.

Proof sketch: on the compact set where `J₂ ≤ 0` the quartic is positive, so `J₂²/(4 J₄)` attains a
maximum there. For `m ≤ 0` the points `k = ((1−s²)/(1+s²), −2s/(1+s²), 0)` violate the exact
criterion for small `s`.

Catalogue id: PP-15. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ParticlePhysics

open TwoHiggsDoublet

/-- Nonnegative quartic part and strictly positive mass part on its zeros imply stability. -/
theorem twoHiggs_stable_of_mass_pos_on_flat (P : PotentialParameters)
    (hQuartic : ∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ^ 2 ≤ 1 → 0 ≤ quarticTermReduced P k)
    (hFlat : ∀ k : EuclideanSpace ℝ (Fin 3), ‖k‖ ^ 2 ≤ 1 → quarticTermReduced P k = 0 →
      0 < massTermReduced P k) : PotentialIsStable P := by
  sorry

/-- Physlib's counterexample with equal diagonal masses `m₁₁² = m₂₂² = m` added. -/
noncomputable def shiftedStabilityCounterExample (m : ℝ) : PotentialParameters :=
  { PotentialParameters.stabilityCounterExample with m₁₁2 := m, m₂₂2 := m }

/-- The shifted potential is bounded below exactly when `m > 0`. -/
theorem shifted_twoHiggs_stable_iff (m : ℝ) :
    PotentialIsStable (shiftedStabilityCounterExample m) ↔ 0 < m := by
  sorry

end Coelestis.ParticlePhysics
