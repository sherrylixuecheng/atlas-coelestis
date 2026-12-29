import Coelestis.Plasma.WoltjerTorusContinuumMinimum

/-! At helicity −1 the continuum witness carries exactly 2π squared field. -/

set_option autoImplicit false

open Matrix LerayHopf

namespace Coelestis.Plasma

example :
    ∃ (u : L2VF) (A : (Fin 3 → ℝ) → Fin 3 → ℝ),
      DivFreeL2 u ∧
      (∀ i, mFourierCoeff3 (L2VF_projComponentC i u) 0 = 0) ∧
      torusIntegral (fun x => A x ⬝ᵥ fun i => u (fun j => (x j : UnitAddCircle)) i) = -1 ∧
      torusIntegral (fun x => (fun i => u (fun j => (x j : UnitAddCircle)) i) ⬝ᵥ
        fun i => u (fun j => (x j : UnitAddCircle)) i) = 2 * Real.pi := by
  obtain ⟨u, A, ⟨hDiv, hMean, _, _⟩, hH, hE⟩ :=
    (woltjer_torus_l2_fixed_helicity_minimum (-1)).1
  exact ⟨u, A, hDiv, hMean, hH, by simpa only [abs_neg, abs_one, mul_one] using hE⟩

end Coelestis.Plasma
