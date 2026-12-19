import Coelestis.Thermodynamics.CoolingLocalGates

open Coelestis.Thermodynamics

example (e : Fin 3 → Bool → ℝ) :
    CoolingGateSupport e 0 (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  refine ⟨∅, by simp, ?_⟩
  intro y x h j _
  by_cases hy : y = x
  · rw [hy]
  · simp [Matrix.one_apply, hy] at h

example (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    CoolingGateSupport (fun _ : Fin 1 => fun i : Bool => if i then 1 else 0) 1 U := by
  exact ⟨Finset.univ, by simp, fun _ _ _ j hj => False.elim (hj (Finset.mem_univ j))⟩
