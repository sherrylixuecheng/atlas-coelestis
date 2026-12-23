import Coelestis.GeneralRelativity.LovelockNormalFiberAffine

/-! GR-15 test for an affine normal-fiber component. -/

namespace Coelestis.GeneralRelativity

example (x : ℝ) : (3 : ℝ) + x = 3 + x := by
  simpa using (lovelock_normal_fiber_affine (fun z : ℝ => 3 + z)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 0)
    (fun z => (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_add 3)
    (fun _ => hasFDerivAt_const _ _)
    (fun _ _ => 0) (by intros; rfl) (fun _ _ _ => ⟨fun _ => 0, by simp⟩) x)

/-- A coefficient array that is not zero by construction: `0` on patterns in which some value
fills three slots, `1` otherwise. It satisfies `hRepeat`. Ten slots into four values always fill
some value three times, so no pattern with a non-zero coefficient exists (the repeated-index
mechanism of the theorem); the Hessian `H = 0` is then the only one expressible in these
coordinates and the theorem gives the affine form. -/
private noncomputable def tripleFree10 (a : Fin (4 * 2 + 2) → Fin 4) : ℝ := by
  classical
  exact if ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ a i = a j ∧ a i = a k then 0 else 1

example (x : ℝ) : (3 : ℝ) + x = 3 + x := by
  classical
  simpa using (lovelock_normal_fiber_affine (fun z : ℝ => 3 + z)
    (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 0)
    (fun z => (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.const_add 3)
    (fun _ => hasFDerivAt_const _ _)
    (fun _ => tripleFree10)
    (fun _ a i j k hij hik hjk haij haik => by
      unfold tripleFree10
      rw [if_pos ⟨i, j, k, hij, hik, hjk, haij, haik⟩])
    (fun _ _ _ => ⟨fun _ => 0, by simp⟩) x)

end Coelestis.GeneralRelativity
