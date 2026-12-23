import Coelestis.GeneralRelativity.LovelockAffineJet

open Set Filter Topology
namespace Coelestis.GeneralRelativity

example (i : Fin 10 → Fin 4) : ∃ y, 2 < (Finset.univ.filter fun j => i j = y).card :=
  Fintype.exists_lt_card_fiber_of_mul_lt_card i (n := 2) (by simp)

example : (fun _ : Fin 10 → Fin 4 => (0 : ℝ)) (fun _ => 0) = 0 :=
  lovelock_ten_slot_zero (fun _ => 0) (fun _ _ _ => rfl) (fun _ => 0)

/-- A coefficient array that is not zero by construction: `T i = 0` exactly when some value is
taken more than twice by the ten slots, and `1` otherwise. It satisfies the repeated-index
hypothesis, and the theorem then shows it vanishes on every index pattern (ten slots into four
values always repeat one value three times). -/
private noncomputable def tripleFree (i : Fin 10 → Fin 4) : ℝ := by
  classical
  exact if ∃ y, 2 < (Finset.univ.filter fun j => i j = y).card then 0 else 1

private theorem tripleFree_repeat (i : Fin 10 → Fin 4) (y : Fin 4)
    (h : 2 < (Finset.univ.filter fun j => i j = y).card) : tripleFree i = 0 := by
  classical
  unfold tripleFree
  rw [if_pos ⟨y, h⟩]

example (i : Fin 10 → Fin 4) : tripleFree i = 0 :=
  lovelock_ten_slot_zero tripleFree tripleFree_repeat i

/-- `lovelock_affine_jet_line` with the same coefficient array and weights `w ≡ 1`: the Hessian
identity `f'' = Σ T·w` holds for the affine `f(t) = 3 + 2t` only because the pigeonhole forces
`Σ T = 0`, and the theorem recovers `f(t) = f(0) + t f'(0)`. -/
example (t : ℝ) : (fun s : ℝ => 3 + 2 * s) t =
    (fun s : ℝ => 3 + 2 * s) 0 + t * deriv (fun s : ℝ => 3 + 2 * s) 0 := by
  have hderiv : deriv (fun s : ℝ => 3 + 2 * s) = fun _ => 2 := by
    funext s
    simpa using (((hasDerivAt_id s).const_mul 2).const_add 3).deriv
  refine lovelock_affine_jet_line (fun s => 3 + 2 * s) (by fun_prop)
    (by rw [hderiv]; exact differentiable_const _) (fun _ => tripleFree) (fun _ => 1)
    (fun _ => tripleFree_repeat) (fun s => ?_) t
  rw [hderiv]
  simp [lovelock_ten_slot_zero tripleFree tripleFree_repeat]

end Coelestis.GeneralRelativity
