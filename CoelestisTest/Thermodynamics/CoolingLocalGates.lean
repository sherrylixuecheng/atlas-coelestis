import Coelestis.Thermodynamics.CoolingLocalGates

/-!
# TH-37 · Tests for cooling with gates of bounded energy support

* Non-vacuity: one bath bit with energies `0, 1` (so `J = 1`) and a single gate that
  flips the bath bit while keeping the target bit. The gate touches one energy term,
  so it has support `K = 1`; its matrix element from `(false, true)` to `(false, false)`
  is nonzero, and `cooling_gate_loss` bounds the energy drop along it by `1 · 1 · 1`.
* Known answer: that drop is exactly `1`, so the bound is attained.
* Definition checks: the identity gate has empty support, and any gate on a bath of a
  single term has support at most one.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

/-- One bath term with energy `1` on `true` and `0` on `false`. -/
private noncomputable def bitEnergy : Fin 1 → Bool → ℝ := fun _ i => if i then 1 else 0

/-- Flip the bath bit and keep the target bit. -/
private noncomputable def bathFlip : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun y x => if y.1 = x.1 ∧ y.2 ≠ x.2 then 1 else 0

private theorem bathFlip_support : CoolingGateSupport bitEnergy 1 bathFlip :=
  ⟨Finset.univ, by simp, fun _ _ _ j hj => False.elim (hj (Finset.mem_univ j))⟩

/-- Non-vacuity: all hypotheses of `cooling_gate_loss` hold on a nontrivial gate. -/
example :
    (∑ j, bitEnergy j true) - (∑ j, bitEnergy j false) ≤
      (([bathFlip] : List (Matrix (Bool × Bool) (Bool × Bool) ℂ)).length : ℝ) *
        ((1 : ℕ) : ℝ) * 1 :=
  cooling_gate_loss (K := 1) (J := 1) bitEnergy (fun _ => 0) [bathFlip] zero_le_one
    (fun _ i => by cases i <;> norm_num [bitEnergy])
    (fun U hU => by
      rw [List.mem_singleton] at hU
      subst hU
      exact bathFlip_support)
    (false, false) (false, true) (by simp [bathFlip])

/-- Known answer: the energy drop along the flip is `1`, attaining the bound `1 · 1 · 1`. -/
example : (∑ j, bitEnergy j true) - (∑ j, bitEnergy j false) = 1 := by
  simp [bitEnergy]

/-- The identity gate changes no energy term. -/
example (e : Fin 3 → Bool → ℝ) :
    CoolingGateSupport e 0 (1 : Matrix (Bool × Bool) (Bool × Bool) ℂ) := by
  refine ⟨∅, by simp, ?_⟩
  intro y x h j _
  by_cases hy : y = x
  · rw [hy]
  · simp [Matrix.one_apply, hy] at h

/-- Any gate on a bath with a single term has support at most one. -/
example (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) :
    CoolingGateSupport (fun _ : Fin 1 => fun i : Bool => if i then 1 else 0) 1 U :=
  ⟨Finset.univ, by simp, fun _ _ _ j hj => False.elim (hj (Finset.mem_univ j))⟩

end Coelestis.Thermodynamics
