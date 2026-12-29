import Coelestis.QuantumInformation.SimonAlgorithm

/-!
# QI-22 · Tests for Simon's algorithm

Non-vacuity witness: `n = 2`, hidden string `s = 11`, and `f x = x₀ + x₁` with output register
`β = ZMod 2`. Then `f x = f x'` holds exactly when `x' = x` or `x' = x + 11`, so Simon's
promise holds with `s ≠ 0`. Known answers: `11 · 11 = 0` and `11 · 01 = 1`, so one round gives
`11` with probability `2^{−1} = 1/2` and `01` with probability `0`; the orthogonal complement of
`11` has `2` elements; the oracle sends `|10⟩|0⟩` to `|10⟩|1⟩`; `(−1)^1 = −1`. For recovery, the
single outcome `y₁ = 11` (linearly independent, `n − 1 = 1`) determines `s = 11`.
-/

namespace Coelestis.QuantumInformation.Test

open Coelestis.QuantumInformation Matrix

private def s₀ : Fin 2 → ZMod 2 := ![1, 1]

private def f₀ (x : Fin 2 → ZMod 2) : ZMod 2 := x 0 + x 1

private lemma s₀_ne_zero : s₀ ≠ 0 := by decide

/-- Simon's promise holds for `f₀` with hidden string `s₀ = 11`. -/
private lemma f₀_promise : ∀ x x' : Fin 2 → ZMod 2, f₀ x = f₀ x' ↔ x' = x ∨ x' = x + s₀ := by
  decide

example : simonSign 1 = -1 := by simp [simonSign]

example : s₀ ⬝ᵥ ![1, 1] = 0 := by decide

example : s₀ ⬝ᵥ ![0, 1] = 1 := by decide

/-- Oracle known answer: `|10⟩|0⟩ ↦ |10⟩|1⟩`. -/
example : simonOracle f₀ *ᵥ simonKet ((![1, 0] : Fin 2 → ZMod 2), (0 : ZMod 2))
    = simonKet ((![1, 0] : Fin 2 → ZMod 2), (1 : ZMod 2)) := by
  rw [simonOracle_ket]
  congr 2

/-- Outcome `11` (orthogonal to `s₀`) has probability `1/2`. -/
example : simonProb f₀ ![1, 1] = 1 / 2 := by
  rw [simonProb_of_promise f₀ s₀ s₀_ne_zero f₀_promise]
  have h : s₀ ⬝ᵥ ![1, 1] = 0 := by decide
  simp [h]

/-- Outcome `01` (not orthogonal to `s₀`) has probability `0`. -/
example : simonProb f₀ ![0, 1] = 0 := by
  rw [simonProb_of_promise f₀ s₀ s₀_ne_zero f₀_promise]
  have h : s₀ ⬝ᵥ ![0, 1] = 1 := by decide
  simp [h]

/-- The orthogonal complement of `11` in `(ZMod 2)²` has `2` elements. -/
example : (Finset.univ.filter fun y : Fin 2 → ZMod 2 => s₀ ⬝ᵥ y = 0).card = 2 :=
  simon_card_orthogonal s₀ s₀_ne_zero

example : ∑ y : Fin 2 → ZMod 2, simonProb f₀ y = 1 :=
  simonProb_sum_of_promise f₀ s₀ s₀_ne_zero f₀_promise

/-- The identity on `(ZMod 2)²` is injective, so every outcome has probability `1/4`. -/
example (y : Fin 2 → ZMod 2) : simonProb (id : (Fin 2 → ZMod 2) → Fin 2 → ZMod 2) y = 1 / 4 := by
  rw [simonProb_of_injective _ Function.injective_id]
  norm_num

/-- Recovery: the single outcome `11` determines `s = 11` among nonzero strings. -/
example (t : Fin 2 → ZMod 2) (ht : t ≠ 0) (hOrth : (![1, 1] : Fin 2 → ZMod 2) ⬝ᵥ t = 0) :
    t = s₀ := by
  have : Unique (Fin (2 - 1)) := inferInstanceAs (Unique (Fin 1))
  have hInd : LinearIndependent (ZMod 2) (fun _ : Fin (2 - 1) => (![1, 1] : Fin 2 → ZMod 2)) :=
    linearIndependent_unique_iff.mpr (by decide)
  have h := (simon_recovery s₀ s₀_ne_zero _ hInd (fun _ => by decide) t).mp (fun _ => hOrth)
  exact h.resolve_left ht

-- BEGIN QI-22 restore tests (Claude Opus 5.5 medium, 2026-12-25)

/-- Round count with the witness `n = 2`, `s = 11`: `n − 1 + 3 = 4` rounds determine `s` with
probability at least `1 − 2^{−3} = 7/8`. -/
example : (7 / 8 : ℝ) ≤ ∑ ys : Fin (2 - 1 + 3) → Fin 2 → ZMod 2,
    if (∀ t : Fin 2 → ZMod 2, (∀ i, ys i ⬝ᵥ t = 0) ↔ (t = 0 ∨ t = s₀))
    then ∏ i, simonProb f₀ (ys i) else 0 := by
  refine le_trans ?_ (simon_rounds_success f₀ s₀ s₀_ne_zero f₀_promise 3)
  norm_num
-- END QI-22 restore tests

end Coelestis.QuantumInformation.Test
