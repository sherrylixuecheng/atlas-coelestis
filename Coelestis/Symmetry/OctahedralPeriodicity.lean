import Coelestis.Symmetry.OctahedralBranching
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# SY-12 (extension draft) · Crystal-field branching for every angular momentum

**Theory and setting.** Branching of the rotation character of angular momentum `l` into the
irreducible characters of the octahedral rotation group `O`, with the definitions of
`OctahedralBranching` (SY-23).

**Result.** For every `l` and every irreducible character `Γ`, the multiplicity of `Γ` at `l + 12`
is
the multiplicity at `l` plus the dimension of `Γ`. The twelve cases `l = 0, …, 11` therefore
determine the splitting of every shell.

**Proof sketch.** A rotation in `O` other than the identity has trace `−1, 0, 1`, so `u = 2 cos θ`
is
`−2, −1, 0`. The sequence `2 cos(mθ)` then has period `2, 3, 4`, and any twelve consecutive terms
sum to zero. For the identity the twelve terms are all `2`.

**Not covered.** Level energies and their order, and the improper elements of `O_h` and `T_d`.

Catalogue id: SY-12. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry

open Finset

private lemma rotationCharacter_add_twelve (l : ℕ) (u : ℤ) :
    rotationCharacter (l + 12) u = rotationCharacter l u +
      (cosMultiple u (l + 1) + cosMultiple u (l + 2) + cosMultiple u (l + 3) +
        cosMultiple u (l + 4) + cosMultiple u (l + 5) + cosMultiple u (l + 6) +
        cosMultiple u (l + 7) + cosMultiple u (l + 8) + cosMultiple u (l + 9) +
        cosMultiple u (l + 10) + cosMultiple u (l + 11) + cosMultiple u (l + 12)) := by
  unfold rotationCharacter
  simp only [Finset.sum_range_succ]
  ring

private lemma cosMultiple_two (m : ℕ) :
    cosMultiple (2 : ℤ) m = 2 ∧ cosMultiple (2 : ℤ) (m + 1) = 2 := by
  induction m with
  | zero => exact ⟨rfl, rfl⟩
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h : cosMultiple (2 : ℤ) (m + 2) = 2 * cosMultiple 2 (m + 1) - cosMultiple 2 m := rfl
    have h' : cosMultiple (2 : ℤ) (m + 1 + 1) = 2 := by
      rw [show m + 1 + 1 = m + 2 from rfl, h, ih.1, ih.2]
      norm_num
    exact h'

private lemma window_sum (l : ℕ) (u : ℤ) (hu : u = -2 ∨ u = -1 ∨ u = 0) :
    cosMultiple u (l + 1) + cosMultiple u (l + 2) + cosMultiple u (l + 3) +
        cosMultiple u (l + 4) + cosMultiple u (l + 5) + cosMultiple u (l + 6) +
        cosMultiple u (l + 7) + cosMultiple u (l + 8) + cosMultiple u (l + 9) +
        cosMultiple u (l + 10) + cosMultiple u (l + 11) + cosMultiple u (l + 12) = 0 := by
  have h3 : cosMultiple u (l + 3) = u * cosMultiple u (l + 2) - cosMultiple u (l + 1) := rfl
  have h4 : cosMultiple u (l + 4) = u * cosMultiple u (l + 3) - cosMultiple u (l + 2) := rfl
  have h5 : cosMultiple u (l + 5) = u * cosMultiple u (l + 4) - cosMultiple u (l + 3) := rfl
  have h6 : cosMultiple u (l + 6) = u * cosMultiple u (l + 5) - cosMultiple u (l + 4) := rfl
  have h7 : cosMultiple u (l + 7) = u * cosMultiple u (l + 6) - cosMultiple u (l + 5) := rfl
  have h8 : cosMultiple u (l + 8) = u * cosMultiple u (l + 7) - cosMultiple u (l + 6) := rfl
  have h9 : cosMultiple u (l + 9) = u * cosMultiple u (l + 8) - cosMultiple u (l + 7) := rfl
  have h10 : cosMultiple u (l + 10) = u * cosMultiple u (l + 9) - cosMultiple u (l + 8) := rfl
  have h11 : cosMultiple u (l + 11) = u * cosMultiple u (l + 10) - cosMultiple u (l + 9) := rfl
  have h12 : cosMultiple u (l + 12) = u * cosMultiple u (l + 11) - cosMultiple u (l + 10) := rfl
  -- for `u = −2` the first two terms must cancel
  have hAlt : u = -2 → cosMultiple u (l + 2) = -cosMultiple u (l + 1) := by
    intro h
    subst h
    have hAll : ∀ m : ℕ, cosMultiple (-2 : ℤ) (m + 1) = -cosMultiple (-2 : ℤ) m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hStep : cosMultiple (-2 : ℤ) (m + 1 + 1) =
            -2 * cosMultiple (-2 : ℤ) (m + 1) - cosMultiple (-2 : ℤ) m := rfl
        rw [hStep]
        linarith
    exact hAll (l + 1)
  rcases hu with h | h | h
  · have h2 := hAlt h
    rw [h] at h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
    linarith
  · rw [h] at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
    linarith
  · rw [h] at h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 ⊢
    linarith

private lemma octahedral_trace_cases : ∀ R ∈ octahedralRotations,
    R = 1 ∨ (R ≠ 1 ∧ (R.trace = -1 ∨ R.trace = 0 ∨ R.trace = 1)) := by
  decide

/-- On `O`, raising `l` by twelve adds `24` to the rotation character at the identity and nothing
elsewhere. -/
theorem sphericalCharacter_add_twelve (l : ℕ) (R : Matrix (Fin 3) (Fin 3) ℤ)
    (hR : R ∈ octahedralRotations) :
    sphericalCharacter (l + 12) R = sphericalCharacter l R + if R = 1 then 24 else 0 := by
  unfold sphericalCharacter
  rw [rotationCharacter_add_twelve]
  rcases octahedral_trace_cases R hR with h | ⟨hne, h⟩
  · have hTrace : (1 : Matrix (Fin 3) (Fin 3) ℤ).trace - 1 = 2 := by
      rw [Matrix.trace_one]
      norm_num
    rw [h, hTrace, if_pos rfl]
    have hConst : ∀ m, cosMultiple (2 : ℤ) m = 2 := fun m => (cosMultiple_two m).1
    simp only [hConst]
    norm_num
  · rw [if_neg hne, window_sum l (R.trace - 1) (by
      rcases h with h | h | h
      · exact Or.inl (by rw [h]; norm_num)
      · exact Or.inr (Or.inl (by rw [h]; norm_num))
      · exact Or.inr (Or.inr (by rw [h]; norm_num)))]

/-- **Periodicity of octahedral branching.** The multiplicity of `Γ` at `l + 12` exceeds the one at
`l` by the dimension of `Γ`. -/
theorem octahedral_multiplicity_add_twelve (l : ℕ) (Γ : OctahedralIrrep) :
    octahedralInner (sphericalCharacter (l + 12)) (octahedralCharacter Γ) =
      octahedralInner (sphericalCharacter l) (octahedralCharacter Γ) +
        (octahedralCharacter Γ 1 : ℚ) := by
  have hOne : (1 : Matrix (Fin 3) (Fin 3) ℤ) ∈ octahedralRotations := by decide
  have hSum : (∑ R ∈ octahedralRotations,
      sphericalCharacter (l + 12) R * octahedralCharacter Γ R : ℤ) =
      (∑ R ∈ octahedralRotations, sphericalCharacter l R * octahedralCharacter Γ R) +
        24 * octahedralCharacter Γ 1 := by
    have hTerm : ∀ R ∈ octahedralRotations,
        sphericalCharacter (l + 12) R * octahedralCharacter Γ R =
          sphericalCharacter l R * octahedralCharacter Γ R +
            if R = 1 then 24 * octahedralCharacter Γ R else 0 := by
      intro R hR
      rw [sphericalCharacter_add_twelve l R hR]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hOne]
  rw [octahedralInner, octahedralInner, octahedralRotations_card, hSum]
  push_cast
  ring

end Coelestis.Symmetry
