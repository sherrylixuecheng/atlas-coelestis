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

Catalogue id: SY-12. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Symmetry

open Finset

private theorem cosMultiple_period_twelve (u : ℤ)
    (hu : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 2) :
    ∀ k : ℕ, cosMultiple u (k + 12) = cosMultiple u k
  | 0 => by rcases hu with rfl | rfl | rfl | rfl <;> decide
  | 1 => by rcases hu with rfl | rfl | rfl | rfl <;> decide
  | k + 2 => by
    rw [show k + 2 + 12 = (k + 12) + 2 by omega]
    change u * cosMultiple u ((k + 12) + 1) - cosMultiple u (k + 12) =
      u * cosMultiple u (k + 1) - cosMultiple u k
    rw [show (k + 12) + 1 = (k + 1) + 12 by omega,
      cosMultiple_period_twelve u hu (k + 1), cosMultiple_period_twelve u hu k]

private theorem rotationCharacter_period_twelve (u : ℤ)
    (hu : u = -2 ∨ u = -1 ∨ u = 0 ∨ u = 2) (l : ℕ) :
    rotationCharacter (l + 12) u = rotationCharacter l u + if u = 2 then 24 else 0 := by
  induction l with
  | zero => rcases hu with rfl | rfl | rfl | rfl <;> decide
  | succ l ih =>
      have hStep (k : ℕ) : rotationCharacter (k + 1) u = rotationCharacter k u + cosMultiple u (k + 1) := by
        unfold rotationCharacter
        rw [Finset.sum_range_succ, add_assoc]
      rw [show l + 1 + 12 = (l + 12) + 1 by omega, hStep (l + 12), hStep l, ih,
        show (l + 12) + 1 = (l + 1) + 12 by omega, cosMultiple_period_twelve u hu]
      ring

/-- On `O`, raising `l` by twelve adds `24` to the rotation character at the identity and nothing
elsewhere. -/
theorem sphericalCharacter_add_twelve (l : ℕ) (R : Matrix (Fin 3) (Fin 3) ℤ)
    (hR : R ∈ octahedralRotations) :
    sphericalCharacter (l + 12) R = sphericalCharacter l R + if R = 1 then 24 else 0 := by
  have hTrace (Q : Matrix (Fin 3) (Fin 3) ℤ) (hQ : Q ∈ octahedralRotations) :
      Q.trace - 1 = -2 ∨ Q.trace - 1 = -1 ∨ Q.trace - 1 = 0 ∨ Q = 1 := by
    have hFinite : ∀ T ∈ octahedralRotations,
        T.trace - 1 = -2 ∨ T.trace - 1 = -1 ∨ T.trace - 1 = 0 ∨ T = 1 := by decide
    exact hFinite Q hQ
  have hIdentity : (1 : Matrix (Fin 3) (Fin 3) ℤ).trace - 1 = 2 := by decide
  by_cases hR₁ : R = 1
  · subst R
    simp only [sphericalCharacter, hIdentity, if_true]
    exact rotationCharacter_period_twelve 2 (Or.inr (Or.inr (Or.inr rfl))) l
  · have hCases := (hTrace R hR).resolve_right
    have hU : R.trace - 1 = -2 ∨ R.trace - 1 = -1 ∨ R.trace - 1 = 0 :=
      (hTrace R hR).imp_right (Or.imp_right fun h => h.resolve_right hR₁)
    have hU2 : R.trace - 1 ≠ 2 := by
      rcases hU with h | h | h <;> norm_num [h]
    have hSmall :
        R.trace - 1 = -2 ∨ R.trace - 1 = -1 ∨ R.trace - 1 = 0 ∨ R.trace - 1 = 2 :=
      hU.imp_right (Or.imp_right Or.inl)
    simpa [sphericalCharacter, hR₁, hU2] using rotationCharacter_period_twelve _ hSmall l

/-- **Periodicity of octahedral branching.** The multiplicity of `Γ` at `l + 12` exceeds the one at
`l` by the dimension of `Γ`. -/
theorem octahedral_multiplicity_add_twelve (l : ℕ) (Γ : OctahedralIrrep) :
    octahedralInner (sphericalCharacter (l + 12)) (octahedralCharacter Γ) =
      octahedralInner (sphericalCharacter l) (octahedralCharacter Γ) +
        (octahedralCharacter Γ 1 : ℚ) := by
  have hMem : (1 : Matrix (Fin 3) (Fin 3) ℤ) ∈ octahedralRotations := by decide
  have hSum :
      (∑ R ∈ octahedralRotations, sphericalCharacter (l + 12) R * octahedralCharacter Γ R) =
        (∑ R ∈ octahedralRotations, sphericalCharacter l R * octahedralCharacter Γ R) +
          24 * octahedralCharacter Γ 1 := calc
    _ = ∑ R ∈ octahedralRotations, (sphericalCharacter l R * octahedralCharacter Γ R +
          (if R = 1 then 24 else 0) * octahedralCharacter Γ R) := by
      refine Finset.sum_congr rfl fun R hR => ?_
      rw [sphericalCharacter_add_twelve l R hR, add_mul]
    _ = _ := by simp [Finset.sum_add_distrib, ite_mul, hMem]
  unfold octahedralInner
  rw [hSum, octahedralRotations_card]
  push_cast
  ring

end Coelestis.Symmetry
