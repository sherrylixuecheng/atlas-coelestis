import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CG-15 · Hückel modes of a branched star

The sites are a center and `n` identical leaves. The Hückel matrix is
`α I + β A` with the Mathlib star adjacency matrix. The center couples
to the sum of the leaf amplitudes. The bonding and antibonding radial
vectors have center amplitudes ±√n relative to unit leaf amplitudes.
Center-free, zero-sum leaf vectors give the flat level. There are no
heteroatom parameters or additional leaf bonds.
-/
namespace Coelestis.ChemicalGraph

open Matrix

/-- Hückel matrix for a center with `n` leaves. -/
noncomputable def starHuckel (n : ℕ) (α β : ℝ) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  α • 1 + β • (SimpleGraph.starGraph none).adjMatrix ℝ

/-- Action in the center and leaf coordinates. -/
theorem starHuckel_action {n : ℕ} (α β : ℝ) (v : Option (Fin n) → ℝ) :
    (starHuckel n α β *ᵥ v) none = α * v none + β * ∑ i : Fin n, v (some i) ∧
    ∀ i : Fin n, (starHuckel n α β *ᵥ v) (some i) = α * v (some i) + β * v none := by
  simp only [starHuckel, add_mulVec, smul_mulVec, one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · simp [mulVec, dotProduct, Fintype.sum_option, SimpleGraph.adjMatrix_apply,
      SimpleGraph.starGraph_adj]
  · intro i
    simp [mulVec, dotProduct, Fintype.sum_option, SimpleGraph.adjMatrix_apply,
      SimpleGraph.starGraph_adj]

/-- The two radial modes at `α ± β√n`, and the dark modes at `α`. -/
theorem starHuckel_modes {n : ℕ} (hn : 0 < n) (α β : ℝ) :
    (∀ s : ℝ, s ^ 2 = n →
      let v : Option (Fin n) → ℝ := fun i ↦ i.elim s (fun _ ↦ 1)
      v ≠ 0 ∧ starHuckel n α β *ᵥ v = (α + β * s) • v) ∧
    (∀ v : Option (Fin n) → ℝ, v none = 0 → (∑ i : Fin n, v (some i)) = 0 →
      starHuckel n α β *ᵥ v = α • v) := by
  constructor
  · intro s hs
    dsimp only
    refine ⟨?_, ?_⟩
    · intro hz
      obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have := congrFun hz (some i)
      norm_num at this
    · ext i
      obtain ⟨hCenter, hLeaf⟩ := starHuckel_action α β
        (fun i : Option (Fin n) ↦ i.elim s (fun _ ↦ 1))
      cases i with
      | none =>
        rw [hCenter]
        simp only [Option.elim_none, Option.elim_some, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul]
        rw [← hs]
        ring
      | some i =>
        rw [hLeaf i]
        simp
  · intro v hCenter hSum
    obtain ⟨hA, hB⟩ := starHuckel_action α β v
    ext i
    cases i with
    | none => simp [hA, hSum]
    | some i => simp [hB i, hCenter]

end Coelestis.ChemicalGraph
