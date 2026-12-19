import CoelestisStatements.CondensedMatter.OneHoleSaturatedSpinSector

/-!
# CD-11 · Connectivity for complete positive one-hole hopping

On a finite complete hopping graph with positive weights on distinct sites,
a three-hop loop swaps two occupied spins while restoring the hole.
Transpositions generate all occupied-site permutations, and equal
down-spin populations permit a color-preserving matching. Together with
one hop to move the hole, this proves the connectivity premise of the
projected saturated-spin theorem. The fermionic Hubbard projection is separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A triangular hole walk exchanges exactly the two occupied spins. -/
theorem oneHole_triangle_spin_swap (i : ι) (a b : {j : ι // j ≠ i}) (hab : a ≠ b)
    (σ : oneHoleSpinConfig i) :
    oneHoleSpinHop b.val i (oneHoleSpinHop a.val b.val (oneHoleSpinHop i a.val σ)) =
      σ ∘ Equiv.swap a b := by
  sorry

/-- Each fixed down-spin sector is connected when all distinct sites have
positive hopping weights. No diagonal hopping is needed. -/
theorem oneHole_complete_graph_sector_connected (W : ι → ι → ℝ)
    (hpositive : ∀ i j, i ≠ j → 0 < W i j) (r : ℕ)
    (x y : OneHoleDownSector (ι := ι) r) :
    Relation.ReflTransGen
      (fun a b : OneHoleDownSector (ι := ι) r =>
        0 < W a.1 b.1 ∧ b.2.val = oneHoleSpinHop a.1 b.1 a.2.val) x y := by
  sorry

end Coelestis.CondensedMatter
