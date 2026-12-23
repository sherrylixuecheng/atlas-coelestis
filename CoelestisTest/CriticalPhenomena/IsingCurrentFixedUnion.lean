import Coelestis.CriticalPhenomena.IsingCurrentFixedUnion

open Set Coelestis.CriticalPhenomena

example :
    isingCurrentParity (fun _ : Unit => (univ : Set Unit)) (univ \ ∅) () = 1 := by
  rw [ising_current_complement_parity _ _ _ (empty_subset _) ()]
  simp [isingCurrentParity]

/-! A path with two edges `0 = {v₀, v₁}` and `1 = {v₁, v₂}`; `U = P` is the whole path, whose
endpoints `v₀`, `v₂` have odd degree and whose midpoint has even degree. -/

/-- Edges incident to each vertex of the two-edge path. -/
private def pathIncident : Fin 3 → Set (Fin 2) := ![{0}, {0, 1}, {1}]

/-- Known answer: the path has odd parity at both endpoints and even parity at the middle. -/
example : isingCurrentParity pathIncident univ 0 = 1 ∧
    isingCurrentParity pathIncident univ 1 = 0 ∧
    isingCurrentParity pathIncident univ 2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [isingCurrentParity, pathIncident, Set.ncard_pair (show (0 : Fin 2) ≠ 1 by decide)]

/-- The fixed-union count with `|U| = 2`, a path `P` with two odd endpoints and even sources
`b ≡ 0`: even subgraphs of `U` correspond to subgraphs with odd endpoints `v₀`, `v₂`. -/
example : (1 : ℝ) * (Nat.card {C : Set (Fin 2) // C ⊆ univ ∧
      ∀ v, isingCurrentParity pathIncident C v = 0} : ℝ) =
    1 * (Nat.card {C : Set (Fin 2) // C ⊆ univ ∧
      ∀ v, isingCurrentParity pathIncident C v =
        (0 + isingCurrentParity pathIncident univ v) % 2} : ℝ) :=
  ising_current_fixed_union_count pathIncident univ univ subset_rfl (fun _ => 0)
    (fun _ => by norm_num) 1
