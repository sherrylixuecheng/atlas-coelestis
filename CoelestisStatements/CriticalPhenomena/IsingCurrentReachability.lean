import CoelestisStatements.CriticalPhenomena.IsingCurrentFixedUnion

/-!
# CP-20 · Random-current switching on the connection event

Each edge unit carries its own label. A walk in the union can revisit
edges. Toggle each traversed label by symmetric difference, so that
repeated traversals cancel and only the two endpoint sources survive.
The weighted identity is for a common weight per labelled allocation.
It does not yet identify this series with the Ising derivatives.
-/

set_option autoImplicit false
open Set
open scoped symmDiff
namespace Coelestis.CriticalPhenomena

variable {E V : Type*} [Finite E] [DecidableEq V]

def currentAdjacent (incident : V → Set E) (U : Set E) (a b : V) : Prop :=
  a ≠ b ∧ ∃ e ∈ U, ∀ v, e ∈ incident v ↔ v = a ∨ v = b

def currentEnds (a b v : V) : ℕ := ((if v = a then 1 else 0) + (if v = b then 1 else 0)) % 2

/-- The mod-two support of any connecting walk has exactly the required boundary. -/
theorem current_connection_boundary (incident : V → Set E) (U : Set E) (a b : V)
    (h : Relation.ReflTransGen (currentAdjacent incident U) a b) :
    ∃ P : Set E, P ⊆ U ∧ ∀ v, isingCurrentParity incident P v = currentEnds a b v := by
  sorry

/-- On each connected union the weighted sum is unchanged by switching
the source pair. The index can range over arbitrarily large finite unions. -/
theorem current_connected_series {I : Type*} {F : I → Type*} [∀ i, Finite (F i)]
    (incident : ∀ i, V → Set (F i)) (U : ∀ i, Set (F i)) (a b : V)
    (conn : ∀ i, Relation.ReflTransGen (currentAdjacent (incident i) (U i)) a b)
    (s : V → ℕ) (hs : ∀ v, s v < 2) (w : I → ℝ) :
    (∑' i, w i * (Nat.card {C : Set (F i) // C ⊆ U i ∧
      ∀ v, isingCurrentParity (incident i) C v = s v} : ℝ)) =
    ∑' i, w i * (Nat.card {C : Set (F i) // C ⊆ U i ∧
      ∀ v, isingCurrentParity (incident i) C v = (s v + currentEnds a b v) % 2} : ℝ) := by
  sorry

end Coelestis.CriticalPhenomena
