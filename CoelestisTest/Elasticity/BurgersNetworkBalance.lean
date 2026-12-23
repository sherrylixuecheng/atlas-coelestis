import Coelestis.Elasticity.BurgersNetworkBalance

set_option autoImplicit false
open Coelestis.Elasticity

example (L : AddSubgroup ℤ) (charge : Unit → L) :
    burgersNetworkCut L ({false, true} : Finset Bool) ({()} : Finset Unit)
      (fun _ => false) (fun _ => true) charge = 0 := by
  simp [burgersNetworkCut]

/-- Known answer: one edge leaving the region `{false}` carries charge `5` out. -/
example :
    burgersNetworkCut (⊤ : AddSubgroup ℤ) ({false} : Finset Bool) ({()} : Finset Unit)
      (fun _ => false) (fun _ => true) (fun _ => ⟨5, AddSubgroup.mem_top 5⟩) =
      ⟨5, AddSubgroup.mem_top 5⟩ := by
  simp [burgersNetworkCut]

/-- Non-vacuity of the cellular incidence hypothesis: the region `{false}` has one
outgoing edge whose face chain is the boundary of a single cell `c`, and that cell is
the link volume of the vertex. The cut charge through the region then vanishes. -/
example (step : Bool × Bool → (⊤ : AddSubgroup ℤ)) (c : Bool × Bool × Bool × Bool) :
    burgersNetworkCut (⊤ : AddSubgroup ℤ) ({false} : Finset Bool) ({()} : Finset Unit)
      (fun _ => false) (fun _ => true)
      (fun _ => burgersClosure (⊤ : AddSubgroup ℤ) step
        (burgersFaceBoundary Bool (burgersCellBoundary Bool (Finsupp.single c 1)))) = 0 :=
  burgersNetworkCut_eq_zero_of_cell_links (⊤ : AddSubgroup ℤ) {false} {()} (fun _ => false)
    (fun _ => true) step (fun _ => burgersCellBoundary Bool (Finsupp.single c 1))
    (fun _ => Finsupp.single c 1)
    (by
      intro v hv
      rw [Finset.mem_singleton] at hv
      subst hv
      simp)

/-! EA-46: a witness with nonzero edge charges. A chain `0 → 1 → 2 → 3` of three edges
carries the same face chain, the triangle `(0, 1, 2)`, whose closure under the step field
`(0, 1) ↦ 2` is the nonzero charge `2`. At the interior vertices `1` and `2` the incoming and
outgoing face chains coincide, so the incidence holds with empty link volumes. The region
`{1, 2}` has the interior edge `1 → 2` and two cut edges whose charges `∓2` cancel. -/

/-- The step field: `2` on the edge `(0, 1)`, zero elsewhere. -/
private def netStep (e : ℕ × ℕ) : (⊤ : AddSubgroup ℤ) :=
  ⟨if e = (0, 1) then 2 else 0, by simp⟩

/-- Each edge carries the face chain of one triangle. -/
private noncomputable def netFace (_e : Fin 3) : (ℕ × ℕ × ℕ) →₀ ℤ :=
  Finsupp.single (0, 1, 2) 1

/-- Known answer: every edge charge is `2`, not zero. -/
example (e : Fin 3) :
    ((burgersClosure (⊤ : AddSubgroup ℤ) netStep
      (burgersFaceBoundary ℕ (netFace e))) : ℤ) = 2 := by
  simp [burgersClosure, burgersFaceBoundary, netFace, netStep]

/-- Non-vacuity with nonzero charges: the cut through `{1, 2}` vanishes by cancellation. -/
example :
    burgersNetworkCut (⊤ : AddSubgroup ℤ) ({1, 2} : Finset ℕ) (Finset.univ : Finset (Fin 3))
      (fun e => (e : ℕ)) (fun e => (e : ℕ) + 1)
      (fun e => burgersClosure (⊤ : AddSubgroup ℤ) netStep
        (burgersFaceBoundary ℕ (netFace e))) = 0 :=
  burgersNetworkCut_eq_zero_of_cell_links (⊤ : AddSubgroup ℤ) ({1, 2} : Finset ℕ)
    (Finset.univ : Finset (Fin 3)) (fun e : Fin 3 => (e : ℕ)) (fun e : Fin 3 => (e : ℕ) + 1)
    netStep netFace (fun _ => 0)
    (by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [Fin.sum_univ_three, netFace])
