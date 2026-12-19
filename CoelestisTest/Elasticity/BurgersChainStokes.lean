import Coelestis.Elasticity.BurgersChainStokes

open Coelestis.Elasticity

-- A triangle with one nonzero transported step gives nonzero boundary closure.
example :
    ((burgersClosure (⊤ : AddSubgroup ℤ)
      (fun e : ℕ × ℕ => ⟨if e = (0, 1) then 2 else 0, by simp⟩)
      (burgersFaceBoundary ℕ (Finsupp.single (0, 1, 2) 1))) : ℤ) = 2 := by
  simp [burgersClosure, burgersFaceBoundary]

example :
    burgersEdgeBoundary ℕ (burgersFaceBoundary ℕ (Finsupp.single (0, 1, 2) 1)) = 0 :=
  DFunLike.congr_fun (burgers_edge_boundary_face_boundary ℕ) _
