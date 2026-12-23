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

/-! EA-45 tests of the discrete Stokes, gauge and Frank-balance theorems on a step field
with one nonzero transported step `(0, 1) ↦ 2`. -/

/-- The step field: `2` on the edge `(0, 1)`, zero elsewhere. -/
private def chainStep (e : ℕ × ℕ) : (⊤ : AddSubgroup ℤ) :=
  ⟨if e = (0, 1) then 2 else 0, by simp⟩

/-- Discrete Stokes: the face circulation `2` of the triangle `(0, 1, 2)` equals the closure
of its boundary. -/
example :
    ((burgersClosure (⊤ : AddSubgroup ℤ) chainStep
      (burgersFaceBoundary ℕ (Finsupp.single (0, 1, 2) 1))) : ℤ) = 2 := by
  rw [← burgers_discrete_stokes]
  simp [burgersClosure, chainStep]

/-- Gauge invariance: on the closed boundary of the triangle, changing the lattice reference
at vertex `v` by `v` leaves the nonzero closure `2` unchanged. -/
example :
    ((burgersClosure (⊤ : AddSubgroup ℤ)
      (fun e : ℕ × ℕ => chainStep e +
        ((⟨(e.2 : ℤ), by simp⟩ : (⊤ : AddSubgroup ℤ)) - ⟨(e.1 : ℤ), by simp⟩))
      (burgersFaceBoundary ℕ (Finsupp.single (0, 1, 2) 1))) : ℤ) = 2 := by
  rw [burgers_closure_vertex_gauge (⊤ : AddSubgroup ℤ) chainStep
    (fun v : ℕ => (⟨(v : ℤ), by simp⟩ : (⊤ : AddSubgroup ℤ)))
    _ (DFunLike.congr_fun (burgers_edge_boundary_face_boundary ℕ) _)]
  simp [burgersClosure, burgersFaceBoundary, chainStep]

/-- Frank balance: the faces of the tetrahedron `(0, 1, 2, 3)` carry nonzero circulations
(`2` on `(0, 1, 2)` and on `(0, 1, 3)`), yet their oriented sum vanishes. -/
example :
    ((chainStep (1, 2) - chainStep (0, 2) + chainStep (0, 1) : (⊤ : AddSubgroup ℤ)) : ℤ) = 2 ∧
    ((chainStep (1, 3) - chainStep (0, 3) + chainStep (0, 1) : (⊤ : AddSubgroup ℤ)) : ℤ) = 2 ∧
    burgersClosure (⊤ : AddSubgroup ℤ)
      (fun f : ℕ × ℕ × ℕ => chainStep (f.2.1, f.2.2) - chainStep (f.1, f.2.2) +
        chainStep (f.1, f.2.1))
      (burgersCellBoundary ℕ (Finsupp.single (0, 1, 2, 3) 1)) = 0 :=
  ⟨by simp [chainStep], by simp [chainStep],
    burgers_finite_volume_frank_balance (⊤ : AddSubgroup ℤ) chainStep _⟩
