import Coelestis.Kinetics.DirectedMatrixTree

/-! # Tests: KN-14 (extension draft) · Directed matrix-tree theorem as a determinant

Nonvacuity witnesses and known answers. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false

namespace CoelestisTest.Kinetics

open Coelestis.Kinetics Matrix

/-- Known answer for one non-root vertex: the only tree is the edge to the root. The self-loop
weight `7` cancels. -/
example : (reducedLaplacian (V := Fin 1) (fun _ t => if t = none then (5 : ℤ) else 7)).det = 5 := by
  simp [reducedLaplacian, Fintype.sum_option]

/-- Known answer for two non-root vertices with edge weights `a, b` to the root and `c : 0 → 1`,
`d : 1 → 0`: the three trees give `ab + ad + cb`. -/
example (a b c d : ℤ) :
    (reducedLaplacian (V := Fin 2)
      (![fun t => t.elim a ![0, c], fun t => t.elim b ![d, 0]])).det = a * b + a * d + c * b := by
  rw [Matrix.det_fin_two]
  simp [reducedLaplacian, Fintype.sum_option, Fin.sum_univ_two]
  ring

/-- The two-cycle `0 → 1 → 0` never reaches the root, so it is not counted. -/
example : ¬ ReachesRoot (V := Fin 2) ![some 1, some 0] := by
  intro h
  obtain ⟨m, hm⟩ := h 0
  have key : ∀ m : ℕ, ∀ i : Fin 2,
      (rootedStep (![some 1, some 0] : Fin 2 → Option (Fin 2)))^[m] (some i) ≠ none := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [Function.iterate_succ_apply]
      fin_cases i
      · exact ih 1
      · exact ih 0
  exact key m 0 hm

end CoelestisTest.Kinetics
