import Coelestis.Electromagnetism.ElectrostaticUniquenessBox

/-!
# Tests for EL-18.5–EL-18.7 · Green's identity and uniqueness on a box

Known answers: for the coordinate function `x₀`, `∂₀x₀ = 1`, `∂₁x₀ = 0`, and its coordinate
Laplacian vanishes.

Witnesses on the unit cube `[0, 1]³`: the Dirichlet hypotheses hold for `u = v = x₀`; the
Neumann hypotheses hold for the distinct potentials `u = x₀ + 5` and `v = x₀`, whose difference
is the nonzero constant `5`.
-/

set_option autoImplicit false

open Set Coelestis.Electromagnetism

private theorem fderiv_coord (j : Fin 3) (x : Fin 3 → ℝ) :
    fderiv ℝ (fun y : Fin 3 → ℝ => y j) x = ContinuousLinearMap.proj j :=
  (hasFDerivAt_apply j x).fderiv

/-- Known answer: coordinate partial derivatives of `x₀`. -/
example (x : Fin 3 → ℝ) :
    boxPartial (fun y => y 0) 0 x = 1 ∧ boxPartial (fun y => y 0) 1 x = 0 := by
  simp [boxPartial, fderiv_coord]

private theorem partial_coord (j i : Fin 3) :
    boxPartial (fun y : Fin 3 → ℝ => y j) i = fun _ => (Pi.single i 1 : Fin 3 → ℝ) j := by
  funext x
  simp [boxPartial, fderiv_coord]

/-- Known answer: `x₀` is harmonic. -/
example (x : Fin 3 → ℝ) : boxLaplacian (fun y => y 0) x = 0 := by
  simp [boxLaplacian, partial_coord, boxPartial]

/-- Witness: all Dirichlet hypotheses hold on the unit cube. -/
example : EqOn (fun y : Fin 3 → ℝ => y 0) (fun y => y 0) (Icc 0 1) :=
  box_dirichlet_unique 0 1 (fun _ => by norm_num) _ _ (by fun_prop) (by fun_prop)
    (fun _ _ => rfl) (fun _ _ _ => rfl)

private theorem partial_shift :
    boxPartial (fun y : Fin 3 → ℝ => y 0 + 5) = boxPartial (fun y => y 0) := by
  funext i x
  simp only [boxPartial, fderiv_add_const]

/-- Witness: distinct potentials with equal sources and equal normal derivatives. -/
example : ∃ c : ℝ,
    EqOn ((fun y : Fin 3 → ℝ => y 0 + 5) - fun y => y 0) (fun _ => c) (Icc 0 1) :=
  box_neumann_unique 0 1 (fun _ => by norm_num) _ _
    (by fun_prop) (by fun_prop)
    (fun _ _ => by
      unfold boxLaplacian
      rw [partial_shift])
    (fun _ _ _ _ => by rw [partial_shift])
