import Coelestis.Elasticity.DiscreteBurgersClosure

/-!
# EA-08 · Discrete Stokes and lattice-reference invariance

Finite integer chains use ordered edges, triangles and tetrahedra. Their
boundaries use alternating face signs. The edge boundary of a triangle
boundary vanishes, and the triangle boundary of a tetrahedron boundary
vanishes. Consequently closure is invariant under changing lattice
references at vertices on any closed edge chain. Closure of the boundary
of a summed surface equals its integrated face curvature, and that
curvature has zero flux through the boundary of any finite tetrahedron
chain. The geometric identification of measured circuits with these
chains and continuum or core models are outside this result.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Elasticity

/-- The terminal vertex minus the initial vertex. -/
noncomputable def burgersEdgeBoundary (A : Type*) :
    ((A × A) →₀ ℤ) →ₗ[ℤ] (A →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun e => Finsupp.single e.2 1 - Finsupp.single e.1 1

/-- Alternating edge boundary of an ordered triangle. -/
noncomputable def burgersFaceBoundary (A : Type*) :
    ((A × A × A) →₀ ℤ) →ₗ[ℤ] ((A × A) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun f =>
    Finsupp.single (f.2.1, f.2.2) 1 - Finsupp.single (f.1, f.2.2) 1 +
      Finsupp.single (f.1, f.2.1) 1

/-- Alternating triangle boundary of an ordered tetrahedron. -/
noncomputable def burgersCellBoundary (A : Type*) :
    ((A × A × A × A) →₀ ℤ) →ₗ[ℤ] ((A × A × A) →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun v =>
    Finsupp.single (v.2.1, v.2.2.1, v.2.2.2) 1 -
      Finsupp.single (v.1, v.2.2.1, v.2.2.2) 1 +
      Finsupp.single (v.1, v.2.1, v.2.2.2) 1 -
      Finsupp.single (v.1, v.2.1, v.2.2.1) 1

/-- The boundary of a triangle chain is a closed edge chain. -/
theorem burgers_edge_boundary_face_boundary (A : Type*) :
    (burgersEdgeBoundary A).comp (burgersFaceBoundary A) = 0 := by
  apply Finsupp.lhom_ext
  intro f z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, burgersFaceBoundary,
    Finsupp.linearCombination_single, map_smul, map_add, map_sub,
    burgersEdgeBoundary, one_smul, smul_add, smul_sub]
  abel

/-- Any tetrahedral chain has closed oriented boundary. -/
theorem burgers_face_boundary_cell_boundary (A : Type*) :
    (burgersFaceBoundary A).comp (burgersCellBoundary A) = 0 := by
  apply Finsupp.lhom_ext
  intro v z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, burgersCellBoundary,
    Finsupp.linearCombination_single, map_smul, map_add, map_sub,
    burgersFaceBoundary, one_smul, smul_add, smul_sub]
  abel

/-- Evaluating face circulation on a surface equals closure of its edge boundary. -/
theorem burgers_discrete_stokes {E A : Type*} [AddCommGroup E] (L : AddSubgroup E)
    (step : A × A → L) (surface : (A × A × A) →₀ ℤ) :
    burgersClosure L
      (fun f : A × A × A => step (f.2.1, f.2.2) - step (f.1, f.2.2) +
        step (f.1, f.2.1)) surface =
      burgersClosure L step (burgersFaceBoundary A surface) := by
  have h : burgersClosure L
      (fun f : A × A × A => step (f.2.1, f.2.2) - step (f.1, f.2.2) +
        step (f.1, f.2.1)) = (burgersClosure L step).comp (burgersFaceBoundary A) := by
    apply Finsupp.lhom_ext
    intro f z
    simp only [burgersClosure, burgersFaceBoundary, LinearMap.comp_apply,
      Finsupp.linearCombination_single, map_smul, map_add, map_sub, one_smul]
  exact DFunLike.congr_fun h surface

/-- Integrated circulation over the oriented boundary of a volume is zero. -/
theorem burgers_finite_volume_frank_balance {E A : Type*} [AddCommGroup E]
    (L : AddSubgroup E) (step : A × A → L) (volume : (A × A × A × A) →₀ ℤ) :
    burgersClosure L
      (fun f : A × A × A => step (f.2.1, f.2.2) - step (f.1, f.2.2) +
        step (f.1, f.2.1)) (burgersCellBoundary A volume) = 0 := by
  rw [burgers_discrete_stokes]
  have h : burgersFaceBoundary A (burgersCellBoundary A volume) = 0 :=
    DFunLike.congr_fun (burgers_face_boundary_cell_boundary A) volume
  rw [h, map_zero]

/-- A vertex-dependent change of lattice reference leaves closure on cycles fixed. -/
theorem burgers_closure_vertex_gauge {E A : Type*} [AddCommGroup E] (L : AddSubgroup E)
    (step : A × A → L) (reference : A → L) (c : (A × A) →₀ ℤ)
    (hc : burgersEdgeBoundary A c = 0) :
    burgersClosure L (fun e : A × A => step e + (reference e.2 - reference e.1)) c =
      burgersClosure L step c := by
  have h : burgersClosure L (fun e : A × A => step e + (reference e.2 - reference e.1)) =
      burgersClosure L step + (burgersClosure L reference).comp (burgersEdgeBoundary A) := by
    apply Finsupp.lhom_ext
    intro e z
    simp only [burgersClosure, burgersEdgeBoundary, LinearMap.add_apply, LinearMap.comp_apply,
      Finsupp.linearCombination_single, map_smul, map_sub, one_smul, smul_add]
  rw [h, LinearMap.add_apply, LinearMap.comp_apply, hc, map_zero, add_zero]

end Coelestis.Elasticity
