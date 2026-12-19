import Coelestis.Elasticity.BurgersChainStokes

/-!
# Burgers flux conservation on a finite dislocation network (EA-08 supplement)

At each dual vertex, suppose the incoming and outgoing oriented face chains
assemble the cellular boundary of its enclosed link volume. Discrete Stokes
then gives Frank balance at every vertex. Summing that identity over any
finite vertex region cancels each internal edge, so the signed Burgers
charge through the cut is zero. The incidence hypothesis records the
geometric realization of the links. Constructing it from a lattice
displacement field remains open.
-/

open scoped BigOperators

namespace Coelestis.Elasticity

set_option autoImplicit false


/-- The signed outgoing Burgers charge through the boundary of a vertex region. -/
noncomputable def burgersNetworkCut {E V A : Type*} [AddCommGroup E] [DecidableEq V]
    (L : AddSubgroup E) (region : Finset V) (edges : Finset A)
    (src dst : A → V) (charge : A → L) : L :=
  ∑ e ∈ edges,
    ((if src e ∈ region then charge e else 0) - (if dst e ∈ region then charge e else 0))

/-- Summing signed incidence balances over a region gives its cut flux. -/
theorem burgersNetworkCut_eq_sum_vertex_flux {E V A : Type*}
    [AddCommGroup E] [DecidableEq V]
    (L : AddSubgroup E) (region : Finset V) (edges : Finset A)
    (src dst : A → V) (charge : A → L) :
    burgersNetworkCut L region edges src dst charge =
      ∑ v ∈ region, ∑ e ∈ edges,
        ((if src e = v then charge e else 0) - (if dst e = v then charge e else 0)) := by
  unfold burgersNetworkCut
  rw [Finset.sum_comm (s := region) (t := edges)]
  apply Finset.sum_congr rfl
  intro e _
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq]

/-- If the cellular links realize the graph incidence, every regional cut
has zero total charge. Interior edge charges cancel regardless of degree. -/
theorem burgersNetworkCut_eq_zero_of_cell_links {E P V A : Type*}
    [AddCommGroup E] [DecidableEq V]
    (L : AddSubgroup E) (region : Finset V) (edges : Finset A)
    (src dst : A → V) (step : P × P → L)
    (face : A → ((P × P × P) →₀ ℤ)) (link : V → ((P × P × P × P) →₀ ℤ))
    (hIncidence : ∀ v ∈ region, burgersCellBoundary P (link v) =
      ∑ e ∈ edges,
        ((if src e = v then face e else 0) - (if dst e = v then face e else 0))) :
    burgersNetworkCut L region edges src dst
      (fun e => burgersClosure L step (burgersFaceBoundary P (face e))) = 0 := by
  rw [burgersNetworkCut_eq_sum_vertex_flux]
  apply Finset.sum_eq_zero
  intro v hv
  have hCell : burgersFaceBoundary P (burgersCellBoundary P (link v)) = 0 :=
    DFunLike.congr_fun (burgers_face_boundary_cell_boundary P) (link v)
  have hZero : burgersClosure L step (burgersFaceBoundary P (burgersCellBoundary P (link v))) =
      0 := by rw [hCell, map_zero]
  rw [hIncidence v hv, map_sum, map_sum] at hZero
  refine Eq.trans ?_ hZero
  apply Finset.sum_congr rfl
  intro e _
  by_cases hs : src e = v <;> by_cases hd : dst e = v <;> simp [hs, hd]
end Coelestis.Elasticity
