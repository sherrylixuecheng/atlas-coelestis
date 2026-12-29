import Coelestis.CriticalPhenomena.FSSInfiniteVolumeLimit
import CoelestisShared.CriticalPhenomena.FSSInfiniteVolumeBox
import GibbsMeasure.Model.Ising
import GibbsMeasure.Potential.NearestNeighbour

/-!
# CP-18 · Vector-spin box energy as a nearest-neighbour Hamiltonian

The FSS box energy is the Hamiltonian of the vendored symmetrised
nearest-neighbour potential on the lattice graph. The bond interaction is
`β/2` times the squared distance between the vector spins. Every bond that
meets the volume occurs twice in the FSS ordered sum, including a bond
crossing its boundary. The potential counts that bond once.

The equality covers arbitrary cube-valued exterior configurations. No
unit-length hypothesis is needed for this energy identity.

Catalogue family CP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory MeasureTheory.GibbsMeasure

namespace Coelestis.CriticalPhenomena

/-- The vector-spin bond potential corresponding to FSS inverse temperature `β`.
The parameter is included in the potential, so the Gibbs specification uses
inverse temperature one. -/
noncomputable def fssIVVectorPotential (d N : ℕ) (β : ℝ) :
    Potential (Fin d → ℤ) (Fin N → Set.Icc (-1 : ℝ) 1) :=
  Potential.nearestNeighbourSym (latticeGraph d) fun u v =>
    β / 2 * ∑ k, ((u k : ℝ) - (v k : ℝ)) ^ 2

private theorem fss_vector_graph_adj_iff {d : ℕ} (u v : Fin d → ℤ) :
    (∃ i, v - u = Pi.single i 1 ∨ u - v = Pi.single i 1) ↔
      (latticeGraph d).Adj u v := by
  classical
  constructor
  · have hStep (x y : Fin d → ℤ) (i : Fin d) (h : x - y = Pi.single i 1) :
        (latticeGraph d).Adj x y := by
      change ∑ j, (x j - y j).natAbs = 1
      change ∑ j, ((x - y) j).natAbs = 1
      rw [h, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [hj]
      · simp
    rintro ⟨i, hi | hi⟩
    · exact (hStep v u i hi).symm
    · exact hStep u v i hi
  · intro h
    obtain ⟨i, s, hs, rfl⟩ := latticeGraph_adj_decomp h
    refine ⟨i, ?_⟩
    rcases hs with rfl | rfl
    · left
      ext j
      by_cases hj : j = i
      · subst j
        simp <;> omega
      · simp [Function.update_of_ne hj, hj]
    · right
      ext j
      by_cases hj : j = i
      · subst j
        simp <;> omega
      · simp [Function.update_of_ne hj, hj]

private theorem fss_vector_nbhd_of_touch {d : ℕ} {Λ : Finset (Fin d → ℤ)}
    {u v : Fin d → ℤ} (hAdj : (latticeGraph d).Adj u v) (hTouch : u ∈ Λ ∨ v ∈ Λ) :
    u ∈ fssIVBoxNbhd Λ ∧ v ∈ fssIVBoxNbhd Λ := by
  classical
  have hSelf (x : Fin d → ℤ) (hx : x ∈ Λ) : x ∈ fssIVBoxNbhd Λ :=
    Finset.mem_biUnion.mpr ⟨x, hx, fssIV_mem_nbhd.mpr fun k => by simp⟩
  have hNeighbor (x y : Fin d → ℤ) (hx : x ∈ Λ)
      (hxy : (latticeGraph d).Adj x y) : y ∈ fssIVBoxNbhd Λ := by
    refine Finset.mem_biUnion.mpr ⟨x, hx, fssIV_mem_nbhd.mpr ?_⟩
    obtain ⟨i, hi | hi⟩ := (fss_vector_graph_adj_iff x y).2 hxy
    · intro j
      change |(y - x) j| ≤ 1
      rw [hi]
      exact fssIV_single_abs_le i j
    · intro j
      have hj : y j - x j = -((Pi.single i 1 : Fin d → ℤ) j) := by
        have hj' := congrFun hi j
        change x j - y j = _ at hj'
        omega
      rw [hj, abs_neg]
      exact fssIV_single_abs_le i j
  rcases hTouch with h | h
  · exact ⟨hSelf u h, hNeighbor u v h hAdj⟩
  · exact ⟨hNeighbor v u h hAdj.symm, hSelf v h⟩

/-- The FSS energy and the vendored nearest-neighbour Hamiltonian agree on
every finite volume and configuration. -/
theorem fssIVBoxEnergy_eq_vectorHamiltonian {d N : ℕ} (β : ℝ)
    (Λ : Finset (Fin d → ℤ)) (η : fssIVConfig d N) :
    fssIVBoxEnergy β Λ η = (fssIVVectorPotential d N β).hamiltonian Λ η := by
  classical
  let X := Fin d → ℤ
  let G := latticeGraph d
  let U := fssIVBoxNbhd Λ
  let B := G.bondsOf Λ
  let E := Fin N → Set.Icc (-1 : ℝ) 1
  let bond (u v : E) : ℝ := β / 2 * ∑ k, ((u k : ℝ) - (v k : ℝ)) ^ 2
  have hSymm (u v : E) : bond u v = bond v u := by
    unfold bond
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  let W : Sym2 X → ℝ := Sym2.lift ⟨fun u v => bond (η u) (η v), fun u v => hSymm (η u) (η v)⟩
  let P : Finset (X × X) :=
    (U ×ˢ U).filter fun q => G.Adj q.1 q.2 ∧ (q.1 ∈ Λ ∨ q.2 ∈ Λ)
  have hMem (u v : X) : (u, v) ∈ P ↔ G.Adj u v ∧ (u ∈ Λ ∨ v ∈ Λ) := by
    change (u, v) ∈ (U ×ˢ U).filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨Finset.mem_product.2 (fss_vector_nbhd_of_touch h.1 h.2), h⟩⟩
  have hMap : ∀ q ∈ P, s(q.1, q.2) ∈ B := by
    rintro ⟨u, v⟩ h
    exact SimpleGraph.mk_mem_bondsOf.2 ((hMem u v).1 h)
  have hOrdered :
      (∑ u ∈ U, ∑ v ∈ U, if u ∈ Λ ∨ v ∈ Λ then
        fssIVLatticeCoupling β u v * ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2
        else 0) = ∑ q ∈ P, 2 * W s(q.1, q.2) := by
    change _ = ∑ q ∈ (U ×ˢ U).filter _, 2 * W s(q.1, q.2)
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases hTouch : u ∈ Λ ∨ v ∈ Λ
    · by_cases hAdj : G.Adj u v
      · rw [if_pos hTouch, if_pos ⟨hAdj, hTouch⟩]
        have hCoupling : fssIVLatticeCoupling β u v = β := by
          exact if_pos ((fss_vector_graph_adj_iff u v).2 hAdj)
        rw [hCoupling]
        change _ = 2 * (β / 2 * ∑ k, ((η u k : ℝ) - (η v k : ℝ)) ^ 2)
        ring
      · have hCoupling : fssIVLatticeCoupling β u v = 0 := by
          exact if_neg (fun h => hAdj ((fss_vector_graph_adj_iff u v).1 h))
        have hBoth : ¬ (G.Adj u v ∧ (u ∈ Λ ∨ v ∈ Λ)) := fun h => hAdj h.1
        rw [if_pos hTouch, if_neg hBoth, hCoupling, zero_mul]
    · have hBoth : ¬ (G.Adj u v ∧ (u ∈ Λ ∨ v ∈ Λ)) := fun h => hTouch h.2
      rw [if_neg hTouch, if_neg hBoth]
  have hTwice : (∑ q ∈ P, W s(q.1, q.2)) = ∑ b ∈ B, 2 * W b := by
    rw [← Finset.sum_fiberwise_of_maps_to' hMap W]
    refine Finset.sum_congr rfl fun b hb => ?_
    revert hb
    refine Sym2.inductionOn b fun u v hb => ?_
    obtain ⟨hAdj, hTouch⟩ := SimpleGraph.mk_mem_bondsOf.1 hb
    have huv := (hMem u v).2 ⟨hAdj, hTouch⟩
    have hvu := (hMem v u).2 ⟨hAdj.symm, hTouch.symm⟩
    have hFiber : (P.filter fun q => s(q.1, q.2) = s(u, v)) = {(u, v), (v, u)} := by
      ext q
      rcases q with ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Prod.mk.injEq, Sym2.eq_iff]
      constructor
      · exact And.right
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨hvu, Or.inr ⟨rfl, rfl⟩⟩
    have hNe : (u, v) ≠ (v, u) := fun h => hAdj.ne (congrArg Prod.fst h)
    rw [hFiber, Finset.sum_insert (by simpa using hNe), Finset.sum_singleton]
    ring
  have hFSS : fssIVBoxEnergy β Λ η = ∑ b ∈ B, W b := by
    unfold fssIVBoxEnergy
    rw [hOrdered, ← Finset.mul_sum, hTwice, ← Finset.mul_sum]
    ring
  let Φ := fssIVVectorPotential d N β
  have hZero (A : Finset X) (hA : A ∉ B.image Sym2.toFinset) :
      Φ.hamiltonianTerms Λ η A = 0 := by
    by_cases hDisj : Disjoint A Λ
    · exact Potential.hamiltonianTerms_of_disjoint hDisj η
    rw [Potential.hamiltonianTerms_of_not_disjoint hDisj]
    change Potential.nearestNeighbourSym G bond A η = 0
    apply Potential.nearestNeighbourSym_apply_of_not
    rintro ⟨hCard, u, hu, v, hv, hAdj⟩
    have hPair : ({u, v} : Finset X) = A :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by
          rw [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hu
          · exact hv)
        (by rw [hCard, Finset.card_pair hAdj.ne])
    obtain ⟨x, hxA, hxΛ⟩ := Finset.not_disjoint_iff.1 hDisj
    rw [← hPair, Finset.mem_insert, Finset.mem_singleton] at hxA
    have hTouch : u ∈ Λ ∨ v ∈ Λ := by
      rcases hxA with rfl | rfl
      · exact Or.inl hxΛ
      · exact Or.inr hxΛ
    exact hA (Finset.mem_image.2 ⟨s(u, v), SimpleGraph.mk_mem_bondsOf.2 ⟨hAdj, hTouch⟩,
      Sym2.toFinset_mk_eq.trans hPair⟩)
  have hBond (b : Sym2 X) (hb : b ∈ B) : Φ.hamiltonianTerms Λ η b.toFinset = W b := by
    revert hb
    refine Sym2.inductionOn b fun u v hb => ?_
    obtain ⟨hAdj, hTouch⟩ := SimpleGraph.mk_mem_bondsOf.1 hb
    have hDisj : ¬ Disjoint (s(u, v).toFinset) Λ := by
      rw [Sym2.toFinset_mk_eq, Finset.not_disjoint_iff]
      rcases hTouch with hu | hv
      · exact ⟨u, by simp, hu⟩
      · exact ⟨v, by simp, hv⟩
    rw [Potential.hamiltonianTerms_of_not_disjoint hDisj, Sym2.toFinset_mk_eq]
    exact Potential.nearestNeighbourSym_pair_of_symm hSymm hAdj η
  have hSum : HasSum (Φ.hamiltonianTerms Λ η)
      (∑ A ∈ B.image Sym2.toFinset, Φ.hamiltonianTerms Λ η A) :=
    hasSum_sum_of_ne_finset_zero hZero
  have hHam : Φ.hamiltonian Λ η = ∑ b ∈ B, W b := by
    unfold Potential.hamiltonian
    rw [hSum.volume.tsum_eq, Finset.sum_image (toFinset_injOn_bondsOf Λ)]
    exact Finset.sum_congr rfl hBond
  exact hFSS.trans hHam.symm

end Coelestis.CriticalPhenomena
