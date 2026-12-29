import Coelestis.SolidState.SellingReduction
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Selling graphs of obtuse superbases: six zero patterns and their symmetries (SS-11)

**Theory.** After Selling reduction (SS-31) every lattice `L ⊆ ℝ³` has an obtuse superbase
`v₀, …, v₃` (four vectors with `Σ vᵢ = 0` spanning `L`, with `⟪vᵢ, vⱼ⟫ ≤ 0` for `i ≠ j`). Its six
Selling parameters `pᵢⱼ = -⟪vᵢ, vⱼ⟫ ≥ 0` sit on the six edges of the complete graph on four
vertices. The pattern of vanishing parameters and the permutations of the superbase that fix the
parameters are the data from which the Delaunay (Delone) sorts and the Bravais types are read.
This file proves the finite, decidable first layer of that classification.

**Setting.** `L = span ℤ (Set.range b)` for an `ℝ`-basis `b` of `EuclideanSpace ℝ (Fin 3)`, with
the superbase notions of `Coelestis.SolidState.SellingReduction`. The six unordered pairs of
`Fin 4` are listed in the order `01, 02, 03, 12, 13, 23` (`sbFst`, `sbSnd`, inverse table
`sbPairIdx`). The *Selling graph* `sellingGraph v : Fin 6 → Bool` marks the pairs with
`⟪vᵢ, vⱼ⟫ ≠ 0`.

**Results.**
* `IsSuperbase.sellingGraph_connected`: the Selling graph of any superbase of `L` is connected
  (`GraphConnected`), because a cut with no nonzero inner product across it would make the sum of
  the vectors on one side orthogonal to itself, contradicting the linear independence of any
  three superbase vectors (SS-31.7).
* `graphConnected_relabel_cases` (finite check by kernel `decide` over the 64 edge sets and an
  explicit list of the 24 permutations of `Fin 4`, proved complete by `decide`): every connected edge set on four vertices is, after a
  relabelling of the vertices, exactly one of the six representatives `sellingGraphRep r`:
  `K₄` (no zero), `K₄` minus an edge (one zero), the four-cycle (two zeros on disjoint pairs),
  the triangle with a pendant edge (two zeros at a common vertex), the path on four vertices and the
  star `K₁,₃` (three zeros each). `sellingGraphRep_inequivalent` shows the six are pairwise
  inequivalent.
* `obtuse_superbase_selling_graph_cases` and `exists_obtuse_superbase_selling_graph`: every obtuse
  superbase can be relabelled so that its Selling graph is one of the six representatives; hence
  every lattice in `ℝ³` has an obtuse superbase with one of these six zero patterns.
* `selling_three_zero_orthogonal_basis`: in the path and star cases the lattice has a pairwise
  orthogonal `ℤ`-basis; `selling_pendant_orthogonal_split`: in the triangle-with-pendant case one
  basis vector is orthogonal to the other two.
* `sellingSymmetry_linearIsometry`: a permutation `σ` of the superbase that preserves every Selling
  parameter, `⟪v (σ i), v (σ j)⟫ = ⟪vᵢ, vⱼ⟫` for `i ≠ j`, is induced by a linear isometry of `ℝ³`
  that maps `L` onto `L`; so the symmetries of the Selling parameter pattern are lattice symmetries
  (elements of the holohedry).

**Proof sketch.** Connectivity: Gram expansion of `Σ_{i ∈ S} vᵢ` plus linear independence. The six
cases: a kernel `decide` over explicit finite data (no `native_decide`). Relabelling: permuting a
superbase preserves the sum, the span and obtuseness. Orthogonal bases: read off the zero
parameters and `‖vᵢ‖² = -Σ_{j ≠ i} ⟪vᵢ, vⱼ⟫`. Isometry: define the linear map on the basis
`v₁, v₂, v₃`, then compare the two inner-product bilinear forms on that basis.

**Not covered.** The equalities among the nonzero Selling parameters beyond the symmetry statement
above, i.e. the list of the 24 Delaunay sorts; the non-uniqueness of the obtuse superbase when
parameters vanish (which identifies, for example, the path and star patterns of the same lattice);
the converse that every lattice symmetry permutes some obtuse superbase; and therefore the
assignment of sorts to the fourteen Bravais types and the exhaustion of those types. The six
zero patterns are a derived classification of Selling graphs, not a definition of Bravais types.

Catalogue id: SS-11 (partial step on top of SS-31). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidState

open scoped RealInnerProductSpace
open Submodule

/-- First vertex of the six unordered pairs of `Fin 4`, ordered `01, 02, 03, 12, 13, 23`. -/
def sbFst : Fin 6 → Fin 4 := ![0, 0, 0, 1, 1, 2]

/-- Second vertex of the six unordered pairs of `Fin 4`, ordered `01, 02, 03, 12, 13, 23`. -/
def sbSnd : Fin 6 → Fin 4 := ![1, 2, 3, 2, 3, 3]

/-- Position of the unordered pair `{a, b}` (for `a ≠ b`) in the order `01, 02, 03, 12, 13, 23`;
the diagonal entries are unused. -/
def sbPairIdx : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 0, 1, 2], ![0, 0, 3, 4], ![1, 3, 0, 5], ![2, 4, 5, 0]]

/-- The 24 permutations of `Fin 4`, as explicit functions (proof-internal enumeration). -/
private def s4Perm : Fin 24 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3],
    ![0, 1, 3, 2],
    ![0, 2, 1, 3],
    ![0, 2, 3, 1],
    ![0, 3, 1, 2],
    ![0, 3, 2, 1],
    ![1, 0, 2, 3],
    ![1, 0, 3, 2],
    ![1, 2, 0, 3],
    ![1, 2, 3, 0],
    ![1, 3, 0, 2],
    ![1, 3, 2, 0],
    ![2, 0, 1, 3],
    ![2, 0, 3, 1],
    ![2, 1, 0, 3],
    ![2, 1, 3, 0],
    ![2, 3, 0, 1],
    ![2, 3, 1, 0],
    ![3, 0, 1, 2],
    ![3, 0, 2, 1],
    ![3, 1, 0, 2],
    ![3, 1, 2, 0],
    ![3, 2, 0, 1],
    ![3, 2, 1, 0]]

/-- An edge set `E` on the vertices `Fin 4` (edge `k` joins `sbFst k` and `sbSnd k`) is connected
when every split of the vertices into two nonempty parts is crossed by an edge. -/
def GraphConnected (E : Fin 6 → Bool) : Prop :=
  ∀ S : Fin 4 → Bool, (∃ i, S i = true) → (∃ i, S i = false) →
    ∃ k, E k = true ∧ S (sbFst k) ≠ S (sbSnd k)

instance (E : Fin 6 → Bool) : Decidable (GraphConnected E) := by
  unfold GraphConnected
  infer_instance

/-- The edge set `E` after relabelling the vertices by `σ`: edge `k` of the result is present when
the pair `{σ (sbFst k), σ (sbSnd k)}` is an edge of `E`. -/
def relabelGraph (E : Fin 6 → Bool) (σ : Fin 4 → Fin 4) : Fin 6 → Bool :=
  fun k => E (sbPairIdx (σ (sbFst k)) (σ (sbSnd k)))

/-- The six representative Selling graphs (edges = nonzero parameters), pairs ordered
`01, 02, 03, 12, 13, 23`:
`0`: `K₄`; `1`: `K₄` without `01`; `2`: four-cycle `0-2-1-3-0` (zeros `01`, `23`);
`3`: triangle `123` with pendant edge `03` (zeros `01`, `02`);
`4`: path `0-3-2-1` (zeros `01`, `02`, `13`); `5`: star centred at `3` (zeros `01`, `02`, `12`). -/
def sellingGraphRep : Fin 6 → Fin 6 → Bool :=
  ![![true, true, true, true, true, true],
    ![false, true, true, true, true, true],
    ![false, true, true, true, true, false],
    ![false, false, true, true, true, true],
    ![false, false, true, true, false, true],
    ![false, false, true, false, true, true]]

/-- The Selling graph of a family of four vectors: pair `k` is an edge when the inner product of
its two vectors is nonzero (the Selling parameter is positive, for an obtuse superbase). -/
noncomputable def sellingGraph (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) : Fin 6 → Bool :=
  fun k => decide (⟪v (sbFst k), v (sbSnd k)⟫ ≠ 0)

/-! ### Finite combinatorics -/

private theorem sbFst_ne_sbSnd (k : Fin 6) : sbFst k ≠ sbSnd k := by
  revert k
  decide

private theorem sbPairIdx_spec (a c : Fin 4) (hac : a ≠ c) :
    (sbFst (sbPairIdx a c) = a ∧ sbSnd (sbPairIdx a c) = c) ∨
      (sbFst (sbPairIdx a c) = c ∧ sbSnd (sbPairIdx a c) = a) := by
  revert a c
  decide

private theorem s4Perm_injective (i : Fin 24) : Function.Injective (s4Perm i) := by
  revert i
  decide

private theorem graphConnected_relabel_cases_bool :
    ∀ b0 b1 b2 b3 b4 b5 : Bool, GraphConnected ![b0, b1, b2, b3, b4, b5] →
      ∃ i : Fin 24, ∃ r : Fin 6,
        relabelGraph ![b0, b1, b2, b3, b4, b5] (s4Perm i) = sellingGraphRep r := by
  decide +kernel

private theorem s4Perm_complete_bool : ∀ a b c d : Fin 4, Function.Injective ![a, b, c, d] →
    ∃ i : Fin 24, ![a, b, c, d] = s4Perm i := by
  decide +kernel

private theorem s4Perm_complete (σ : Equiv.Perm (Fin 4)) : ∃ i : Fin 24, ⇑σ = s4Perm i := by
  have hσ : ⇑σ = ![σ 0, σ 1, σ 2, σ 3] := by
    funext k
    fin_cases k <;> rfl
  rw [hσ]
  exact s4Perm_complete_bool _ _ _ _ (hσ ▸ σ.injective)

private theorem sellingGraphRep_inequivalent_list :
    ∀ (i : Fin 24) (r r' : Fin 6), r ≠ r' →
      relabelGraph (sellingGraphRep r) (s4Perm i) ≠ sellingGraphRep r' := by
  decide +kernel

/-- **Six connected graphs on four vertices.** Every connected edge set on `Fin 4` becomes one of
the six representatives after relabelling the vertices by a permutation. -/
theorem graphConnected_relabel_cases (E : Fin 6 → Bool) (hConn : GraphConnected E) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ r : Fin 6, relabelGraph E σ = sellingGraphRep r := by
  have hE : E = ![E 0, E 1, E 2, E 3, E 4, E 5] := by
    funext k
    fin_cases k <;> rfl
  rw [hE] at hConn
  obtain ⟨i, r, hr⟩ := graphConnected_relabel_cases_bool _ _ _ _ _ _ hConn
  refine ⟨Equiv.ofBijective (s4Perm i)
    (Finite.injective_iff_bijective.1 (s4Perm_injective i)), r, ?_⟩
  rw [hE]
  exact hr

/-- The six representatives are pairwise inequivalent: no relabelling of the vertices turns one
into another. -/
theorem sellingGraphRep_inequivalent (σ : Equiv.Perm (Fin 4)) (r r' : Fin 6) (hNe : r ≠ r') :
    relabelGraph (sellingGraphRep r) σ ≠ sellingGraphRep r' := by
  obtain ⟨i, hi⟩ := s4Perm_complete σ
  rw [hi]
  exact sellingGraphRep_inequivalent_list i r r' hNe

/-- The six representatives are connected. -/
theorem sellingGraphRep_connected (r : Fin 6) : GraphConnected (sellingGraphRep r) := by
  revert r
  decide +kernel

/-! ### Lattice consequences -/

section Lattice

variable {L : Submodule ℤ (EuclideanSpace ℝ (Fin 3))}

/-- Permuting the vectors of a superbase gives a superbase of the same lattice. -/
theorem IsSuperbase.comp_perm {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v)
    (σ : Equiv.Perm (Fin 4)) : IsSuperbase L (v ∘ σ) := by
  refine ⟨?_, ?_⟩
  · rw [← hv.1]
    exact Equiv.sum_comp σ v
  · rw [EquivLike.range_comp, hv.2]

/-- Relabelling a family of vectors relabels its Selling graph. -/
theorem sellingGraph_comp (v : Fin 4 → EuclideanSpace ℝ (Fin 3)) (σ : Fin 4 → Fin 4)
    (hσ : Function.Injective σ) : sellingGraph (v ∘ σ) = relabelGraph (sellingGraph v) σ := by
  funext k
  have hne : σ (sbFst k) ≠ σ (sbSnd k) := fun h => sbFst_ne_sbSnd k (hσ h)
  simp only [sellingGraph, relabelGraph, Function.comp]
  rcases sbPairIdx_spec _ _ hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2]
  · simp only [h1, h2, real_inner_comm (v (σ (sbFst k))) (v (σ (sbSnd k)))]

/-- **Connectivity of the Selling graph.** For any superbase of a full-rank lattice in `ℝ³`, every
split of the four indices into two nonempty parts has a pair across it with nonzero inner
product. -/
theorem IsSuperbase.sellingGraph_connected
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) : GraphConnected (sellingGraph v) := by
  intro S ⟨i0, hi0⟩ ⟨k, hk⟩
  by_contra hNo
  push Not at hNo
  have hCut : ∀ i j, S i ≠ S j → ⟪v i, v j⟫ = 0 := by
    intro i j hij
    have hne : i ≠ j := fun h => hij (h ▸ rfl)
    by_contra h0
    rcases sbPairIdx_spec i j hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hEdge : sellingGraph v (sbPairIdx i j) = true := by
        simp [sellingGraph, h1, h2, h0]
      have := hNo _ hEdge
      rw [h1, h2] at this
      exact hij this
    · have hEdge : sellingGraph v (sbPairIdx i j) = true := by
        simp [sellingGraph, h1, h2, real_inner_comm, h0]
      have := hNo _ hEdge
      rw [h1, h2] at this
      exact hij this.symm
  set c : Fin 4 → ℝ := fun i => if S i = true then 1 else 0 with hc
  have hTerm : ∀ i j, c i * c j * ⟪v i, v j⟫ = c i * ⟪v i, v j⟫ := by
    intro i j
    by_cases hi : S i = true
    · by_cases hj : S j = true
      · simp [hc, hi, hj]
      · have hij : S i ≠ S j := by rw [hi]; simpa using hj
        simp [hc, hi, hj, hCut i j hij]
    · simp [hc, hi]
  have hRow : ∀ i, ∑ j, ⟪v i, v j⟫ = 0 := by
    intro i
    rw [← inner_sum, hv.1, inner_zero_right]
  have hw : ∑ i, c i • v i = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).1
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    have : ∀ i, ∑ j, c i * (c j * ⟪v i, v j⟫) = 0 := by
      intro i
      calc ∑ j, c i * (c j * ⟪v i, v j⟫) = ∑ j, c i * ⟪v i, v j⟫ :=
            Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, hTerm]
        _ = c i * ∑ j, ⟪v i, v j⟫ := by rw [Finset.mul_sum]
        _ = 0 := by rw [hRow, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← this i]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hck : c k = 0 := by simp [hc, hk]
  rw [Fin.sum_univ_succAbove _ k, hck, zero_smul, zero_add] at hw
  have hLI := hv.linearIndependent_succAbove b k
  have hZero := Fintype.linearIndependent_iff.1 hLI (fun m => c (k.succAbove m)) hw
  have hik : i0 ≠ k := by
    intro h
    rw [h, hk] at hi0
    exact Bool.false_ne_true hi0
  obtain ⟨m, hm⟩ := Fin.exists_succAbove_eq hik
  have := hZero m
  simp only [hm, hc, hi0, ite_true] at this
  exact one_ne_zero this

/-- **Six Selling graphs.** Every obtuse superbase of a lattice in `ℝ³` can be relabelled, by a
permutation of its four vectors, into an obtuse superbase of the same lattice whose Selling graph
is one of the six representatives `sellingGraphRep r`. -/
theorem obtuse_superbase_selling_graph_cases
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (hObt : IsObtuseSuperbase v) :
    ∃ σ : Equiv.Perm (Fin 4), ∃ r : Fin 6,
      IsSuperbase (span ℤ (Set.range b)) (v ∘ σ) ∧ IsObtuseSuperbase (v ∘ σ) ∧
        sellingGraph (v ∘ σ) = sellingGraphRep r := by
  obtain ⟨σ, r, hr⟩ := graphConnected_relabel_cases _ (hv.sellingGraph_connected b)
  refine ⟨σ, r, hv.comp_perm σ, ?_, ?_⟩
  · intro p q hpq
    exact hObt _ _ fun h => hpq (σ.injective h)
  · rw [← hr]
    exact sellingGraph_comp v σ σ.injective

/-- Every lattice in `ℝ³` has an obtuse superbase whose Selling graph is one of the six
representatives. -/
theorem exists_obtuse_superbase_selling_graph
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) :
    ∃ w : Fin 4 → EuclideanSpace ℝ (Fin 3), ∃ r : Fin 6,
      IsSuperbase (span ℤ (Set.range b)) w ∧ IsObtuseSuperbase w ∧
        sellingGraph w = sellingGraphRep r := by
  obtain ⟨v, hv, hObt⟩ := exists_obtuse_superbase b
  obtain ⟨σ, r, h1, h2, h3⟩ := obtuse_superbase_selling_graph_cases b hv hObt
  exact ⟨v ∘ σ, r, h1, h2, h3⟩

private theorem inner_zero_of_sellingGraph {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} {k : Fin 6}
    (hk : sellingGraph v k = false) : ⟪v (sbFst k), v (sbSnd k)⟫ = 0 := by
  simpa [sellingGraph] using hk

private theorem span_three_eq {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : IsSuperbase L v) :
    span ℤ (Set.range ![v 0, v 1, v 2]) = L := by
  rw [← hv.span_succAbove 3]
  congr 2
  funext m
  fin_cases m <;> rfl

/-- **Path and star patterns give an orthogonal basis.** If the Selling graph of a superbase is the
path (`r = 4`) or the star (`r = 5`) representative, the lattice has a `ℤ`-basis of three pairwise
orthogonal vectors. -/
theorem selling_three_zero_orthogonal_basis {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) {r : Fin 6} (hr : r = 4 ∨ r = 5)
    (hG : sellingGraph v = sellingGraphRep r) :
    ∃ e : Fin 3 → EuclideanSpace ℝ (Fin 3),
      span ℤ (Set.range e) = L ∧ ∀ i j, i ≠ j → ⟪e i, e j⟫ = 0 := by
  have hZ : ∀ k, sellingGraphRep r k = false → ⟪v (sbFst k), v (sbSnd k)⟫ = 0 := by
    intro k hk
    exact inner_zero_of_sellingGraph (by rw [hG]; exact hk)
  have h01 : ⟪v 0, v 1⟫ = 0 := hZ 0 (by rcases hr with rfl | rfl <;> rfl)
  have h02 : ⟪v 0, v 2⟫ = 0 := hZ 1 (by rcases hr with rfl | rfl <;> rfl)
  rcases hr with rfl | rfl
  · -- path `0-3-2-1`: zeros `01`, `02`, `13`; basis `v₀, v₀ + v₃, v₁`.
    have h13 : ⟪v 1, v 3⟫ = 0 := hZ 4 rfl
    have hRow : ⟪v 0, v 0⟫ + ⟪v 0, v 1⟫ + ⟪v 0, v 2⟫ + ⟪v 0, v 3⟫ = 0 := by
      have h := congrArg (fun x => ⟪v 0, x⟫) hv.1
      simpa [Fin.sum_univ_four, inner_add_right, add_assoc] using h
    refine ⟨![v 0, v 0 + v 3, v 1], ?_, ?_⟩
    · rw [← hv.span_succAbove 2]
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨m, rfl⟩
        have hMem : ∀ n : Fin 3, v ((2 : Fin 4).succAbove n) ∈
            span ℤ (Set.range fun n : Fin 3 => v ((2 : Fin 4).succAbove n)) :=
          fun n => subset_span ⟨n, rfl⟩
        fin_cases m
        · exact hMem 0
        · exact add_mem (hMem 0) (hMem 2)
        · exact hMem 1
      · rw [span_le]
        rintro _ ⟨m, rfl⟩
        have hMem : ∀ n : Fin 3,
            ![v 0, v 0 + v 3, v 1] n ∈ span ℤ (Set.range ![v 0, v 0 + v 3, v 1]) :=
          fun n => subset_span ⟨n, rfl⟩
        fin_cases m
        · exact hMem 0
        · exact hMem 2
        · show v 3 ∈ _
          have h := sub_mem (hMem 1) (hMem 0)
          simpa using h
    · intro i j hij
      have c01 := real_inner_comm (v 0) (v 1)
      have c03 := real_inner_comm (v 0) (v 3)
      have c13 := real_inner_comm (v 1) (v 3)
      fin_cases i <;> fin_cases j <;> simp_all [inner_add_left, inner_add_right]
  · -- star centred at `3`: zeros `01`, `02`, `12`; basis `v₀, v₁, v₂`.
    have h12 : ⟪v 1, v 2⟫ = 0 := hZ 3 rfl
    refine ⟨![v 0, v 1, v 2], span_three_eq hv, ?_⟩
    intro i j hij
    have c01 := real_inner_comm (v 0) (v 1)
    have c02 := real_inner_comm (v 0) (v 2)
    have c12 := real_inner_comm (v 1) (v 2)
    fin_cases i <;> fin_cases j <;> simp_all

/-- **Triangle with a pendant edge gives an orthogonal split.** If the Selling graph is the
representative `r = 3` (zeros `01`, `02`), then `v₀, v₁, v₂` is a `ℤ`-basis of the lattice with
`v₀` orthogonal to `v₁` and `v₂`. -/
theorem selling_pendant_orthogonal_split {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase L v) (hG : sellingGraph v = sellingGraphRep 3) :
    span ℤ (Set.range ![v 0, v 1, v 2]) = L ∧ ⟪v 0, v 1⟫ = 0 ∧ ⟪v 0, v 2⟫ = 0 := by
  refine ⟨span_three_eq hv, ?_, ?_⟩
  · exact inner_zero_of_sellingGraph (k := 0) (by rw [hG]; rfl)
  · exact inner_zero_of_sellingGraph (k := 1) (by rw [hG]; rfl)

end Lattice

theorem selling_inner_self_eq_neg_sum_erase {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hSum : ∑ i, v i = 0) (i : Fin 4) :
    ⟪v i, v i⟫ = -∑ j ∈ Finset.univ.erase i, ⟪v i, v j⟫ := by
  have hRow : ∑ j, ⟪v i, v j⟫ = 0 := by rw [← inner_sum, hSum, inner_zero_right]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hRow
  linarith

/-- **Symmetries of the Selling parameters are lattice symmetries.** If a permutation `σ` of a
superbase of `L` preserves every Selling parameter, `⟪v (σ i), v (σ j)⟫ = ⟪vᵢ, vⱼ⟫` for `i ≠ j`,
then there is a linear isometry `f` of `ℝ³` with `f vᵢ = v (σ i)` that maps `L` onto `L`. -/
theorem sellingSymmetry_linearIsometry
    (b : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : IsSuperbase (span ℤ (Set.range b)) v) (σ : Equiv.Perm (Fin 4))
    (hInv : ∀ i j, i ≠ j → ⟪v (σ i), v (σ j)⟫ = ⟪v i, v j⟫) :
    ∃ f : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ i, f (v i) = v (σ i)) ∧
        (∀ x ∈ span ℤ (Set.range b), f x ∈ span ℤ (Set.range b)) ∧
        (∀ y ∈ span ℤ (Set.range b), ∃ x ∈ span ℤ (Set.range b), f x = y) := by
  set L := span ℤ (Set.range b) with hL
  have hvσ : IsSuperbase L (v ∘ σ) := hv.comp_perm σ
  -- the full Gram matrix is preserved
  have hGram : ∀ i j, ⟪v (σ i), v (σ j)⟫ = ⟪v i, v j⟫ := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have h1 := selling_inner_self_eq_neg_sum_erase hvσ.1 i
      have h2 := selling_inner_self_eq_neg_sum_erase hv.1 i
      simp only [Function.comp] at h1
      rw [h1, h2]
      congr 1
      exact Finset.sum_congr rfl fun j hj => hInv i j (Finset.ne_of_mem_erase hj).symm
    · exact hInv i j hij
  -- the basis `v₁, v₂, v₃`
  have hLI := hv.linearIndependent_succAbove b 0
  let c : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    basisOfLinearIndependentOfCardEqFinrank hLI (by simp)
  have hc : ∀ m, c m = v ((0 : Fin 4).succAbove m) := fun m => by
    show (basisOfLinearIndependentOfCardEqFinrank hLI _) m = _
    rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  let g : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    c.constr ℝ fun m => v (σ ((0 : Fin 4).succAbove m))
  have hgc : ∀ m, g (c m) = v (σ ((0 : Fin 4).succAbove m)) := fun m =>
    c.constr_basis ℝ _ m
  have hgv : ∀ i, g (v i) = v (σ i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have hv0 : v 0 = -∑ m : Fin 3, v ((0 : Fin 4).succAbove m) := by
        have h := hv.1
        rw [Fin.sum_univ_succAbove _ 0] at h
        exact eq_neg_of_add_eq_zero_left h
      have hvσ0 : v (σ 0) = -∑ m : Fin 3, v (σ ((0 : Fin 4).succAbove m)) := by
        have h := hvσ.1
        rw [Fin.sum_univ_succAbove _ 0] at h
        exact eq_neg_of_add_eq_zero_left h
      rw [hv0, hvσ0, map_neg, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun m _ => by rw [← hc, hgc]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [← hc, hgc]
  have hInner : ∀ x y, ⟪g x, g y⟫ = ⟪x, y⟫ := by
    have hB : (innerₗ (EuclideanSpace ℝ (Fin 3))).compl₁₂ g g =
        innerₗ (EuclideanSpace ℝ (Fin 3)) := by
      refine LinearMap.ext_basis c c fun i j => ?_
      simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply, hgc]
      rw [hc, hc]
      exact hGram _ _
    intro x y
    have := LinearMap.congr_fun₂ hB x y
    simp only [LinearMap.compl₁₂_apply, innerₗ_apply_apply] at this
    exact this
  let f := g.isometryOfInner hInner
  have hfv : ∀ i, f (v i) = v (σ i) := fun i => hgv i
  -- `f` permutes the generating vectors, hence maps `L` onto `L`.
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℤ] EuclideanSpace ℝ (Fin 3) :=
    f.toLinearMap.toAddMonoidHom.toIntLinearMap
  have hT : ∀ x, T x = f x := fun _ => rfl
  have hMap : Submodule.map T L = L := by
    conv_lhs => rw [← hv.2]
    rw [Submodule.map_span, ← Set.range_comp]
    have : (T ∘ v) = v ∘ σ := funext fun i => by simp [hT, hfv]
    rw [this, EquivLike.range_comp, hv.2]
  refine ⟨f, hfv, ?_, ?_⟩
  · intro x hx
    rw [← hT, ← hMap]
    exact Submodule.mem_map_of_mem hx
  · intro y hy
    rw [← hMap] at hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, (hT x).symm⟩

end Coelestis.SolidState
