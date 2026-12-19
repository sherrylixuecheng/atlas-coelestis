import CoelestisStatements.ChemicalGraph.Sachs
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Kekulé structure count from the adjacency determinant (CG-06) — statements

Dewar and Longuet-Higgins (1952) connected resonance theory (counting Kekulé structures) with
Hückel molecular-orbital theory (the adjacency matrix of the carbon skeleton). For an even
alternant hydrocarbon whose rings all have `4m + 2` atoms (benzenoid hydrocarbons such as
benzene, naphthalene, anthracene) the determinant of the adjacency matrix `A` — the product of the
Hückel eigenvalues `λ` (energies `α + λ β`), i.e. the constant term of the secular polynomial — is
`det A = (-1)^{n/2} K²`, where `K` is the number of Kekulé structures. In particular such a molecule
has a non-bonding level (`λ = 0`) exactly when it has no Kekulé structure.

Setting. `G` is a finite simple graph (the hydrogen-suppressed carbon skeleton; no loops, multiple
bonds, weights or heteroatom parameters) on a vertex type `V` with `n = Fintype.card V` vertices;
`A = G.adjMatrix ℤ` (over any commutative ring for CG-06.1 and CG-06.2).

Definitions.
* A *Kekulé structure* is a perfect matching of `G` (a choice of double bonds covering every
  atom exactly once): Mathlib's `G.Subgraph` with `IsPerfectMatching`. `kekuleCount G = K(G)` is the
  number of them (`Set.ncard`).
* *Alternant* is Mathlib's `G.IsBipartite` (`G.Colorable 2`: the atoms can be starred and unstarred
  so that bonds join starred to unstarred atoms).
* The *ring condition* is `∀ v (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length`: no cycle (ring) of `G`
  has a number of atoms divisible by four. For an alternant graph all cycles are even, so this says
  every ring has `4m + 2` atoms (no 4-, 8-, 12-membered … rings). It concerns every cycle of the
  graph, not only the faces of a planar drawing: in naphthalene the 10-atom perimeter is also a
  cycle (10 ≡ 2 mod 4).
* An *edge permutation* is a permutation `σ` of the atoms with `σ i` bonded to `i` for every `i`
  (the permutations with non-zero Leibniz term in `det A`; they are the full-support permutations of
  CG-05.1).

Results.
* CG-06.1 `det_adjMatrix_eq_sum_sachs`: Sachs form of the determinant,
  `det A = (-1)^n Σ_{S spanning Sachs subgraph} (-1)^{c(S)} 2^{r(S)}` (CG-05.3 at `k = n`).
* CG-06.2 `det_adjMatrix_eq_sum_sign`: `det A = Σ_σ sign σ`, the sum over edge permutations.
* CG-06.3 `card_adjPerms_eq_kekuleCount_sq`: for alternant `G` the number of edge permutations is
  `K²` (each edge permutation is an ordered pair of Kekulé structures).
* CG-06.4 `kekuleCount_eq_zero_of_odd`: an odd number of atoms admits no Kekulé structure.
* CG-06.5 `dewar_longuetHiggins` (**main theorem**): for alternant `G` with the ring condition,
  `det A = (-1)^{n/2} K²` (for odd `n` both sides are `0`).
* CG-06.6 `abs_det_adjMatrix_le_kekuleCount_sq`: for every alternant `G`, `|det A| ≤ K²` (no ring
  condition; e.g. cyclobutadiene has `K = 2` and `det A = 0`).
* CG-06.7 `det_adjMatrix_eq_zero_of_odd`: an odd alternant has `det A = 0` (a non-bonding MO).
* CG-06.8 `det_adjMatrix_modEq_kekuleCount`: for every alternant `G`, `det A ≡ K (mod 2)`; so an
  alternant with an odd number of Kekulé structures has no non-bonding level.

Hypotheses as stated in the source. The 1952 paper treats even alternant hydrocarbons; the
condition used here (bipartite, no ring of size `4m`) is the one under which the identity is
proved in the graph-theory literature, and it is strictly needed: cyclobutadiene (`C₄`) is
alternant with `K = 2` but `det A = 0 ≠ (-1)² · 4`.

Not covered: non-alternant graphs (odd rings; then `det A` is not determined by `K`); the
generalisation `det A = (-1)^{n/2} (K₊ - K₋)²` with signed (parity-class) Kekulé structures for
alternants with `4m` rings; heteroatoms or weighted bonds; Pauling bond orders; any planarity or
benzenoid-specific counting formula for `K`.

Proof sketch. Leibniz: only edge permutations contribute, each with `sign σ`. With a 2-colouring
(starred/unstarred), an edge permutation `σ` maps starred to unstarred atoms and back, so `σ`
restricted to starred atoms and `σ` restricted to unstarred atoms define two perfect matchings
`M₁, M₂`; conversely `(M₁, M₂)` determines `σ`, so there are `K²` edge permutations. Each cycle of
`σ` of length `L ≥ 3` traces a ring of `G` with `L` atoms, and a 2-cycle is a bond; under the
ring condition every cycle length is `≡ 2 (mod 4)`, so with `k` cycles, `n = Σ L ≡ 2k (mod 4)`
and `sign σ = (-1)^{n - k} = (-1)^{n/2}` for every `σ`.

Catalogue: CG-06 (Dewar, Longuet-Higgins 1952).
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open SimpleGraph Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `K(G)`: the number of Kekulé structures of `G`, i.e. of perfect matchings (Mathlib
`Subgraph.IsPerfectMatching`: every atom lies in exactly one chosen bond). -/
noncomputable def kekuleCount (G : SimpleGraph V) : ℕ :=
  {M : G.Subgraph | M.IsPerfectMatching}.ncard

/-- **CG-06.1. Sachs form of the determinant.** `det A = (-1)^n Σ (-1)^{c(S)} 2^{r(S)}`, the sum over
the spanning Sachs subgraphs `S` (all `n` atoms covered by disjoint bonds and rings), with `c(S)`
components and `r(S)` rings (CG-05.3 at `k = n`). -/
theorem det_adjMatrix_eq_sum_sachs {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix R).det = (-1) ^ Fintype.card V *
      ∑ S ∈ (sachsSubgraphs G).filter (fun S => (sachsVertices S).card = Fintype.card V),
        (-1 : R) ^ sachsComponents S * 2 ^ sachsCycles S := by
  sorry

/-- **CG-06.2. Leibniz form of the determinant.** `det A = Σ_σ sign σ`, the sum over the edge
permutations `σ` (every atom `i` is sent to an atom `σ i` bonded to it). -/
theorem det_adjMatrix_eq_sum_sign {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix R).det =
      ∑ σ ∈ univ.filter (fun σ : Perm V => ∀ i, G.Adj (σ i) i), ((Perm.sign σ : ℤ) : R) := by
  sorry

/-- **CG-06.3. Edge permutations are pairs of Kekulé structures.** For an alternant (bipartite)
graph the number of edge permutations is `K(G)²`. -/
theorem card_adjPerms_eq_kekuleCount_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) :
    (univ.filter (fun σ : Perm V => ∀ i, G.Adj (σ i) i)).card = kekuleCount G ^ 2 := by
  sorry

omit [DecidableEq V] in
/-- **CG-06.4.** A graph with an odd number of atoms has no Kekulé structure. -/
theorem kekuleCount_eq_zero_of_odd (G : SimpleGraph V) (hOdd : Odd (Fintype.card V)) :
    kekuleCount G = 0 := by
  sorry

/-- **CG-06.5. Dewar–Longuet-Higgins theorem.** For an alternant (bipartite) graph on `n` atoms in
which no ring (cycle) has a number of atoms divisible by four — so every ring has `4m + 2` atoms —
`det A = (-1)^{n/2} K(G)²`. For odd `n` both sides vanish. -/
theorem dewar_longuetHiggins (G : SimpleGraph V) [DecidableRel G.Adj] (hBip : G.IsBipartite)
    (hRing : ∀ (v : V) (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length) :
    (G.adjMatrix ℤ).det = (-1) ^ (Fintype.card V / 2) * (kekuleCount G : ℤ) ^ 2 := by
  sorry

/-- **CG-06.6.** For every alternant graph (any ring sizes), `|det A| ≤ K(G)²`. -/
theorem abs_det_adjMatrix_le_kekuleCount_sq (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) : |(G.adjMatrix ℤ).det| ≤ (kekuleCount G : ℤ) ^ 2 := by
  sorry

/-- **CG-06.7.** An alternant graph with an odd number of atoms has `det A = 0`. -/
theorem det_adjMatrix_eq_zero_of_odd (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) (hOdd : Odd (Fintype.card V)) : (G.adjMatrix ℤ).det = 0 := by
  sorry

/-- **CG-06.8.** For every alternant graph, `det A ≡ K(G) (mod 2)`. -/
theorem det_adjMatrix_modEq_kekuleCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (hBip : G.IsBipartite) : (G.adjMatrix ℤ).det ≡ (kekuleCount G : ℤ) [ZMOD 2] := by
  sorry

/-- The ring condition holds for every acyclic graph. -/
theorem ringCondition_of_isAcyclic {W : Type*} {G : SimpleGraph W} (h : G.IsAcyclic) :
    ∀ (v : W) (p : G.Walk v v), p.IsCycle → ¬ 4 ∣ p.length :=
  by
  intro v p hp
  exact absurd hp (h p)

end Coelestis.ChemicalGraph
