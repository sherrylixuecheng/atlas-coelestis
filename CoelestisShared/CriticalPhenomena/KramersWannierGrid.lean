import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.MeanInequalities

/-!
# CP-04 · Square-grid Ising model

Shared finite multigraph and square-grid definitions for the zero-field partition
function, even subgraphs, dual faces and the free-boundary thermodynamic limit.
-/

set_option autoImplicit false
open Finset Filter Topology
namespace Coelestis.CriticalPhenomena

/-- The Ising spin `(−1)^x ∈ {1, −1}` of a `ZMod 2` variable. -/
def kwSpin (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

variable {V E F : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype F] [DecidableEq F]

/-- Degree of `v` in the edge set `A`; each edge `e` joins `src e` and `tgt e`. -/
def edgeDegree (src tgt : E → V) (A : Finset E) (v : V) : ℕ :=
  (A.filter fun e => src e = v).card + (A.filter fun e => tgt e = v).card

/-- An even edge set (even subgraph): every vertex has even degree. -/
def IsEvenEdgeSet (src tgt : E → V) (A : Finset E) : Prop :=
  ∀ v, Even (edgeDegree src tgt A v)

/-- Evenness of an edge set is decidable. -/
instance decidablePredIsEvenEdgeSet (src tgt : E → V) :
    DecidablePred (IsEvenEdgeSet src tgt) := fun A => by
  unfold IsEvenEdgeSet; infer_instance

/-- The even subgraphs of the multigraph `(V, E, src, tgt)`. -/
def evenEdgeSets (src tgt : E → V) : Finset (Finset E) :=
  (univ : Finset E).powerset.filter (IsEvenEdgeSet src tgt)

/-- Zero-field Ising partition function `Σ_σ exp(K Σ_e σ_{src e} σ_{tgt e})`. -/
noncomputable def multigraphIsingPartition (src tgt : E → V) (K : ℝ) : ℝ :=
  ∑ σ : V → ZMod 2, Real.exp (K * ∑ e, kwSpin (σ (src e)) * kwSpin (σ (tgt e)))

/-- Edges whose two ends carry different spins. -/
def disagreeEdges (src tgt : E → V) (σ : V → ZMod 2) : Finset E :=
  univ.filter fun e => σ (src e) ≠ σ (tgt e)

section Grid

variable (m n : ℕ)

/-- Vertices `(i, j)`, `0 ≤ i ≤ m`, `0 ≤ j ≤ n`, of the square grid. -/
abbrev SqGridVertex := Fin (m + 1) × Fin (n + 1)
/-- Horizontal edges `(i, j)–(i+1, j)` (left summand) and vertical edges `(i, j)–(i, j+1)`. -/
abbrev SqGridEdge := (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n)
/-- Faces of the grid: unit squares `some (i, j)` with lower-left corner `(i, j)`, and the
outer face `none`. -/
abbrev SqGridFace := Option (Fin m × Fin n)

/-- Left or lower endpoint of a grid edge. -/
def sqGridSrc : SqGridEdge m n → SqGridVertex m n
  | .inl p => (p.1.castSucc, p.2)
  | .inr p => (p.1, p.2.castSucc)

/-- Right or upper endpoint of a grid edge. -/
def sqGridTgt : SqGridEdge m n → SqGridVertex m n
  | .inl p => (p.1.succ, p.2)
  | .inr p => (p.1, p.2.succ)

/-- The face whose upper-right corner is the vertex `(x, y)`; `none` is the outer face. -/
def sqFaceAt : ℕ → ℕ → SqGridFace m n
  | x + 1, y + 1 => if h : x < m ∧ y < n then some (⟨x, h.1⟩, ⟨y, h.2⟩) else none
  | _, _ => none

/-- Face below a horizontal edge, or to the left of a vertical edge. -/
def sqGridFaceA : SqGridEdge m n → SqGridFace m n
  | .inl p => sqFaceAt m n ((p.1 : ℕ) + 1) p.2
  | .inr p => sqFaceAt m n p.1 ((p.2 : ℕ) + 1)

/-- Face above a horizontal edge, or to the right of a vertical edge. -/
def sqGridFaceB : SqGridEdge m n → SqGridFace m n
  | .inl p => sqFaceAt m n ((p.1 : ℕ) + 1) ((p.2 : ℕ) + 1)
  | .inr p => sqFaceAt m n ((p.1 : ℕ) + 1) ((p.2 : ℕ) + 1)

end Grid

noncomputable def sqGridFreeEnergy (K : ℝ) : ℝ :=
  limUnder atTop (fun N : ℕ =>
    Real.log (multigraphIsingPartition (sqGridSrc N N) (sqGridTgt N N) K) / ((N : ℝ) + 1) ^ 2)

end Coelestis.CriticalPhenomena
