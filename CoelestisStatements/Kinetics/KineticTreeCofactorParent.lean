import CoelestisStatements.Kinetics.DirectedMatrixTree
import CRNT.Equilibria.TreeConstants

/-!
# KN-14 · The linkage-class kinetic cofactor

In a finite mass-action network, the kinetic map uses column vectors and counts inflow
minus outflow. Restrict its negative transpose to the linkage class of a root, delete
the root row and column, and index the resulting square matrix by the other class vertices.
The determinant is the CRNT tree constant, with separate contributions from parallel
reaction channels.

The proof expands each row over the outgoing reactions from that vertex. The determinant
of a fixed choice of reactions is its root-reachability indicator, and the reachable
choices correspond to the rooted CRNT in-arborescences. No weak reversibility is needed.

Catalogue id: KN-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open Matrix Finset
open scoped Classical

variable {S : Type} [DecidableEq S] [Fintype S]

/-- A root's undirected linkage class, including the root itself. -/
abbrev KineticTreeClass (N : CRNT.Network S) (root : N.ComplexIdx) :=
  {c : N.ComplexIdx // N.SameLinkage root c}

/-- The distinguished member of its own linkage class. -/
def kineticTreeRoot (N : CRNT.Network S) (root : N.ComplexIdx) : KineticTreeClass N root :=
  ⟨root, CRNT.Network.Linked.refl N root.1⟩

/-- Indices of the linkage block after removing the chosen root. -/
abbrev KineticTreeNonroot (N : CRNT.Network S) (root : N.ComplexIdx) :=
  {c : KineticTreeClass N root // c ≠ kineticTreeRoot N root}

/-- Principal minor of the negative transpose of the kinetic Laplacian in the root's class. -/
noncomputable def kineticTreeMinor (N : CRNT.Network S) (κ : N.RateConstants)
    (root : N.ComplexIdx) : Matrix (KineticTreeNonroot N root) (KineticTreeNonroot N root) ℝ :=
  fun i j => -N.kineticMap κ (Pi.single i.1.1 1) j.1.1

/-- The principal linkage-class kinetic cofactor equals the rooted reaction-tree constant. -/
theorem kinetic_tree_cofactor (N : CRNT.Network S) (κ : N.RateConstants)
    (root : N.ComplexIdx) : (kineticTreeMinor N κ root).det = N.treeConstant κ root := by
  sorry

end Coelestis.Kinetics
