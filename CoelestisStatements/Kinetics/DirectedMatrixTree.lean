import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# KN-14 (extension draft) · Directed matrix-tree theorem as a determinant

**Theory and setting.** A finite set `V` of non-root vertices together with one root, modelled by
`Option V` with `none` the root. `k i t` is the weight (rate constant) of the edge `i → t`, over any
commutative ring. The reduced Laplacian has diagonal entries `Σ_t k i t` and off-diagonal entries
`−k i j`; the row and column of the root are deleted. Self-loop weights cancel.

**Result.** The determinant of the reduced Laplacian is the sum, over all choices `f` of one
outgoing edge per non-root vertex whose iteration carries every vertex to the root, of the
products `∏ i, k i (f i)`. These choices are exactly the spanning trees oriented toward the root.

**Proof sketch.** Each row is a combination `Σ_t k i t • (e_i − e_t)`, with `e_root = 0`. By
multilinearity the determinant is a sum over all `f` of `∏ k i (f i)` times the determinant of
`1 − P_f`. If `f` carries everything to the root, order the vertices by the number of steps:
`1 − P_f` is block triangular with identity diagonal blocks, so its determinant is `1`.
Otherwise the indicator of the vertices that never reach the root is a nonzero kernel vector,
so the determinant is `0`.

**Not covered.** The identification with the vendored `CRNT.Network` tree constants, which are
indexed by spanning trees of linkage classes.

Catalogue id: KN-14. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Kinetics

open Matrix Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One step of an edge choice, with the root absorbing. -/
def rootedStep {V : Type*} (f : V → Option V) (o : Option V) : Option V := o.bind f

/-- Every vertex is carried to the root after finitely many steps. -/
def ReachesRoot {V : Type*} (f : V → Option V) : Prop :=
  ∀ i, ∃ m : ℕ, (rootedStep f)^[m] (some i) = none

/-- Laplacian with the root row and column deleted. -/
def reducedLaplacian {R : Type*} [CommRing R] (k : V → Option V → R) : Matrix V V R :=
  fun i j => (if i = j then ∑ t, k i t else 0) - k i (some j)

open scoped Classical in
/-- **Directed matrix-tree theorem.** The reduced Laplacian determinant is the sum over edge
choices that carry every vertex to the root of the products of the chosen weights. -/
theorem directed_matrix_tree {R : Type*} [CommRing R] (k : V → Option V → R) :
    (reducedLaplacian k).det =
      ∑ f : V → Option V, if ReachesRoot f then ∏ i, k i (f i) else 0 := by
  sorry

end Coelestis.Kinetics
