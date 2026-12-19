import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The finite-volume Peierls cut estimate (CP-33)

Each zero-field Ising bond carries the same coupling, with dimensionless coupling
`K = βJ`. The free spins are Boolean, and the exterior is fixed to plus.
A finite set of bond labels preserves multiplicity even when several exterior
endpoints are represented by the same fixed plus spin. Shifting the Hamiltonian by
a constant gives an exponent of `-2K` per disagreeing bond.

For a fixed set of free sites, consider the event that every bond crossing its
boundary has disagreeing spins. Flipping precisely those sites is an involution
and changes each cut bond to an agreeing bond. Reindexing the sum of event weights
gives the Peierls bound. The result applies to a prescribed cut in a finite box,
independently of its geometry. Contour construction, counting and the
infinite-volume magnetization conclusion are separate steps.
-/

set_option autoImplicit false

open scoped BigOperators Classical

namespace Coelestis.CriticalPhenomena

variable {V E : Type*}

/-- Read a free spin, or the fixed plus spin at the exterior endpoint `none`. -/
def peierlsSpin (σ : V → Bool) (v : Option V) : Bool :=
  v.elim true σ

/-- Membership in the region to be flipped. The exterior lies outside it. -/
noncomputable def peierlsInside (A : Finset V) (v : Option V) : Bool :=
  v.elim false (fun i => decide (i ∈ A))

/-- Bonds with exactly one endpoint in the flip region. -/
noncomputable def peierlsCut (bonds : Finset E) (left right : E → Option V)
    (A : Finset V) : Finset E :=
  bonds.filter fun e => peierlsInside A (left e) ≠ peierlsInside A (right e)

/-- The event that every bond in the cut is a disagreement. -/
def peierlsDisagrees (cut : Finset E) (left right : E → Option V) (σ : V → Bool) : Prop :=
  ∀ e ∈ cut, peierlsSpin σ (left e) ≠ peierlsSpin σ (right e)

/-- The number of disagreeing bonds, including bonds to the fixed exterior. -/
noncomputable def peierlsDisagreementCount (bonds : Finset E) (left right : E → Option V)
    (σ : V → Bool) : ℕ :=
  (bonds.filter fun e => peierlsSpin σ (left e) ≠ peierlsSpin σ (right e)).card

/-- The finite Gibbs weight after shifting all aligned bond energies to zero. -/
noncomputable def peierlsWeight (bonds : Finset E) (left right : E → Option V)
    (K : ℝ) (σ : V → Bool) : ℝ :=
  Real.exp (-2 * K * peierlsDisagreementCount bonds left right σ)

/-- The finite Gibbs probability of a prescribed disagreement cut. -/
noncomputable def peierlsCutProbability [Fintype V] (bonds : Finset E) (left right : E → Option V)
    (K : ℝ) (A : Finset V) : ℝ :=
  (∑ σ ∈ Finset.univ.filter (peierlsDisagrees (peierlsCut bonds left right A) left right),
      peierlsWeight bonds left right K σ) / (∑ σ, peierlsWeight bonds left right K σ)

/-- The probability that all bonds in a fixed cut disagree is at most `exp(-2K |cut|)`. -/
theorem peierlsCutProbability_le [Fintype V] (bonds : Finset E) (left right : E → Option V)
    (K : ℝ) (A : Finset V) :
    peierlsCutProbability bonds left right K A ≤
      Real.exp (-2 * K * (peierlsCut bonds left right A).card) := by
  sorry

end Coelestis.CriticalPhenomena
