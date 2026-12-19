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

private noncomputable def peierlsFlip (A : Finset V) (σ : V → Bool) : V → Bool :=
  fun i => Bool.xor (peierlsInside A (some i)) (σ i)

private theorem peierlsFlip_injective (A : Finset V) :
    Function.Injective (peierlsFlip A) := by
  intro σ τ h
  funext i
  have hi := congrFun h i
  change Bool.xor (peierlsInside A (some i)) (σ i) =
    Bool.xor (peierlsInside A (some i)) (τ i) at hi
  cases peierlsInside A (some i) <;> simpa using hi

private theorem peierlsSpin_flip (A : Finset V) (σ : V → Bool) (v : Option V) :
    peierlsSpin (peierlsFlip A σ) v = Bool.xor (peierlsInside A v) (peierlsSpin σ v) := by
  cases v <;> rfl

private theorem peierlsDisagreementCount_flip (bonds : Finset E) (left right : E → Option V)
    (A : Finset V) (σ : V → Bool)
    (h : peierlsDisagrees (peierlsCut bonds left right A) left right σ) :
    peierlsDisagreementCount bonds left right σ =
      (peierlsCut bonds left right A).card +
        peierlsDisagreementCount bonds left right (peierlsFlip A σ) := by
  let changed := peierlsCut bonds left right A
  let disagree := fun τ : V → Bool => bonds.filter fun e =>
    peierlsSpin τ (left e) ≠ peierlsSpin τ (right e)
  have hDisjoint : Disjoint changed (disagree (peierlsFlip A σ)) := by
    refine Finset.disjoint_left.mpr ?_
    intro e hCut hFlipped
    have hBefore := h e hCut
    have hCross := (Finset.mem_filter.mp hCut).2
    have hAfter := (Finset.mem_filter.mp hFlipped).2
    simp only [peierlsSpin_flip] at hAfter
    generalize peierlsInside A (left e) = a at hCross hAfter
    generalize peierlsInside A (right e) = b at hCross hAfter
    generalize peierlsSpin σ (left e) = s at hBefore hAfter
    generalize peierlsSpin σ (right e) = t at hBefore hAfter
    cases a <;> cases b <;> cases s <;> cases t <;> simp_all
  have hUnion : disagree σ = changed ∪ disagree (peierlsFlip A σ) := by
    ext e
    simp only [disagree, changed, peierlsCut, Finset.mem_union, Finset.mem_filter,
      peierlsSpin_flip]
    by_cases he : e ∈ bonds
    · have hBefore (hc : peierlsInside A (left e) ≠ peierlsInside A (right e)) :=
        h e (Finset.mem_filter.mpr ⟨he, hc⟩)
      simp only [he, true_and]
      generalize peierlsInside A (left e) = a at hBefore ⊢
      generalize peierlsInside A (right e) = b at hBefore ⊢
      generalize peierlsSpin σ (left e) = s at hBefore ⊢
      generalize peierlsSpin σ (right e) = t at hBefore ⊢
      cases a <;> cases b <;> cases s <;> cases t <;> simp_all
    · simp [he]
  change (disagree σ).card = changed.card + (disagree (peierlsFlip A σ)).card
  rw [hUnion, Finset.card_union_of_disjoint hDisjoint]

/-- The probability that all bonds in a fixed cut disagree is at most `exp(-2K |cut|)`. -/
theorem peierlsCutProbability_le [Fintype V] (bonds : Finset E) (left right : E → Option V)
    (K : ℝ) (A : Finset V) :
    peierlsCutProbability bonds left right K A ≤
      Real.exp (-2 * K * (peierlsCut bonds left right A).card) := by
  let event := Finset.univ.filter (peierlsDisagrees (peierlsCut bonds left right A) left right)
  let weight := peierlsWeight bonds left right K
  let factor := Real.exp (-2 * K * (peierlsCut bonds left right A).card)
  have hPartition : 0 < ∑ σ, weight σ :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => true, Finset.mem_univ _⟩
  change (∑ σ ∈ event, weight σ) / (∑ σ, weight σ) ≤ factor
  rw [div_le_iff₀ hPartition]
  calc
    (∑ σ ∈ event, weight σ) = ∑ σ ∈ event, factor * weight (peierlsFlip A σ) := by
      apply Finset.sum_congr rfl
      intro σ hσ
      have hCut := (Finset.mem_filter.mp hσ).2
      simp only [weight, factor, peierlsWeight,
        peierlsDisagreementCount_flip bonds left right A σ hCut, Nat.cast_add, mul_add,
        Real.exp_add]
    _ = factor * ∑ τ ∈ event.image (peierlsFlip A), weight τ := by
      rw [Finset.mul_sum, Finset.sum_image]
      exact fun _ _ _ _ hEq => peierlsFlip_injective A hEq
    _ ≤ factor * ∑ τ, weight τ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro τ _ _
      exact Real.exp_nonneg _

end Coelestis.CriticalPhenomena
