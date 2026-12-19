import LandauDamping.Limit.Profile.Unreg

/-!
# P15a Layer H-D, first seam — what the *difference* of two velocity-moment families inherits

`thm:P15a-uniqueness` runs its Grönwall on `h(t) = f(t) − g(t)`, and every field estimate the
argument uses is stated about a family carrying the standing regularity data: the velocity-moment
naming equation `IsVelocityMomentFamily`, the fibre bundle `S3RegX`, fibrewise `L²`-integrability of
the weighted moments, and finiteness of the weighted coefficient square. **None of that is
automatic for a difference** — `iteratedCoordDerivX` is total, so its additivity is itself
conditional on smoothness — so this module derives each of the four from the two solutions'
own data.

## Why the moment class costs nothing here (blueprint finding N1)

`IsVelocityMomentFamily` is the equation `∂_η^α a_0 = i^{|α|}a_α`, which is **linear in the
family**. So `isVelocityMomentFamily_sub` carries **no** differentiation-under-the-lattice-sum
license: `MATH-P10-shear-momentderiv`'s `hcomm` does not reach Layer H, and this is the only
moment-class fact the uniqueness theorem needs. That is what makes `thm:P15a-uniqueness`
unconditional in the equation rather than conditional on `hcomm`.

## The one hypothesis every item here carries, and why it is not a weakening

`CoordSobolev.iteratedCoordDerivX` is total (`fderiv`'s junk value `0` off the differentiable set),
so `∂^α(f − g) = ∂^α f − ∂^α g` is **false** without smoothness of both summands — the same
disclosure `Limit/Profile/Defs.lean`'s `iteratedCoordDerivX_add_fun` already carries, and the
hypothesis `S3RegX`'s own first component supplies.

## Interval and regime

No time, no field, no potential: every `d`, every pair of coefficient families. Nothing here is an
inequality except the domination inside `integrable_weight_norm_sq_sub`.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `thm:P15a-uniqueness`, whose difference `h = f − g` is
the object all of this is about (`_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D,
item 40 and the closure facts its consumers need). Register entries
`MATH-P10-shear-momentderiv` (checked and **not** needed here) and `MATH-P15a-moment-leibniz`
(likewise).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## `∂_x^α` is subtractive on smooth functions -/

/-- **`∂_x^α` is subtractive**, on the same smoothness hypotheses `iteratedCoordDerivX_add_fun`
carries: `iteratedCoordDerivX` is total, so the identity is false for general summands.

Route: the landed `iteratedCoordDerivX_add_fun` at `g := (-1)·g` together with
`iteratedCoordDerivX_complex_const_mul` at `c = -1`.

Faithfulness: exact (helper; no source label). -/
theorem iteratedCoordDerivX_sub_fun (α : Fin d → ℕ) {f g : X d → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    CoordSobolev.iteratedCoordDerivX α (fun x => f x - g x)
      = fun x => CoordSobolev.iteratedCoordDerivX α f x
          - CoordSobolev.iteratedCoordDerivX α g x := by
  have hneg : ContDiff ℝ ∞ (fun x : X d => (-1 : ℂ) * g x) :=
    (contDiff_const (c := (-1 : ℂ))).mul hg
  have hfun : (fun x : X d => f x - g x) = fun x : X d => f x + (-1 : ℂ) * g x := by
    funext x; ring
  rw [hfun, iteratedCoordDerivX_add_fun (F := ℂ) α hf hneg,
    iteratedCoordDerivX_complex_const_mul α (-1 : ℂ) hg]
  funext x
  ring

/-! ## The fibre bundle `S3RegX` is closed under subtraction -/

/-- **`S3RegX` is closed under subtraction.** Each of its three components is: `ContDiff` by
`ContDiff.sub`, and the `Integrable`/`MemLp` clauses after `iteratedCoordDerivX_sub_fun` has split
the derivative family.

Faithfulness: exact (helper; no source label). -/
theorem iteratedCoordDerivX_sub_fun_of_le (α : Fin d → ℕ) {N : ℕ} {f g : X d → ℂ}
    (hf : ContDiff ℝ (N : WithTop ℕ∞) f) (hg : ContDiff ℝ (N : WithTop ℕ∞) g)
    (hN : (∑ i, α i) ≤ N) :
    CoordSobolev.iteratedCoordDerivX α (fun x => f x - g x)
      = fun x => CoordSobolev.iteratedCoordDerivX α f x
          - CoordSobolev.iteratedCoordDerivX α g x := by
  have hneg : ContDiff ℝ (N : WithTop ℕ∞) (fun x : X d => (-1 : ℂ) * g x) :=
    (contDiff_const (c := (-1 : ℂ))).mul hg
  have hfun : (fun x : X d => f x - g x) = fun x : X d => f x + (-1 : ℂ) * g x := by
    funext x; ring
  rw [hfun, iteratedCoordDerivX_add_fun_of_le (F := ℂ) α hf hneg hN,
    iteratedCoordDerivX_complex_const_mul_of_le α (-1 : ℂ) hg hN]
  funext x
  ring

theorem S3RegX_sub (q : ℕ) {f g : X d → ℂ} (hf : S3RegX q f) (hg : S3RegX q g) :
    S3RegX q (fun x => f x - g x) := by
  obtain ⟨hfC, hfI, hfL⟩ := hf
  obtain ⟨hgC, hgI, hgL⟩ := hg
  refine ⟨hfC.sub hgC, ?_, ?_⟩
  · intro β hβ
    rw [iteratedCoordDerivX_sub_fun_of_le β hfC hgC (by omega)]
    exact (hfI β hβ).sub (hgI β hβ)
  · intro β hβ
    rw [iteratedCoordDerivX_sub_fun_of_le β hfC hgC (by omega)]
    exact (hfL β hβ).sub (hgL β hβ)

/-! ## Item 40 — the moment class is closed under subtraction -/

/-- **Item 40 — `IsVelocityMomentFamily` is closed under subtraction.**

`IsVelocityMomentFamily a` is the naming equation `∂_η^α â_0 = i^{|α|}â_α`, which is **linear in
the family**, so the difference of two velocity-moment families names the velocity moments of the
difference.

⚠ **Finding N1, and it is what buys the unconditional uniqueness theorem.** This is the *only*
moment-class fact Layer H needs, and it carries **no** term-by-term differentiation license: the
`hcomm` hypothesis of `isVelocityMomentFamily_shearDot` / `isVelocityMomentFamily_unregQuad`
(register entry `MATH-P10-shear-momentderiv`) does not appear, because nothing downstream asks a
shear product to *be* a velocity-moment family — the estimates are `α`-wise `Finset` sums over
arbitrary indexed families.

The two `ContDiff` hypotheses are the ones `iteratedCoordDerivX_add_fun` already requires and are
exactly `S3RegX`'s first component; they are not a weakening (`iteratedCoordDerivX` is total).

Faithfulness: exact (helper; no source label). -/
theorem isVelocityMomentFamily_sub {a b : (Fin d → ℕ) → MixedCoeffField d d}
    (ha : IsVelocityMomentFamily a) (hb : IsVelocityMomentFamily b)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    (hbreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b 0 m (xToEuclidean ζ))) :
    IsVelocityMomentFamily (a - b) := by
  intro α k
  have hsub : (fun ζ : X d => (a - b) 0 k (xToEuclidean ζ))
      = fun ζ : X d => a 0 k (xToEuclidean ζ) - b 0 k (xToEuclidean ζ) := rfl
  rw [hsub, iteratedCoordDerivX_sub_fun α (hareg k) (hbreg k), ha α k, hb α k]
  funext ζ
  change Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ)
      - Complex.I ^ (∑ i, α i) * b α k (xToEuclidean ζ)
    = Complex.I ^ (∑ i, α i) * (a α k (xToEuclidean ζ) - b α k (xToEuclidean ζ))
  ring

/-- The truncated velocity-moment naming predicate is preserved by subtraction. -/
theorem isVelocityMomentFamilyOn_sub (S : Finset (Fin d → ℕ))
    {a b : (Fin d → ℕ) → MixedCoeffField d d}
    (ha : IsVelocityMomentFamilyOn S a) (hb : IsVelocityMomentFamilyOn S b)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    (hbreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b 0 m (xToEuclidean ζ))) :
    IsVelocityMomentFamilyOn S (a - b) := by
  intro α hα k
  have hsub : (fun ζ : X d => (a - b) 0 k (xToEuclidean ζ)) =
      fun ζ : X d => a 0 k (xToEuclidean ζ) - b 0 k (xToEuclidean ζ) := rfl
  rw [hsub, iteratedCoordDerivX_sub_fun α (hareg k) (hbreg k),
    ha α hα k, hb α hα k]
  funext ζ
  change Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ)
      - Complex.I ^ (∑ i, α i) * b α k (xToEuclidean ζ)
    = Complex.I ^ (∑ i, α i) * (a α k (xToEuclidean ζ) - b α k (xToEuclidean ζ))
  ring

/-- **The truncated naming predicate is preserved by subtraction, at a finite regularity budget.**

The finite-order twin of `isVelocityMomentFamilyOn_sub`: `C^N` of both zeroth fibres suffices to
split `∂^α` for every retained `α`, because the retained range has total degree at most `Q ≤ N`.

This is the form the `ε`-limit class needs. `UnregClass.hareg` asks for `C^{⌊m⌋+2}`, not `C^∞`,
since 2026-09-06 (`MATH-R9-limit-class-membership` item (b1)), and no `C^∞` witness exists at the
limit at any budget: the limiting fibre's `η`-derivatives *are* the limiting moments, and the
retained moment range is finite by design.

Faithfulness: exact (helper; no source label). -/
theorem isVelocityMomentFamilyOn_sub_of_le {Q N : ℕ}
    {a b : (Fin d → ℕ) → MixedCoeffField d d}
    (ha : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hb : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) b)
    (hareg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    (hbreg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => b 0 m (xToEuclidean ζ)))
    (hQN : Q ≤ N) :
    IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) (a - b) := by
  intro α hα k
  have hdeg : (∑ i, α i) ≤ Q := by rwa [mem_multiIndexLeDeg] at hα
  have hsub : (fun ζ : X d => (a - b) 0 k (xToEuclidean ζ)) =
      fun ζ : X d => a 0 k (xToEuclidean ζ) - b 0 k (xToEuclidean ζ) := rfl
  rw [hsub, iteratedCoordDerivX_sub_fun_of_le α (hareg k) (hbreg k) (by omega),
    ha α hα k, hb α hα k]
  funext ζ
  change Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ)
      - Complex.I ^ (∑ i, α i) * b α k (xToEuclidean ζ)
    = Complex.I ^ (∑ i, α i) * (a α k (xToEuclidean ζ) - b α k (xToEuclidean ζ))
  ring

/-! ## Finiteness and integrability of the difference -/

/-- **The weighted coefficient square of a difference is finite when both are.** `4` is the crude
constant of `weightedCoeffSq_add_le`, which is all a finiteness statement needs (the sharp triangle
inequality is `sobolevNormQ_sub_le`).

Faithfulness: exact (helper; no source label). -/
theorem weightedCoeffSq_sub_ne_top {W : MixedWeight d d}
    (hW : ∀ k : LatticeVec d, Measurable (W k)) {a b : MixedCoeffField d d}
    (hma : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hmb : AEStronglyMeasurable (mixedCoeffUncurry b) (coeffMeasure d d))
    (hfa : weightedCoeffSq W (mixedCoeffUncurry a) ≠ ⊤)
    (hfb : weightedCoeffSq W (mixedCoeffUncurry b) ≠ ⊤) :
    weightedCoeffSq W (mixedCoeffUncurry (a - b)) ≠ ⊤ := by
  have hun : mixedCoeffUncurry (a - b)
      = mixedCoeffUncurry a + (-(mixedCoeffUncurry b)) := by
    funext p
    change a p.1 p.2 - b p.1 p.2 = a p.1 p.2 + -(b p.1 p.2)
    ring
  rw [hun]
  refine ne_top_of_le_ne_top ?_ (weightedCoeffSq_add_le hW hma hmb.neg)
  rw [weightedCoeffSq_neg]
  exact ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hfa, hfb⟩)

/-- **The fibrewise weighted `L²` integrability passes to a difference**, by the crude domination
`(W‖a − b‖)² ≤ 2((W‖a‖)² + (W‖b‖)²)`. No sign hypothesis on the weight is needed: the square
`W²` is nonnegative whatever `W` is.

Faithfulness: exact (helper; no source label). -/
theorem integrable_weight_norm_sq_sub (W : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ)
    (hW : ∀ k : LatticeVec d, Measurable (W k)) (a b : MixedCoeffField d d) (k : LatticeVec d)
    (hma : AEStronglyMeasurable (a k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmb : AEStronglyMeasurable (b k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hia : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖a k ξ‖) ^ 2))
    (hib : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖b k ξ‖) ^ 2)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖(a - b) k ξ‖) ^ 2) := by
  have hmf : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖(a - b) k ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h1 : AEStronglyMeasurable
        (fun ξ : EuclideanSpace ℝ (Fin d) => W k ξ * ‖(a - b) k ξ‖)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      (hW k).aestronglyMeasurable.mul (hma.sub hmb).norm
    have h2 : (fun ξ : EuclideanSpace ℝ (Fin d) => (W k ξ * ‖(a - b) k ξ‖) ^ 2)
        = fun ξ : EuclideanSpace ℝ (Fin d) =>
            (W k ξ * ‖(a - b) k ξ‖) * (W k ξ * ‖(a - b) k ξ‖) := by
      funext ξ; ring
    rw [h2]
    exact h1.mul h1
  refine Integrable.mono' ((hia.add hib).const_mul 2) hmf ?_
  refine Filter.Eventually.of_forall fun ξ => ?_
  have htri : ‖(a - b) k ξ‖ ≤ ‖a k ξ‖ + ‖b k ξ‖ := norm_sub_le _ _
  have h0 : (0 : ℝ) ≤ ‖(a - b) k ξ‖ := norm_nonneg _
  have hnormeq : ‖(W k ξ * ‖(a - b) k ξ‖) ^ 2‖ = (W k ξ * ‖(a - b) k ξ‖) ^ 2 :=
    Real.norm_of_nonneg (sq_nonneg _)
  have hS2 : ‖(a - b) k ξ‖ ^ 2 ≤ 2 * (‖a k ξ‖ ^ 2 + ‖b k ξ‖ ^ 2) := by
    nlinarith [htri, h0, norm_nonneg (a k ξ), norm_nonneg (b k ξ),
      sq_nonneg (‖a k ξ‖ - ‖b k ξ‖)]
  rw [hnormeq]
  change (W k ξ * ‖(a - b) k ξ‖) ^ 2
      ≤ 2 * ((W k ξ * ‖a k ξ‖) ^ 2 + (W k ξ * ‖b k ξ‖) ^ 2)
  calc (W k ξ * ‖(a - b) k ξ‖) ^ 2 = W k ξ ^ 2 * ‖(a - b) k ξ‖ ^ 2 := by ring
    _ ≤ W k ξ ^ 2 * (2 * (‖a k ξ‖ ^ 2 + ‖b k ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hS2 (sq_nonneg _)
    _ = 2 * ((W k ξ * ‖a k ξ‖) ^ 2 + (W k ξ * ‖b k ξ‖) ^ 2) := by ring

end

end Limit

end LandauDamping
