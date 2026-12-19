import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Weighted.CoeffSq
import LandauDamping.Base.FieldTrace.Defs

/-!
# The mixed Plancherel adapter and the per-fibre `L²` bound -- P00A `L1`, milestone `M006`

The entry point of the `FieldTrace` estimate chain. Two things are produced:

* the packet's physical norm `‖h‖_{L²_{z,v}}` **represented on the abstract coefficient
  field**, together with the Plancherel certificate that the representation is the genuine
  cylinder `L²` norm; and
* `fiber_L2_le`, the **single fact the downstream chain consumes**: the per-fibre norm
  `‖ĥ_k‖_{L²_η}` is bounded by the total. Unconditional in the regularity of `ĥ` -- only
  `L²`-membership.

## What the base already had, and a blueprint correction

**`eq:P00A-mixed-plancherel` is base-covered, hypothesis-free, with constant `1`.**
`CylinderFourier.weightedFourierSq_one` reads `weightedFourierSq 1 f = ‖f‖ₑ²`, i.e.

    ∑ₖ ∫_η ‖(Fcyl d n f)(k,η)‖² dη  =  ‖f‖²_{L²},

which is exactly the packet's display. So Plancherel is **not** re-derived here, and neither
is the source's adapter re-ported: `parseval_mixed` below is a restatement of the base
theorem in the packet's vocabulary.

*The Stage-5 blueprint's finding (d) said "nothing in this block is base-covered". That was
checked against the five names in the **deliverable** list -- `inverseFourierSeries`,
`iteratedCoordDerivX`, `iteratedPhaseDeriv`, `mixedL2Norm`, `supSobolevNorm` -- all five of
which are genuinely absent. It did **not** check the **ingredients**, and two of those are
covered: `mixedCoeffSquare` is `weightedCoeffSq 1` across the currying seam, and
`parseval_mixed` is `weightedFourierSq_one`. This is the mirror image of the Stage-4
`etaFreqSq` error -- there a coverage claim was too strong, here it was too weak -- and the
same discipline fixes both: check the ingredients against a `def`, not the interface.*

**The dividend is real but bounded.** It removes the source's entire six-hypothesis contract
(`MixedSectionCoeff` / `MixedSectionPullback` / `MixedSectionEuclideanSchwartz` / two
`AEMeasurable` side conditions / `n ≤ d`) and the `mixed_plancherel_balanced` machinery
behind it. It does **not** shrink the rest of the block: `M007`/`M008` are still ahead.

## The Plancherel constant is `1`, and that is the faithful reading

P00A writes `‖h‖²_{L²} = c_d ∑ₖ ∫|ĥ_k|²` and its own remark says: "this packet leaves it as
a named positive constant `c_d` so that P00 does not depend on normalization arithmetic",
attributing the figure `(2π)^{d-n}` to "**the existing framework**". So `c_d` is *defined* to
be whatever the pinned framework's Plancherel constant is -- and in `AnalysisBase` it is
**`1`** (`weightedCoeffSq` carries no `(2π)^d`; the base's own docstring calls
`weightedFourierSq_one` "the regression test for the constant-free convention").

**Consequence: `mixedL2NormSq` is defined without a constant factor.** Then `mixedL2Norm` is
the genuine `L²` norm -- `mixedL2Norm (coeffFieldOf F) = ‖F‖`, proved below -- which is what
the packet means by `‖h‖_{L²_{z,v}}`, and `fiber_L2_le` loses the `c_d^{-1/2}` prefactor
because that prefactor is `1`.

**`Defs.cd` is therefore vestigial and its *value* is now known to be wrong for this
framework.** `cd d n = (2π)^{d-n}` transcribes the old repository's *balanced* normalization,
not `AnalysisBase`'s Plancherel constant. It is read by nothing but its own `cd_pos`, exactly
as the Stage-4 page predicted ("no consumer reads its value"), so nothing is broken -- but it
must not be reintroduced into a norm. Recorded as a divergence on this module's page rather
than silently carried.

## The currying seam

The base's functional takes an **uncurried** `CoeffIndex d n → ℂ`; every P00A object
(`Seps`, `Jeps`, `densityTrace`, `fieldCoeff`) is a function of the **curried**
`MixedCoeffField d n` that Stage 4 committed to. `mixedCoeffUncurry` is the one-line bridge,
applied at exactly one place -- inside `mixedCoeffSquare` -- so the seam does not propagate.
This is the third appearance of this seam (Stage 3's `weightedCoeffSq`, Stage 4's uncurried
`CoeffIndex d d → ℂ` bootstrap fields); it is a fact about the base's `D2-a` gate, not a
recurring accident.

## Why the norm is represented on the coefficient field rather than on a physical `f`

Following the source, and for its stated reason: every other P00A object is a function of the
abstract coefficient field `a`, not of a physical function. Re-expressing the chain on
`CylinderL2 d n` would be the larger change and would fight the block's design.
`parseval_mixed` is the certificate that the representation coincides with the genuine
cylinder `L²` square, and `coeffFieldOf` is the direction that produces admissible data.

## Resolution of the source's `OQ-1`

The consumer needs only `fiber_L2_le`, which is `√(fibre) ≤ √(total)` -- `ENNReal.le_tsum`
plus monotonicity of `toReal`. It carries **no** Schwartz or regularity hypothesis, only
`MixedCoeffL2 a`. Under the base's Plancherel the section/Schwartz/measurability hypotheses
that made `OQ-1` a risk have vanished from `parseval_mixed` as well, so the question is now
moot rather than resolved: there is no conditional adapter left to be conditional about.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1-207 (milestone
`M006`/`L1`) at TestProject tag `phase4-reference` (`d806e17`). `mixedCoeffSquareIntegrand`,
`mixedCoeffSquare` and `MixedCoeffL2` come from
`PDE/HarmonicAnalysis/MixedCylinderFourier.lean` lines 120-133, re-expressed on the base.
Statements follow the source except that `parseval_mixed` is **strictly weaker in
hypotheses** and `mixedL2NormSq`/`fiber_L2_le` drop the `c_d` factor, both as recorded above.
The source's local `MeasureSpace UnitAddCircle` instance override is **not** needed: it
existed to reconcile the old `mixed_plancherel_balanced`'s baked-in Haar measure, and the
base's `torusMeasure` settles that upstream.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped BigOperators ENNReal NNReal

namespace FieldTrace

variable {d n : ℕ}

/-! ## The currying bridge to the base's coefficient functional -/

/-- The uncurrying bridge from the packet's curried `MixedCoeffField d n` to the base's
`CoeffIndex d n → ℂ`. Applied at exactly one place, inside `mixedCoeffSquare`, so the seam
does not propagate through the chain. -/
def mixedCoeffUncurry (a : MixedCoeffField d n) : CoeffIndex d n → ℂ :=
  fun p => a p.1 p.2

@[simp]
theorem mixedCoeffUncurry_apply (a : MixedCoeffField d n) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) :
    mixedCoeffUncurry a (k, η) = a k η :=
  rfl

/-! ## The coefficient square, its fibres, and `L²`-membership -/

/-- The pointwise integrand `‖ĥ_k(η)‖²` of the coefficient square, in `ℝ≥0∞`.

Written with `‖·‖ₑ` rather than the source's `ENNReal.ofReal (‖·‖ ^ 2)`; the same value, and
it is the base-native spelling that makes `mixedCoeffSquare_eq_tsum_lintegral` immediate. -/
noncomputable def mixedCoeffSquareIntegrand (a : MixedCoeffField d n) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ‖a k η‖ₑ ^ 2

/-- The total coefficient square `∑ₖ ∫_η ‖ĥ_k(η)‖²`, **defined as the base's weighted
functional at weight `1`** rather than re-declared.

`ℝ≥0∞`-valued and total: every coefficient field, with no summability, measurability or
`L²` hypothesis -- inherited from `weightedCoeffSq`, which is total by design. -/
noncomputable def mixedCoeffSquare (a : MixedCoeffField d n) : ℝ≥0∞ :=
  weightedCoeffSq (1 : MixedWeight d n) (mixedCoeffUncurry a)

/-- The packet's series form of the coefficient square. This is `weightedCoeffSq_one`, the
base's "normalization anchor", read through the currying bridge. -/
theorem mixedCoeffSquare_eq_tsum_lintegral (a : MixedCoeffField d n) :
    mixedCoeffSquare a
      = ∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin n),
          mixedCoeffSquareIntegrand a k η :=
  weightedCoeffSq_one _

/-- `L²`-membership of the data `h`, expressed on the coefficient field: the total
coefficient square is finite. -/
def MixedCoeffL2 (a : MixedCoeffField d n) : Prop :=
  mixedCoeffSquare a < ⊤

/-- **`L1`, the unconditional fibre bound.** The `k`-fibre square `∫_η ‖ĥ_k(η)‖²` is bounded
by the total: a single nonnegative summand against a `tsum` in `ℝ≥0∞`.

**No measurability, Schwartz or `L²` hypothesis** -- this is `le_tsum`, and it is what
makes the downstream `fiber_L2_le` unconditional. -/
theorem mixedCoeffFiberSquare_le (a : MixedCoeffField d n) (k : LatticeVec d) :
    (∫⁻ η : EuclideanSpace ℝ (Fin n), mixedCoeffSquareIntegrand a k η)
      ≤ mixedCoeffSquare a := by
  rw [mixedCoeffSquare_eq_tsum_lintegral]
  exact le_tsum (fun j : LatticeVec d =>
    ∫⁻ η : EuclideanSpace ℝ (Fin n), mixedCoeffSquareIntegrand a j η) k

/-! ## The packet's physical norm `‖h‖_{L²_{z,v}}`

Constant-free: the framework's Plancherel constant is `1`, so `c_d` does not appear. See the
module docstring, and `mixedL2Norm_coeffFieldOf` for the theorem that certifies this really
is the physical norm. -/

/-- **`L1` / `D2`**: the packet's squared physical norm `‖h‖²_{L²_{z,v}}`, represented through
Plancherel as `∑ₖ ∫_η ‖ĥ_k(η)‖²`.

Regime: every coefficient field. **Junk-tolerant**: at `mixedCoeffSquare a = ⊤` the `toReal`
is `0`, so this is a definition and finiteness is `MixedCoeffL2`. -/
noncomputable def mixedL2NormSq (a : MixedCoeffField d n) : ℝ :=
  (mixedCoeffSquare a).toReal

theorem mixedL2NormSq_def (a : MixedCoeffField d n) :
    mixedL2NormSq a = (mixedCoeffSquare a).toReal :=
  rfl

theorem mixedL2NormSq_nonneg (a : MixedCoeffField d n) : 0 ≤ mixedL2NormSq a :=
  ENNReal.toReal_nonneg

/-- **`L1` / `D2`**: the packet's physical norm `‖h‖_{L²_{z,v}} = √(∑ₖ ∫|ĥ_k|²)`. -/
noncomputable def mixedL2Norm (a : MixedCoeffField d n) : ℝ :=
  Real.sqrt (mixedL2NormSq a)

theorem mixedL2Norm_def (a : MixedCoeffField d n) :
    mixedL2Norm a = Real.sqrt (mixedL2NormSq a) :=
  rfl

theorem mixedL2Norm_nonneg (a : MixedCoeffField d n) : 0 ≤ mixedL2Norm a :=
  Real.sqrt_nonneg _

/-! ## `parseval_mixed` -- the Plancherel certificate -/

/-- The coefficient field of a genuine cylinder `L²` element: `ĥ = Fcyl h`, curried.

This is the direction that produces admissible data for the chain, and the input to every
statement below that connects the abstract field to a physical function. -/
noncomputable def coeffFieldOf (F : CylinderL2 d n) : MixedCoeffField d n :=
  fun k η => (Fcyl d n F : CoeffIndex d n → ℂ) (k, η)

@[simp]
theorem mixedCoeffUncurry_coeffFieldOf (F : CylinderL2 d n) :
    mixedCoeffUncurry (coeffFieldOf F) = ((Fcyl d n F : CoeffL2 d n) : CoeffIndex d n → ℂ) :=
  rfl

/-- **`eq:P00A-mixed-plancherel`.** The packet's mixed Plancherel identity:

    ∑ₖ ∫_η ‖ĥ_k(η)‖² dη  =  ‖h‖²_{L²},   with Plancherel constant `1`.

**Hypothesis-free**, where the source's adapter carried six side conditions and `n ≤ d`. It
is `CylinderFourier.weightedFourierSq_one` read through the currying bridge; Plancherel is
reused, never re-derived. -/
theorem parseval_mixed (F : CylinderL2 d n) :
    mixedCoeffSquare (coeffFieldOf F) = ‖F‖ₑ ^ 2 := by
  rw [mixedCoeffSquare, mixedCoeffUncurry_coeffFieldOf, ← weightedFourierSq]
  exact weightedFourierSq_one F

/-- The coefficient field of an `L²` element is `L²`, which is what makes `fiber_L2_le`
applicable to it. Immediate from `parseval_mixed`, the `enorm` of an `Lp` element being
finite. -/
theorem mixedCoeffL2_coeffFieldOf (F : CylinderL2 d n) : MixedCoeffL2 (coeffFieldOf F) := by
  rw [MixedCoeffL2, parseval_mixed]
  finiteness

/-- **The representation is the genuine norm.** `mixedL2Norm (ĥ) = ‖h‖_{L²}` on the nose,
with no constant -- the statement that licenses reading `mixedL2Norm` as the packet's
`‖h‖_{L²_{z,v}}` throughout the chain. -/
theorem mixedL2Norm_coeffFieldOf (F : CylinderL2 d n) :
    mixedL2Norm (coeffFieldOf F) = ‖F‖ := by
  rw [mixedL2Norm, mixedL2NormSq, parseval_mixed, ← ofReal_norm_eq_enorm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ENNReal.toReal_ofReal (by positivity)]
  exact Real.sqrt_sq (norm_nonneg _)

/-! ## Representative-independence, and the difference form of the Plancherel identity

`coeffFieldOf` picks the `Lp` *representative* of `Fcyl`, and an `Lp` coercion is additive only
a.e. So `coeffFieldOf (F - G) = coeffFieldOf F - coeffFieldOf G` is **false** as an equation of
functions, and the usable form is the pair below: the functional `mixedL2Norm` sees only the
a.e.-class (`mixedL2Norm_congr_ae`), so the difference identity holds for it
(`mixedL2Norm_coeffFieldOf_sub`). That is the shape `pullbackField_lipschitz_diff` consumes,
whose right-hand side is `mixedL2Norm (a₁ - a₂)` for two *independently chosen* coefficient
fields. -/

/-- The coefficient square sees only the a.e.-class of its argument. `weightedCoeffSq_congr_ae`
read through the currying bridge. -/
theorem mixedCoeffSquare_congr_ae {a b : MixedCoeffField d n}
    (h : mixedCoeffUncurry a =ᵐ[coeffMeasure d n] mixedCoeffUncurry b) :
    mixedCoeffSquare a = mixedCoeffSquare b :=
  weightedCoeffSq_congr_ae _ h

/-- The physical norm sees only the a.e.-class of its coefficient field. -/
theorem mixedL2Norm_congr_ae {a b : MixedCoeffField d n}
    (h : mixedCoeffUncurry a =ᵐ[coeffMeasure d n] mixedCoeffUncurry b) :
    mixedL2Norm a = mixedL2Norm b := by
  rw [mixedL2Norm, mixedL2Norm, mixedL2NormSq, mixedL2NormSq, mixedCoeffSquare_congr_ae h]

/-- The pointwise difference of two coefficient fields agrees a.e. with the coefficient field of
the difference: `Fcyl` is linear and the `Lp` coercion is additive a.e. -/
theorem mixedCoeffUncurry_coeffFieldOf_sub_ae (F G : CylinderL2 d n) :
    mixedCoeffUncurry (coeffFieldOf F - coeffFieldOf G)
      =ᵐ[coeffMeasure d n] mixedCoeffUncurry (coeffFieldOf (F - G)) := by
  have hsub : (Fcyl d n (F - G) : CoeffL2 d n) = Fcyl d n F - Fcyl d n G := map_sub _ _ _
  filter_upwards [Lp.coeFn_sub (Fcyl d n F) (Fcyl d n G)] with p hp
  change ((Fcyl d n F : CoeffIndex d n → ℂ) p) - ((Fcyl d n G : CoeffIndex d n → ℂ) p)
      = (Fcyl d n (F - G) : CoeffIndex d n → ℂ) p
  rw [hsub, hp]
  rfl

/-- **The difference form of the Plancherel certificate.**
`mixedL2Norm (ĥ₁ - ĥ₂) = ‖h₁ - h₂‖_{L²}`, with no constant -- the two coefficient fields being
the *independently chosen* `Lp` representatives, which is why this needs
`mixedL2Norm_congr_ae` and is not a corollary of pointwise linearity. -/
theorem mixedL2Norm_coeffFieldOf_sub (F G : CylinderL2 d n) :
    mixedL2Norm (coeffFieldOf F - coeffFieldOf G) = ‖F - G‖ := by
  rw [mixedL2Norm_congr_ae (mixedCoeffUncurry_coeffFieldOf_sub_ae F G),
    mixedL2Norm_coeffFieldOf]

/-! ## `fiber_L2_le` -- the fact the chain consumes -/

/-- **`L1` (`fiber_L2_le`), the consumed deliverable.** For every `h ∈ L²` and every lattice
mode `k`,

    ‖ĥ_k‖_{L²_η}  ≤  ‖h‖_{L²_{z,v}}.

**No Schwartz or regularity hypothesis on `a`** -- only `L²`-membership, which is what makes
the whole `M008` chain unconditional in the data's regularity. The packet's `c_d^{-1/2}`
prefactor is absent because the framework's Plancherel constant is `1`.

Proof: `mixedCoeffFiberSquare_le` in `ℝ≥0∞`, then `ENNReal.toReal_mono` (which needs the
total finite -- this is the *only* place `MixedCoeffL2` is used), then `Real.sqrt_le_sqrt`. -/
theorem fiber_L2_le (a : MixedCoeffField d n) (ha : MixedCoeffL2 a) (k : LatticeVec d) :
    Real.sqrt ((∫⁻ η : EuclideanSpace ℝ (Fin n), mixedCoeffSquareIntegrand a k η).toReal)
      ≤ mixedL2Norm a := by
  rw [mixedL2Norm, mixedL2NormSq]
  refine Real.sqrt_le_sqrt ?_
  exact ENNReal.toReal_mono (show mixedCoeffSquare a < ⊤ from ha).ne
    (mixedCoeffFiberSquare_le a k)

end FieldTrace
