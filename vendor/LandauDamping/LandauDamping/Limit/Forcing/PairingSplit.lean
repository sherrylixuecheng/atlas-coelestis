import LandauDamping.Limit.Forcing.ShearPairing

/-!
# P22 moment-cancellation Layer C, part 1 — the algebra of a `coeffPairing` slot

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §5, items C1–C2, plus the
splitting infrastructure items C5, C3 and C6 consume.)

`prop:P08-decomp` is five rewriting steps, and four of them move something across the pairing:
a `Finset` sum out of a slot (Steps 1, 3, 4), a scalar constant out of the first slot (`𝒮^{in}`'s
`(−i)^{|γ|}`), and a real multiplier from one slot to the other (Step 2, self-adjointness of
`S_ε`). This module supplies exactly those four moves, at the cheapest licence each admits.

## What each move costs

* **A real multiplier changes slots for free.** `coeffPairing_gevreyMul_realMul_symm` — the two
  integrands are *equal pointwise*, because `μ` and the Gevrey–Sobolev weight are both real, so
  there is no integrability side condition and no `MemLp`. This is the whole of `prop:P08-decomp`'s
  Step 2, whose `L²` talk in the source is only there to make its pairings *defined*, which
  `Limit.coeffPairing`'s totality already achieves.
* **A scalar constant leaves the first slot conjugated, for free.**
  `coeffPairing_gevreyMul_const_mul_left` — `integral_const_mul` and `tsum_mul_left` are both
  unconditional in Mathlib, the latter including at the junk value. ⚠ The conjugation is
  load-bearing: `conj((−i)^n) = i^n`, which fills `eq:P08-Sindef`'s own slot, at the OPPOSITE
  moment normalization: this repo's
  `Limit.sepsMomentTerm` carries `(-i)^{|γ|}` where `eq:P08-vSeps` carries `i^{|β|}`, so the
  conjugated constant produced here is `i^{|γ|}` where the display writes
  `conj(i^{|β|}) = (−i)^{|β|}` — the same term once the flip is applied on both sides, NOT the
  same complex number.
* **A `Finset` sum leaves a slot at two licences per summand**, `PairingSplit`: fibrewise
  integrability of the product, and summability of the mode series of its integrals. That is the
  irreducible price — `Limit.coeffPairing` is a `tsum` of Bochner integrals, and both layers can
  fail independently. The landed `Limit.coeffPairing_sub_right` pays a *stronger* price
  (`MemLp` on the product measure for all three fields), which `prop:P08-decomp` cannot afford
  because its summands are shears whose `L²` membership is not available.

## Slot discipline

⚠ `coeffPairing_gevreyMul_const_mul_left` and `coeffPairing_gevreyMul_realMul_symm` are kept
**separate on purpose** and must not be merged. `𝒮^{in}` carries the mismatch symbol in slot one
and `𝒮^{out}` in slot two; the two moduli agree, so a wrong slot survives every modulus-level check
and reaches `thm:P08-main` unnoticed (`Gevrey/Nonlinear/Main/Mismatch/Cores.lean`'s own docstring
records that hazard). Making the slot a *statement* is the point of having two theorems, and it is
why the sign move (`C1`, which conjugates) and the symbol move (`C2`, which does not) are
different declarations.

## Interval and regime

Every `d`, every `P`, every real `t` and order `r`, every constant, every real multiplier, every
index type. Nothing here mentions `ε`, a field, a potential or a profile.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`, `prop:P08-decomp` Step 2 and
`eq:P08-Sindef`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The two licences a slot split costs -/

/-- **The two analytic licences that let one `Limit.coeffPairing` slot be split along a sum.**

`coeffPairing a b = Σ'_k ∫ conj(a) b` is a `tsum` of Bochner integrals, so distributing a finite
sum through it needs the integral to be additive (fibrewise integrability) *and* the mode series
to be additive (summability of the integrals). Both can fail independently, and at Mathlib's junk
values a split would be *false*, not vacuous.

Named as a structure so that `prop:P08-decomp`'s licence bundle can carry one field per split
instead of two, which is `run_acceleration.md` §1.2's own prescription. -/
structure PairingSplit (x y : MixedCoeffField d d) : Prop where
  /-- Each velocity fibre of the product is integrable. -/
  hint : ∀ k : LatticeVec d,
    Integrable (fun η : EuclideanSpace ℝ (Fin d) => (starRingEnd ℂ) (x k η) * y k η)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- The mode series of the fibre integrals converges absolutely. -/
  hsum : Summable fun k : LatticeVec d =>
    ∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * y k η

/-- A finite sum of splittable slots is splittable. -/
theorem PairingSplit.finsetSum {ι : Type*} (s : Finset ι) (x : MixedCoeffField d d)
    (u : ι → MixedCoeffField d d) (h : ∀ i ∈ s, PairingSplit x (u i)) :
    PairingSplit x (fun k η => ∑ i ∈ s, u i k η) where
  hint := by
    intro k
    have hcongr : (fun η : EuclideanSpace ℝ (Fin d) =>
          (starRingEnd ℂ) (x k η) * ∑ i ∈ s, u i k η)
        = fun η : EuclideanSpace ℝ (Fin d) =>
            ∑ i ∈ s, (starRingEnd ℂ) (x k η) * u i k η := by
      funext η
      simp only [Finset.mul_sum]
    rw [hcongr]
    exact integrable_finsetSum s fun i hi => (h i hi).hint k
  hsum := by
    have hcongr : (fun k : LatticeVec d =>
          ∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * ∑ i ∈ s, u i k η)
        = fun k : LatticeVec d =>
            ∑ i ∈ s, ∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * u i k η := by
      funext k
      rw [← integral_finsetSum s fun i hi => (h i hi).hint k]
      refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
      simp only [Finset.mul_sum]
    rw [hcongr]
    exact summable_sum fun i hi => (h i hi).hsum

/-- **A vanishing second slot is splittable**, unconditionally: both integrands are `0`. The
witness `regQuadLicence_of_field_eq_zero` runs entirely on this and its twin. -/
theorem pairingSplit_of_right_eq_zero (x y : MixedCoeffField d d)
    (hy : y = fun _ _ => (0 : ℂ)) : PairingSplit x y where
  hint := by
    intro k
    simp [hy]
  hsum := by
    simp [hy]

/-- **A vanishing first slot is splittable**, unconditionally. -/
theorem pairingSplit_of_left_eq_zero (x y : MixedCoeffField d d)
    (hx : x = fun _ _ => (0 : ℂ)) : PairingSplit x y where
  hint := by
    intro k
    simp [hx]
  hsum := by
    simp [hx]

/-! ## Splitting a slot along a `Finset` sum -/

/-- **The pairing is additive in its second slot along a `Finset` sum**, at one `PairingSplit`
per summand. -/
theorem coeffPairing_finsetSum_right {ι : Type*} (s : Finset ι) (x : MixedCoeffField d d)
    (u : ι → MixedCoeffField d d) (h : ∀ i ∈ s, PairingSplit x (u i)) :
    coeffPairing x (fun k η => ∑ i ∈ s, u i k η) = ∑ i ∈ s, coeffPairing x (u i) := by
  classical
  have hpt : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * ∑ i ∈ s, u i k η)
        = ∑ i ∈ s, ∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * u i k η := by
    intro k
    rw [← integral_finsetSum s fun i hi => (h i hi).hint k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    simp only [Finset.mul_sum]
  rw [coeffPairing_apply]
  simp only [hpt]
  simp only [coeffPairing_apply]
  exact Summable.tsum_finsetSum fun i hi => (h i hi).hsum

/-- **The pairing is additive in its first slot along a `Finset` sum**, at one `PairingSplit`
per summand. Conjugation is additive, so the licences are the same two. -/
theorem coeffPairing_finsetSum_left {ι : Type*} (s : Finset ι)
    (u : ι → MixedCoeffField d d) (y : MixedCoeffField d d)
    (h : ∀ i ∈ s, PairingSplit (u i) y) :
    coeffPairing (fun k η => ∑ i ∈ s, u i k η) y = ∑ i ∈ s, coeffPairing (u i) y := by
  classical
  have hpt : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (∑ i ∈ s, u i k η) * y k η)
        = ∑ i ∈ s, ∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (u i k η) * y k η := by
    intro k
    rw [← integral_finsetSum s fun i hi => (h i hi).hint k]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    simp only [map_sum, Finset.sum_mul]
  rw [coeffPairing_apply]
  simp only [hpt]
  simp only [coeffPairing_apply]
  exact Summable.tsum_finsetSum fun i hi => (h i hi).hsum

/-- **The pairing is additive in its second slot, two terms.** The `1 + d` split of
`eq:P08-leibniz` uses this form; the `Finset` form above is what the two `S_ε` splits use. -/
theorem coeffPairing_add_right (x u v : MixedCoeffField d d)
    (hu : PairingSplit x u) (hv : PairingSplit x v) :
    coeffPairing x (fun k η => u k η + v k η) = coeffPairing x u + coeffPairing x v := by
  have hpt : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * (u k η + v k η))
        = (∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * u k η)
          + ∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (x k η) * v k η := by
    intro k
    rw [← integral_add (hu.hint k) (hv.hint k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
    ring
  rw [coeffPairing_apply]
  simp only [hpt]
  simp only [coeffPairing_apply]
  exact hu.hsum.tsum_add hv.hsum

/-! ## The weighted datum distributes over a `Finset` sum -/

/-- `gevreyMul` is multiplication by a scalar, hence linear over a `Finset` sum. Needed because
every split below is stated on the *unweighted* summands, while the pairing sees the weighted
ones. -/
theorem gevreyMul_finsetSum {ι : Type*} (P : LDParameters d) (t r : ℝ) (s : Finset ι)
    (u : ι → MixedCoeffField d d) :
    gevreyMul P t r (fun k η => ∑ i ∈ s, u i k η)
      = fun k η => ∑ i ∈ s, gevreyMul P t r (u i) k η := by
  funext k η
  simp only [gevreyMul, weightMulCoeff_apply]
  rw [Finset.mul_sum]

/-- The two-term twin of `gevreyMul_finsetSum`. -/
theorem gevreyMul_add (P : LDParameters d) (t r : ℝ) (u v : MixedCoeffField d d) :
    gevreyMul P t r (fun k η => u k η + v k η)
      = fun k η => gevreyMul P t r u k η + gevreyMul P t r v k η := by
  funext k η
  simp only [gevreyMul, weightMulCoeff_apply]
  ring

/-! ## Item C1 — a scalar leaves the first slot conjugated -/

/-- **A scalar constant factors out of the first slot, conjugated:**

    ⟪𝖶_r(c·x) , y⟫ = conj(c)·⟪𝖶_r x , y⟫ .

**No integrability licence.** Pulling a constant out of a Bochner integral (`integral_const_mul`)
is unconditional in Mathlib, and `tsum_mul_left` holds at the junk value too.

⚠ **The conjugation is the content, not bookkeeping.** `Limit.sepsMomentTerm` carries
`(−i)^{|γ|}`, and moving it out of slot one produces `conj((−i)^{|γ|}) = i^{|γ|}` — which fills
`eq:P08-Sindef`'s own slot, at the OPPOSITE moment normalization: this repo's
`Limit.sepsMomentTerm` carries `(-i)^{|γ|}` where `eq:P08-vSeps` carries `i^{|β|}`, so the
conjugated constant produced here is `i^{|γ|}` where the display writes
`conj(i^{|β|}) = (−i)^{|β|}` — the same term once the flip is applied on both sides, NOT the
same complex number. Write the sign out at the use site; do not leave it to
`simp` (run_acceleration §3.2).

Regime: every `P`, `t`, `r`, `c`, `x`, `y`, `d`. Faithfulness: exact (helper). -/
theorem coeffPairing_gevreyMul_const_mul_left (P : LDParameters d) (t r : ℝ) (c : ℂ)
    (x y : MixedCoeffField d d) :
    coeffPairing (gevreyMul P t r (fun k η => c * x k η)) y
      = (starRingEnd ℂ) c * coeffPairing (gevreyMul P t r x) y := by
  have hpt : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (starRingEnd ℂ) (gevreyMul P t r (fun k η => c * x k η) k η) * y k η
        = (starRingEnd ℂ) c
          * ((starRingEnd ℂ) (gevreyMul P t r x k η) * y k η) := by
    intro k η
    simp only [gevreyMul, weightMulCoeff_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [coeffPairing_apply, coeffPairing_apply]
  have hint : ∀ k : LatticeVec d,
      (∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (gevreyMul P t r (fun k η => c * x k η) k η) * y k η)
        = (starRingEnd ℂ) c
          * ∫ η : EuclideanSpace ℝ (Fin d),
              (starRingEnd ℂ) (gevreyMul P t r x k η) * y k η := by
    intro k
    have h1 : (∫ η : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) (gevreyMul P t r (fun k η => c * x k η) k η) * y k η)
        = ∫ η : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) c
            * ((starRingEnd ℂ) (gevreyMul P t r x k η) * y k η) :=
      integral_congr_ae (Filter.Eventually.of_forall fun η => hpt k η)
    rw [h1]
    exact integral_const_mul ((starRingEnd ℂ) c) _
  simp only [hint]
  exact tsum_mul_left

/-! ## Item C2 — a real multiplier changes slots for free -/

/-- **`prop:P08-decomp` Step 2 — self-adjointness of a real Fourier multiplier on this carrier:**

    ⟪𝖶_r(μ·x) , 𝖶_r y⟫ = ⟪𝖶_r x , 𝖶_r(μ·y)⟫    for real-valued `μ`.

The two integrands are **equal pointwise** — `μ` and the Gevrey–Sobolev weight are both real, so
conjugation does not see either — hence `tsum_congr` after `integral_congr`. **No integrability
licence, no `MemLp`.** The source states its Step 2 as `⟪Bu, S_ε Bv⟫ = ⟪S_ε Bu, Bv⟫` for real
`σ_ε`; its `L²` hypotheses are there only to make the two pairings *defined*, which
`Limit.coeffPairing`'s totality already achieves.

⚠ Kept separate from `coeffPairing_gevreyMul_const_mul_left`: that one conjugates, this one does
not, and merging them would hide which slot the mismatch symbol is in — the defect class
`Gevrey/Nonlinear/Main/Mismatch/Cores.lean` records, invisible to every modulus-level check.

Regime: every `P`, `t`, `r`, every real `μ`, every `x`, `y`, every `d`.

Faithfulness: exact — `prop:P08-decomp` Step 2 at an arbitrary real multiplier, of which
`σ_ε` and each `∂_η^β σ_ε` is one. -/
theorem coeffPairing_gevreyMul_realMul_symm (P : LDParameters d) (t r : ℝ)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (x y : MixedCoeffField d d) :
    coeffPairing (gevreyMul P t r (weightMulCoeff μ x)) (gevreyMul P t r y)
      = coeffPairing (gevreyMul P t r x) (gevreyMul P t r (weightMulCoeff μ y)) := by
  rw [coeffPairing_apply, coeffPairing_apply]
  refine tsum_congr fun k => integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [gevreyMul, weightMulCoeff_apply, map_mul, Complex.conj_ofReal]
  ring

end

end Limit

end LandauDamping
