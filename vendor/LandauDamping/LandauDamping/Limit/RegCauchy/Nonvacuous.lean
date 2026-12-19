import LandauDamping.Limit.GlobalData.Solution
import LandauDamping.Limit.RegCauchy.Main
import LandauDamping.Limit.RegLicence.S3Fibre

/-!
# P15 Layer D — conditional non-vacuity of the regularized Cauchy class

The global-data solution theorem supplies the carrier, full velocity-moment naming, all-time
smoothness of the zero moment, and product-measure measurability.  It does not yet supply every
field of the strengthened `RegClass`: in particular, its Gevrey clauses stop at the retained
moment range.  `RegClassResidual` records exactly the remaining analytic data instead of hiding
them in an unconditional existence claim.

## Three clauses this residual no longer carries

* **`RegClass.hS3` and `hS3mid`.**  Both are *consequences* of the residual's own `hL2` and
  `hfin` — see `Limit/RegLicence/S3Fibre.lean` for why the intermediate order `p_mid = q₀ + d + 1`
  is exactly one Cauchy–Schwarz order above `q₀` — so `RegClassResidual` no longer lists them and
  `regClass_of_globalData` takes them as explicit slots, in the same style as `hvel` and `hareg`.
  `Limit.s3RegX_low_of_regClassResidual` fills the first for free, and
  `Limit.s3RegX_mid_of_regClassResidual` fills the second under `Limit.s3Admissible`.
* **`RegClass.hint`.**  Deleted from `RegClass` itself, so the residual no longer owes it.  It was
  redundant: `Limit.RegClass.hint_zero_at` derives the `alpha = 0` case from `hfinTop` and
  `hmeasfib`, and a census found every consumer in the tree spending it at `alpha = 0`.  Its
  all-`alpha` binder was the last qualitative obstruction to inhabiting the residual at the
  constructed witness — see `MATH-P15D-regclass-globaldata`.
* **Negative time.**  Every all-time field is stated on `Set.Ici (0 : ℝ)`, matching `RegClass`; see
  that structure's module docstring for the census behind the change.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- The analytic fields not supplied, in their present forward-time and one-extra-moment forms, by
`exists_regProfileSolution_globalData13_unconditional`.

The global theorem's full moment-family clause, its `hareg`, and the solution structure's
product-measure measurability are deliberately absent: `regClass_of_globalData` supplies those
three fields itself. -/
structure RegClassResidual (P : LDParameters d) (eps : ℝ) (W : LatticeVec d → ℂ)
    (q0 T M : ℝ) (S : RegProfileSolution P eps W) where
  hbconj : ∀ t ∈ Set.Ici (0 : ℝ), ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
    S.a t 0 (-k) (-eta) = (starRingEnd ℂ) (S.a t 0 k eta)
  hL2 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
    ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k xi * ‖S.a t alpha k xi‖) ^ 2)
  hL2Top : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
    ∀ alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)),
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k xi * ‖S.a t alpha k xi‖) ^ 2)
  hfin : ∀ t ∈ Set.Ici (0 : ℝ), ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevWeight (pmidOf q0 d))
        (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤
      ∧ weightedCoeffSq
          (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
          (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤
  hfinTop : ∀ t ∈ Set.Ici (0 : ℝ), ∀ alpha ∈ multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2)),
    weightedCoeffSq
      (sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s)
      (mixedCoeffUncurry (S.a t alpha)) ≠ ⊤
  hboundMid : ∀ t ∈ Set.Icc (0 : ℝ) T,
    xmidNorm P q0 (fun alpha => mixedCoeffUncurry (S.a t alpha)) ≤ M
  hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
    xlowNorm P (q0 + 1) (fun alpha => mixedCoeffUncurry (S.a t alpha)) ≤ M
  hl1L2 : ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), l1L2Norm (S.a t alpha) ≠ ⊤
  hf0 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    l1L2Norm (S.f0 alpha) ≠ ⊤
      ∧ weightedCoeffSq (sobolevWeight (q0 + 1))
          (mixedCoeffUncurry (S.f0 alpha)) ≠ ⊤
  hf0meas : ∀ alpha : Fin d → ℕ,
    AEStronglyMeasurable (mixedCoeffUncurry (S.f0 alpha)) (coeffMeasure d d)
  hf0bound : xmidNorm P q0 (fun alpha => mixedCoeffUncurry (S.f0 alpha)) ≤ M
  hf0boundOne : xlowNorm P (q0 + 1) (fun alpha => mixedCoeffUncurry (S.f0 alpha)) ≤ M
  hener : ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      gevreyNormB P t (mixedCoeffUncurry (S.a t alpha)) ≤ M
  henerTop : ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∑ alpha ∈ multiIndexLeDeg d (d / 2 + 2),
      gevreyNormB P t (mixedCoeffUncurry (S.a t alpha)) ≤ M

/-! ## The two `S3` slots, discharged from the residual's own `L²` data -/

/-- **`Limit.RegClass.hS3` at any solution carrying the residual data, for free.**

`Limit.s3RegX_low_of_fibre_L2` at the solution: the naming equations are
`RegProfileSolution.hvel`, fibre measurability is sliced from `RegProfileSolution.hmeas`, and the
`L²` input is `RegClassResidual.hL2` — the intermediate order `p_mid = q₀ + d + 1` is exactly one
Cauchy–Schwarz order above `q₀`.

Interval and regime: the forward half-line; the retained moment range; every real `q₀`.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem s3RegX_low_of_regClassResidual (P : LDParameters d) {eps q0 T M : ℝ}
    {W : LatticeVec d → ℂ} {S : RegProfileSolution P eps W}
    (R : RegClassResidual P eps W q0 T M S)
    (hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta))) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun zeta : X d =>
        ((sobolevGevreyWeight q0 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
          S.a t 0 k (xToEuclidean zeta)) := by
  intro t ht k
  exact s3RegX_low_of_fibre_L2 P q0 (S.a t) (fun alpha halpha => S.hvel t alpha halpha) k
    (CoordSobolev.contDiff_nat_of_infty (hareg t ht k) (Nat.floor P.m + 2))
    (fun alpha => aestronglyMeasurable_slice_of_coeffMeasure (S.hmeas t alpha) k)
    (R.hL2 t ht k)

/-- **`Limit.RegClass.hS3mid` at any solution carrying the residual data**, under the named side
condition `Limit.s3Admissible`.

`Limit.s3RegX_mid_of_gevrey_fin` at the solution: the same Cauchy–Schwarz argument one order
higher, whose `L²` input is `RegClassResidual.hfin`'s Gevrey conjunct rather than `hL2`.

Interval and regime: the forward half-line; the retained moment range; `s3Admissible P q₀`, i.e.
`p_mid + d + 1 ≤ σ + 1` on top of `q0Admissible`.

Faithfulness: exact (an implication between landed class fields; no source label). -/
theorem s3RegX_mid_of_regClassResidual (P : LDParameters d) {eps q0 T M : ℝ}
    {W : LatticeVec d → ℂ} {S : RegProfileSolution P eps W}
    (hs3 : s3Admissible P q0)
    (R : RegClassResidual P eps W q0 T M S)
    (hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta))) :
    ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun zeta : X d =>
        ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
          S.a t 0 k (xToEuclidean zeta)) := by
  intro t ht k
  exact s3RegX_mid_of_gevrey_fin P t hs3 (S.a t) (fun alpha halpha => S.hvel t alpha halpha) k
    (CoordSobolev.contDiff_nat_of_infty (hareg t ht k) (Nat.floor P.m + 2))
    (fun alpha => aestronglyMeasurable_slice_of_coeffMeasure (S.hmeas t alpha) k)
    (fun alpha halpha => (R.hfin t ht alpha halpha).2)

/-! ## The class constructor -/

/-- Blueprint item 26's class constructor, with its exact residual made explicit.

The hypotheses `hvel` and `hareg` are clauses 9 and 4 of
`exists_regProfileSolution_globalData13_unconditional`, restricted to the forward half-line on
which `RegClass` now states them.  The two `S3` bundles are slots rather than residual fields:
`Limit.s3RegX_low_of_regClassResidual` fills the first from `R` alone, and
`Limit.s3RegX_mid_of_regClassResidual` fills the second from `R` and `Limit.s3Admissible`.  Fibre
measurability is sliced directly from `RegProfileSolution.hmeas`. -/
theorem regClass_of_globalData (P : LDParameters d) {eps q0 T M C_W gamma : ℝ} {N : ℕ}
    {W : LatticeVec d → ℂ}
    {S : RegProfileSolution P eps W}
    (heps : 0 < eps) (hq : d < 2 * Nat.floor P.m) (hq0 : q0Admissible P q0)
    (hN : (N : ℝ) = q0 + 1) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (hvel : ∀ t ∈ Set.Ici (0 : ℝ), IsVelocityMomentFamily (S.a t))
    (hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    (hS3 : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun zeta : X d =>
        ((sobolevGevreyWeight q0 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
          S.a t 0 k (xToEuclidean zeta)))
    (hS3mid : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      S3RegX (Nat.floor P.m) (fun zeta : X d =>
        ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean zeta) : ℝ) : ℂ) *
          S.a t 0 k (xToEuclidean zeta)))
    (R : RegClassResidual P eps W q0 T M S) :
    RegClass P eps W q0 T M C_W gamma N S := by
  refine
    { heps := heps
      hq := hq
      hq0 := hq0
      hN := hN
      hCW := hCW
      hgam := hgam
      hW := hW
      hWconj := hWconj
      hbconj := R.hbconj
      hvelTop := fun t ht =>
        isVelocityMomentFamilyOn_of_full (multiIndexLeDeg d (max (Nat.floor P.m) (d / 2 + 2))) (hvel t ht)
      hareg := hareg
      hS3 := hS3
      hS3mid := hS3mid
      hL2 := R.hL2
      hL2Top := R.hL2Top
      hfin := R.hfin
      hfinTop := R.hfinTop
      hboundMid := R.hboundMid
      hmeasfib := fun t _ alpha k =>
        aestronglyMeasurable_slice_of_coeffMeasure (S.hmeas t alpha) k
      hbound := R.hbound
      hl1L2 := R.hl1L2
      hf0 := R.hf0
      hf0meas := R.hf0meas
      hf0measFibre := fun alpha k =>
        aestronglyMeasurable_slice_of_coeffMeasure (R.hf0meas alpha) k
      hf0bound := R.hf0bound
      hf0boundOne := R.hf0boundOne
      hener := R.hener
      henerTop := R.henerTop }

/-- The quantitative conclusion of item 24, named so the conditional non-vacuity theorem can
state that the stability result itself—not merely the class types—is inhabited. -/
def RegCauchyConclusion (P : LDParameters d) {eps eps' : ℝ} (W : LatticeVec d → ℂ)
    (q0 T M C_W gamma CRem : ℝ) (N : ℕ)
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
      ≤ Real.sqrt ((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
        * Real.sqrt
          (gronwallBound (sqXlow P q0 (S.a 0 - S'.a 0))
            (cauchyGronRate P
              (regLinConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2)))
            (((multiIndexLeDeg d (Nat.floor P.m)).card : ℝ)
              * (CRem * (1 + T) ^ (q0 + 2)
                * regRemModulus d P q0 eps eps' * M) ^ 2) t)

/-- Blueprint item 26's honest non-vacuity seam.

Once two global-data solutions carry the explicit residual class data, both the pair licence and
item 22's remainder bridge are theorems.  Only `RegEnergyInput` remains a hypothesis; it does not
follow from the current global-data theorem.

The admissibility hypothesis is `Limit.s3Admissible` rather than `Limit.q0Admissible`: the two
`S3` bundles are derived here rather than assumed, and the intermediate one costs the extra
Cauchy–Schwarz order. -/
theorem reg_cauchy_nonvacuous (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma CRem : ℝ} {N : ℕ}
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W)
    (heps : 0 < eps) (heps' : 0 < eps')
    (hq : d < 2 * Nat.floor P.m) (hs3 : s3Admissible P q0)
    (hN : (N : ℝ) = q0 + 1) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 →
      ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (hvel : ∀ t ∈ Set.Ici (0 : ℝ), IsVelocityMomentFamily (S.a t))
    (hvel' : ∀ t ∈ Set.Ici (0 : ℝ), IsVelocityMomentFamily (S'.a t))
    (hareg : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => S.a t 0 k (xToEuclidean zeta)))
    (hareg' : ∀ t ∈ Set.Ici (0 : ℝ), ∀ k : LatticeVec d,
      ContDiff ℝ ∞ (fun zeta : X d => S'.a t 0 k (xToEuclidean zeta)))
    (R : RegClassResidual P eps W q0 T M S)
    (R' : RegClassResidual P eps' W q0 T M S')
    (hf0 : S.f0 = S'.f0) (hT0 : 0 ≤ T) (heps1 : max eps eps' ≤ 1)
    (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (henergy : RegEnergyInput P W q0 T S S') :
    ∃ _C : RegClass P eps W q0 T M C_W gamma N S,
      ∃ _C' : RegClass P eps' W q0 T M C_W gamma N S',
        RegDiffLicense P W q0 T S S' ∧
          RegCauchyConclusion P W q0 T M C_W gamma CRem N S S' := by
  let C := regClass_of_globalData P heps hq hs3.q0Admissible hN hCW hgam hW hWconj hvel hareg
    (s3RegX_low_of_regClassResidual P R hareg)
    (s3RegX_mid_of_regClassResidual P hs3 R hareg) R
  let C' := regClass_of_globalData P heps' hq hs3.q0Admissible hN hCW hgam hW hWconj hvel' hareg'
    (s3RegX_low_of_regClassResidual P R' hareg')
    (s3RegX_mid_of_regClassResidual P hs3 R' hareg') R'
  refine ⟨C, C', regDiffLicense_of_class C C', ?_⟩
  exact reg_cauchy_stability P S S' C C' (regDiffLicense_of_class C C') hf0 hT0 heps1
    hconst henergy

end

end Limit

end LandauDamping
