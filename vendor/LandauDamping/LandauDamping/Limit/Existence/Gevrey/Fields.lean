import LandauDamping.Limit.Existence.Gevrey.Weighted

/-!
# P20b Layer G4b — `GlobalData13`'s three solution-side fields at the constructed limit

Blueprint items 53–56. `Gevrey/Weighted.lean` (item 52) delivers the one estimate all three fields
are read off:

    ‖∂_η^β(Ψ_{σ+1,λ†(τ),s}(k,·)·f̂(t,k,·))(ζ)‖ ≤ C_w·e^{−δ(τ)⟨k,ζ⟩^{s}} ,
    δ(τ) = (λ₁ − λ†(τ))/2 .

Everything here is bookkeeping on that inequality: squaring plus a fibre integral (item 53,
`hL2`), the `S3RegX` bundle (item 54, `hreg`), squaring plus a bracket split into a lattice sum and
a fibre integral (item 55, `hfinA`), and the package (item 56).

## What item 54 costs, and why it was Part B's widest error bar

`Limit.S3RegX_gevrey_picardLimit` is the **first from-scratch `S3RegX` producer in either
repository** (`MATH-P20-s3regx-no-producer`). Its `C^∞` conjunct is where the two halves of P20b
meet: it is the weight's smoothness times **Part A's item 32**
(`Limit.contDiff_picardLimitZero_fibre`), which is the single fact `DEC-P20-moment-construction`
identified as missing. The other two conjuncts are item 52 dominated by item 41, once directly and
once squared, transported to the `X d` chart along `FieldTrace.xToEuclidean_measurePreserving`.

## GATE P20b-F, branch (F-i) — and where branch (F-iii) lives

Item 56 states the three fields here **only** in the local, clamped-field form on `Set.Icc 0 T'`
under `hcover : Set.Ico 0 T' ⊆ Set.Ioo (t0 − r) (t0 + r)`. Branch (F-ii) — the same clauses on all
of `Set.Ici 0` for the *clamped* family — was **refused** by the human gate: it reads as a global
regularity claim for a family that is a constant extension of the solution outside the window,
which is precisely the shape `MATH-P20a-global-headline-vacuous` exists to flag. It is not written
anywhere.

Branch (F-iii) — the honest glued form, on all of `Set.Ici 0`, at a hypothesized *graded* exhausting
family — **landed in `Gevrey/FieldsGlobal.lean`** once `DEC-P20a-partC-checkpoint` closed. See
`DEC-P20b-gevrey-fieldset`.

## Each of items 53–55 is stated twice, and neither copy is a wrapper

Branch (F-iii) needs items 53–55 at a field that is **not** `Limit.picardLimitZero`, so each is
stated at a free field carrying the Gevrey envelope as a hypothesis (`…_of_gevBound`), with the
constructed-limit form as the named corollary. For `hL2` and `hfinA` the corollary is a one-liner —
item 50 supplies the hypothesis. For `hreg` the two forms are **independent proofs**, because item
50's Gevrey constant is `α`-graded (so item 52 carries a sum over the truncated range) while a
hypothesized envelope is uniform in `α` (so the abstract item 52 carries `#{|α| ≤ ⌊Pp.m⌋}` times
it). This is the abstraction §−2.5 of the blueprint asked for, retrofitted; writing it first would
have been free.

## Interval and regime

Every `d`; the graded Picard setup's window `[t0 − r, t0 + r]` for the field time and `[0, ∞)` for
the radius time (items 53–55), and `Set.Icc 0 T'` under `hcover` for item 56; the truncated
multi-index range `multiIndexLeDeg d ⌊Pp.m⌋`; the weight is
`sobolevGevreyWeight (Pp.sigma + 1) (lam Pp τ) Pp.s`, matching `GlobalData13` exactly.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H34 (`hreg`), H35 (`hL2`)
and H36 (`hfinA`) of `thm:P13-main`, as transcribed in
`LandauDamping/Gevrey/GlobalClosure/Data.lean`;
`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`, for the family they
are asserted of.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

section Fields

variable {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} {Pp : LDParameters d} {Gf0 Gin : ℝ}

/-! ## Smoothness and integrability infrastructure for the three fields -/

/-- **Every velocity moment of a smooth fibre is itself a smooth fibre**, not just the zeroth.

`Limit.iteratedCoordDerivX_momentOf_chart` identifies `∂_η^α` of the `α = 0` fibre with
`i^{|α|}·a_α`, and `CoordSobolev.contDiff_iteratedCoordDerivX` keeps `C^∞` under a coordinate
derivative. `Limit.contDiff_of_contDiff_chart` moves the result off the `X d` chart, which is where
the `hL2` field is stated.

Interval and regime: every `d`, every field `C`, every time `t` — the hypothesis and the conclusion
are read at that one time, since `Limit.momentOf C t` depends on `C` only through `C t`.

Faithfulness: exact (helper). -/
theorem contDiff_momentOf_fibre {C : ℝ → MixedCoeffField d d} {t : ℝ} {k : LatticeVec d}
    (hsm : ContDiff ℝ ∞ (fun ζ : X d => C t k (xToEuclidean ζ))) (α : Fin d → ℕ) :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) => momentOf C t α k ξ) := by
  have hI : (Complex.I ^ (∑ i, α i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hder : ContDiff ℝ ∞ (iteratedCoordDerivX α (fun ζ : X d => C t k (xToEuclidean ζ))) :=
    contDiff_iteratedCoordDerivX α hsm
  refine contDiff_of_contDiff_chart ?_
  have hfun : (fun ζ : X d => momentOf C t α k (xToEuclidean ζ))
      = fun ζ : X d => (Complex.I ^ (∑ i, α i))⁻¹
          * iteratedCoordDerivX α (fun z : X d => C t k (xToEuclidean z)) ζ := by
    funext ζ
    rw [iteratedCoordDerivX_momentOf_chart, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  rw [hfun]
  exact contDiff_const.mul hder

/-- **Every velocity moment of the constructed limit is a smooth fibre** — Part A's item 32
(`Limit.contDiff_picardLimitZero_fibre`) fed to `Limit.contDiff_momentOf_fibre`.

Faithfulness: exact (helper). -/
theorem contDiff_momentOf_picardLimitZero_fibre
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) (α : Fin d → ℕ) (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) =>
      momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t α k ξ) :=
  contDiff_momentOf_fibre (contDiff_picardLimitZero_fibre P ht k) α

/-- The stretched-exponential majorant of item 41, read on the `X d` chart that `S3RegX` lives on.
`FieldTrace.xToEuclidean_measurePreserving` is a measure-preserving embedding, so integrability
transports verbatim. -/
theorem integrable_exp_neg_mixedBracket_rpow_chart {delta s : ℝ} (hdelta : 0 < delta) (hs : 0 < s)
    (k : LatticeVec d) :
    Integrable (fun ζ : X d =>
      Real.exp (-(delta * mixedBracket k (xToEuclidean ζ) ^ s))) volume := by
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  exact ((xToEuclidean_measurePreserving d).integrable_comp_emb hemb
    (g := fun η : EuclideanSpace ℝ (Fin d) => Real.exp (-(delta * mixedBracket k η ^ s)))).mpr
    (integrable_exp_neg_mixedBracket_rpow hdelta hs k)

/-! ## Item 53 — `GlobalData13.hL2` at the constructed field -/

/-- **Blueprint item 53 — `GlobalData13.hL2` (P13 H35) at the constructed limit.**

`(Ψ_{σ+1,λ†(τ),s}(k,·)·‖a_α(t,k,·)‖)²` is integrable on the velocity fibre, at every mode `k` and
every truncated multi-index `α`.

The workhorse squared gives the pointwise bound `C²·e^{−2δ(τ)⟨k,η⟩^{s}}`, and item 41
(`Limit.integrable_exp_neg_mixedBracket_rpow`) supplies its integrability. `hL2` is stated per
mode, so no lattice sum is needed here.

⚠ **Stated at a free field carrying the Gevrey envelope as a hypothesis**, with the
constructed-limit form below as its corollary; GATE P20b-F branch (F-iii) instantiates it at the
glued global solution.

Faithfulness: exact. -/
theorem integrable_gevrey_of_gevBound {Ghat : ℝ} {C : ℝ → MixedCoeffField d d} {t tau : ℝ}
    (htau : 0 ≤ tau) (k : LatticeVec d)
    (hsm : ContDiff ℝ ∞ (fun ζ : X d => C t k (xToEuclidean ζ))) {α : Fin d → ℕ}
    (hgev : GevBound (gevUpgradeRadius Pp tau) Pp.s Ghat (momentOf C t α)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ
        * ‖momentOf C t α k ξ‖) ^ 2) volume := by
  set gap : ℝ := gevUpgradeGap Pp tau with hgapdef
  set Cw : ℝ := gevAbsWeightedMomentConst Pp tau Ghat with hCdef
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hgap0 : (0 : ℝ) < gap := gevUpgradeGap_pos (Pp := Pp) htau
  have hC0 : (0 : ℝ) ≤ Cw := gevAbsWeightedMomentConst_nonneg htau hgev.nonneg
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ
        * ‖momentOf C t α k ξ‖) ^ 2) := by
    have hΨ : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) =>
        sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ) :=
      (contDiff_sobolevGevreyWeight (lam Pp tau) Pp.s (Pp.sigma + 1) k).continuous
    exact (hΨ.mul (contDiff_momentOf_fibre hsm α).continuous.norm).pow 2
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k ξ ^ Pp.s))) volume :=
    (integrable_exp_neg_mixedBracket_rpow (by linarith) hs0 k).const_mul (Cw ^ 2)
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have hptw := weighted_gevBound_le htau hgev k ξ
  have hΨ0 : (0 : ℝ) ≤ sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ :=
    (sobolevGevreyWeight_pos _ _ _ k ξ).le
  have hsq : (Cw * Real.exp (-(gap * mixedBracket k ξ ^ Pp.s))) ^ 2
      = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k ξ ^ Pp.s)) := by
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ
          * ‖momentOf C t α k ξ‖) ^ 2
      ≤ (Cw * Real.exp (-(gap * mixedBracket k ξ ^ Pp.s))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hptw 2
    _ = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k ξ ^ Pp.s)) := hsq

/-- **Blueprint item 53 — `GlobalData13.hL2` (P13 H35) at the constructed limit**, from the
abstract form with Part A's item 32 supplying `hsm` and item 50 the Gevrey envelope.

Faithfulness: exact. -/
theorem integrable_gevrey_picardLimit
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (GD : GevData d Pp Gf0 Gin f0 f_in)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) {tau : ℝ} (htau : 0 ≤ tau)
    (k : LatticeVec d) {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ
        * ‖momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t α k ξ‖) ^ 2) volume :=
  integrable_gevrey_of_gevBound
    (Ghat := gevLimitMomentConst d P.hbase.hε Pp T C_W S0 Gf0 Gin |t - t0| tau P.budget α)
    htau k (contDiff_picardLimitZero_fibre P ht k)
    (gevBound_momentOf_picardLimitZero P GD (gevUpgradeRadius_nonneg Pp tau)
      (gevUpgradeRadius_lt_lam1 htau) ht hα)

/-! ## Item 54 — `GlobalData13.hreg` at the constructed field -/

/-- **Blueprint item 54 — `GlobalData13.hreg` (P13 H34) at the constructed limit**, and the first
from-scratch `S3RegX` producer in either repository (`MATH-P20-s3regx-no-producer`).

The three conjuncts:

* `ContDiff ℝ ∞` of the weighted fibre — the weight's smoothness times **Part A's item 32**
  (`Limit.contDiff_picardLimitZero_fibre`). This is the join between the two parts of P20b.
* `Integrable` of every `∂^β` of order `≤ ⌊Pp.m⌋` — item 52's pointwise bound dominated by item
  41, transported to `X d` along `FieldTrace.xToEuclidean_measurePreserving`.
* `MemLp … 2` of the same — the square of item 52's bound, dominated the same way.

Faithfulness: exact. -/
theorem S3RegX_gevrey_picardLimit
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (GD : GevData d Pp Gf0 Gin f0 f_in)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) {tau : ℝ} (htau : 0 ≤ tau)
    (k : LatticeVec d) :
    S3RegX (Nat.floor Pp.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t 0 k (xToEuclidean ζ)) := by
  set gap : ℝ := gevUpgradeGap Pp tau with hgapdef
  set Cw : ℝ := gevWeightedDerivConst d P.hbase.hε Pp T C_W S0 Gf0 Gin |t - t0| tau P.budget
    with hCwdef
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hgap0 : (0 : ℝ) < gap := gevUpgradeGap_pos (Pp := Pp) htau
  have hCw0 : (0 : ℝ) ≤ Cw :=
    gevWeightedDerivConst_nonneg d P.hbase.hε P.hbase.hT P.hbase.hCW.le P.hbase.hS
      GD.Gf0_nonneg GD.Gin_nonneg (abs_nonneg _) htau P.budget_nonneg
  have hfun : (fun ζ : X d =>
        ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t 0 k (xToEuclidean ζ))
      = fun ζ : X d =>
        ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean ζ) := by
    simp only [momentOf_zero]
  rw [hfun]
  -- the weighted fibre is smooth: the weight times Part A's item 32
  have hΨc : ContDiff ℝ ∞ (fun ζ : X d =>
      ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)) :=
    CoordSobolev.contDiff_comp_toEuclid (Complex.ofRealCLM.contDiff.comp
      ((contDiff_sobolevGevreyWeight (lam Pp tau) Pp.s (Pp.sigma + 1) k).of_le le_top))
  have hprod : ContDiff ℝ ∞ (fun ζ : X d =>
      ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean ζ)) :=
    hΨc.mul (contDiff_picardLimitZero_fibre P ht k)
  refine ⟨CoordSobolev.contDiff_nat_of_infty hprod (Nat.floor Pp.m + 2), ?_, ?_⟩
  · -- `L¹` of every coordinate derivative of order `≤ ⌊Pp.m⌋`
    intro β hβ
    have hβ' : β ∈ multiIndexLeDeg d (Nat.floor Pp.m) := mem_multiIndexLeDeg.mpr hβ
    have hmeas := (contDiff_iteratedCoordDerivX β hprod).continuous.aestronglyMeasurable
      (μ := (volume : Measure (X d)))
    have hdom := (integrable_exp_neg_mixedBracket_rpow_chart hgap0 hs0 k).const_mul Cw
    exact hdom.mono' hmeas (Filter.Eventually.of_forall fun ζ =>
      pointwise_weighted_moment_le P GD ht htau hβ' k ζ)
  · -- `L²` of the same, through the squared pointwise bound
    intro β hβ
    have hβ' : β ∈ multiIndexLeDeg d (Nat.floor Pp.m) := mem_multiIndexLeDeg.mpr hβ
    have hcont := (contDiff_iteratedCoordDerivX β hprod).continuous
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
    have hdom2 := (integrable_exp_neg_mixedBracket_rpow_chart (delta := 2 * gap)
      (by linarith) hs0 k).const_mul (Cw ^ 2)
    refine hdom2.mono' (hcont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => ?_)
    have hptw := pointwise_weighted_moment_le P GD ht htau hβ' k ζ
    have hsq : (Cw * Real.exp (-(gap * mixedBracket k (xToEuclidean ζ) ^ Pp.s))) ^ 2
        = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k (xToEuclidean ζ) ^ Pp.s)) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖iteratedCoordDerivX β (fun ζ : X d =>
            ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
              * picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean ζ)) ζ‖ ^ 2
        ≤ (Cw * Real.exp (-(gap * mixedBracket k (xToEuclidean ζ) ^ Pp.s))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hptw 2
      _ = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k (xToEuclidean ζ) ^ Pp.s)) := hsq

/-- **`GlobalData13.hreg` at a hypothesized graded Gevrey envelope** — the abstract sibling of
`Limit.S3RegX_gevrey_picardLimit`, and the clause GATE P20b-F branch (F-iii) reads off the glued
global solution. The `C^∞` conjunct is the weight's smoothness times the hypothesis `hsm`; the other
two are `Limit.pointwise_weighted_gevBound_le` dominated by item 41, once directly and once squared.

⚠ **Neither this nor `Limit.S3RegX_gevrey_picardLimit` is an instance of the other**, and the reason
is the constant: item 50's Gevrey constant is `α`-graded, so `Limit.pointwise_weighted_moment_le`
carries a *sum* over the truncated range, while a hypothesized envelope is uniform in `α` and
`Limit.pointwise_weighted_gevBound_le` carries `#{|α| ≤ ⌊Pp.m⌋}` times it.

Interval and regime: every `d`, every field time `t`, every radius time `0 ≤ τ`; the truncated
multi-index range `multiIndexLeDeg d ⌊Pp.m⌋`.

Faithfulness: exact. -/
theorem S3RegX_gevrey_of_gevBound {Ghat : ℝ} {C : ℝ → MixedCoeffField d d} {t tau : ℝ}
    (htau : 0 ≤ tau) (k : LatticeVec d)
    (hsm : ContDiff ℝ ∞ (fun ζ : X d => C t k (xToEuclidean ζ)))
    (hgev : ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
      GevBound (gevUpgradeRadius Pp tau) Pp.s Ghat (momentOf C t α)) :
    S3RegX (Nat.floor Pp.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * momentOf C t 0 k (xToEuclidean ζ)) := by
  set gap : ℝ := gevUpgradeGap Pp tau with hgapdef
  set Cw : ℝ := gevAbsWeightedDerivConst Pp tau Ghat with hCwdef
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hgap0 : (0 : ℝ) < gap := gevUpgradeGap_pos (Pp := Pp) htau
  have hz : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor Pp.m) :=
    mem_multiIndexLeDeg.mpr (by simp)
  have hCw0 : (0 : ℝ) ≤ Cw := gevAbsWeightedDerivConst_nonneg htau (hgev 0 hz).nonneg
  have hfun : (fun ζ : X d =>
        ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * momentOf C t 0 k (xToEuclidean ζ))
      = fun ζ : X d =>
        ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
          * C t k (xToEuclidean ζ) := by
    simp only [momentOf_zero]
  rw [hfun]
  have hΨc : ContDiff ℝ ∞ (fun ζ : X d =>
      ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)) :=
    CoordSobolev.contDiff_comp_toEuclid (Complex.ofRealCLM.contDiff.comp
      ((contDiff_sobolevGevreyWeight (lam Pp tau) Pp.s (Pp.sigma + 1) k).of_le le_top))
  have hprod : ContDiff ℝ ∞ (fun ζ : X d =>
      ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * C t k (xToEuclidean ζ)) := hΨc.mul hsm
  refine ⟨CoordSobolev.contDiff_nat_of_infty hprod (Nat.floor Pp.m + 2), ?_, ?_⟩
  · -- `L¹` of every coordinate derivative of order `≤ ⌊Pp.m⌋`
    intro β hβ
    have hβ' : β ∈ multiIndexLeDeg d (Nat.floor Pp.m) := mem_multiIndexLeDeg.mpr hβ
    have hmeas := (contDiff_iteratedCoordDerivX β hprod).continuous.aestronglyMeasurable
      (μ := (volume : Measure (X d)))
    have hdom := (integrable_exp_neg_mixedBracket_rpow_chart hgap0 hs0 k).const_mul Cw
    exact hdom.mono' hmeas (Filter.Eventually.of_forall fun ζ =>
      pointwise_weighted_gevBound_le htau k hsm hgev hβ' ζ)
  · -- `L²` of the same, through the squared pointwise bound
    intro β hβ
    have hβ' : β ∈ multiIndexLeDeg d (Nat.floor Pp.m) := mem_multiIndexLeDeg.mpr hβ
    have hcont := (contDiff_iteratedCoordDerivX β hprod).continuous
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
    have hdom2 := (integrable_exp_neg_mixedBracket_rpow_chart (delta := 2 * gap)
      (by linarith) hs0 k).const_mul (Cw ^ 2)
    refine hdom2.mono' (hcont.norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => ?_)
    have hptw := pointwise_weighted_gevBound_le htau k hsm hgev hβ' ζ
    have hsq : (Cw * Real.exp (-(gap * mixedBracket k (xToEuclidean ζ) ^ Pp.s))) ^ 2
        = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k (xToEuclidean ζ) ^ Pp.s)) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc ‖iteratedCoordDerivX β (fun ζ : X d =>
            ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
              * C t k (xToEuclidean ζ)) ζ‖ ^ 2
        ≤ (Cw * Real.exp (-(gap * mixedBracket k (xToEuclidean ζ) ^ Pp.s))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hptw 2
      _ = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k (xToEuclidean ζ) ^ Pp.s)) := hsq

/-! ## Item 55 — `GlobalData13.hfinA` at the constructed field -/

/-- **Blueprint item 55 — `GlobalData13.hfinA` (P13 H36) at the constructed limit.**

    𝓜_{Ψ_{σ+1,λ†(τ),s}}(a_α(t)) = ∑_k ∫ Ψ²‖a_α‖² dη ≠ ⊤ .

**This is where item 40 is spent.** The workhorse squared bounds the integrand by
`C²e^{−2δ(τ)⟨k,η⟩^{s}}`; the bracket split `Limit.half_add_le_mixedBracket_rpow` turns
`2δ⟨k,η⟩^{s}` into `δ(|k|^{s} + ⟨η⟩^{s})`, after which item 40
(`Limit.summable_exp_neg_latticeNorm_rpow`) sums the lattice and item 41
(`Limit.integrable_exp_neg_jbr_rpow`) integrates the fibre.

⚠ **Stated at a free field carrying the Gevrey envelope as a hypothesis**, with the
constructed-limit form below as its corollary; GATE P20b-F branch (F-iii) instantiates it at the
glued global solution.

Faithfulness: exact. -/
theorem weightedCoeffSq_gevrey_of_gevBound_ne_top {Ghat : ℝ} {C : ℝ → MixedCoeffField d d}
    {t tau : ℝ} (htau : 0 ≤ tau) {α : Fin d → ℕ}
    (hgev : GevBound (gevUpgradeRadius Pp tau) Pp.s Ghat (momentOf C t α)) :
    weightedCoeffSq (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s)
        (mixedCoeffUncurry (momentOf C t α)) ≠ ⊤ := by
  set gap : ℝ := gevUpgradeGap Pp tau with hgapdef
  set Cw : ℝ := gevAbsWeightedMomentConst Pp tau Ghat with hCdef
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hgap0 : (0 : ℝ) < gap := gevUpgradeGap_pos (Pp := Pp) htau
  have hC0 : (0 : ℝ) ≤ Cw := gevAbsWeightedMomentConst_nonneg htau hgev.nonneg
  -- the fibre integral (item 41)
  set I : ℝ≥0∞ := ∫⁻ η : EuclideanSpace ℝ (Fin d),
    ENNReal.ofReal (Real.exp (-(gap * jbr η ^ Pp.s))) with hIdef
  have hIfin : I ≠ ⊤ := by
    rw [hIdef, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_exp_neg_jbr_rpow (d := d) hgap0 hs0)
      (Filter.Eventually.of_forall fun η => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  -- the lattice sum (item 40)
  have hlat : Summable (fun k : LatticeVec d =>
      Cw ^ 2 * Real.exp (-(gap * latticeNorm k ^ Pp.s))) :=
    (summable_exp_neg_latticeNorm_rpow (d := d) hgap0 hs0).mul_left (Cw ^ 2)
  -- the pointwise bound, split by `Limit.half_add_le_mixedBracket_rpow`
  have hptw : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k η ^ 2
          * ‖mixedCoeffUncurry (momentOf C t α) (k, η)‖ ^ 2
        ≤ Cw ^ 2 * Real.exp (-(gap * latticeNorm k ^ Pp.s))
            * Real.exp (-(gap * jbr η ^ Pp.s)) := by
    intro k η
    have h1 := weighted_gevBound_le htau hgev k η
    have hΨ0 : (0 : ℝ) ≤ sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k η :=
      (sobolevGevreyWeight_pos _ _ _ k η).le
    have hsplit := half_add_le_mixedBracket_rpow (d := d) hs0.le k η
    have hexpsplit : Real.exp (-(2 * gap * mixedBracket k η ^ Pp.s))
        ≤ Real.exp (-(gap * latticeNorm k ^ Pp.s))
          * Real.exp (-(gap * jbr η ^ Pp.s)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      nlinarith [hsplit, hgap0]
    have hsq : (Cw * Real.exp (-(gap * mixedBracket k η ^ Pp.s))) ^ 2
        = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k η ^ Pp.s)) := by
      rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    rw [mixedCoeffUncurry_apply, ← mul_pow]
    calc (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k η
            * ‖momentOf C t α k η‖) ^ 2
        ≤ (Cw * Real.exp (-(gap * mixedBracket k η ^ Pp.s))) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = Cw ^ 2 * Real.exp (-(2 * gap * mixedBracket k η ^ Pp.s)) := hsq
      _ ≤ Cw ^ 2 * (Real.exp (-(gap * latticeNorm k ^ Pp.s))
            * Real.exp (-(gap * jbr η ^ Pp.s))) :=
          mul_le_mul_of_nonneg_left hexpsplit (by positivity)
      _ = Cw ^ 2 * Real.exp (-(gap * latticeNorm k ^ Pp.s))
            * Real.exp (-(gap * jbr η ^ Pp.s)) := by ring
  rw [weightedCoeffSq_eq_tsum_lintegral_ofReal
    (fun k η => (sobolevGevreyWeight_pos _ _ _ k η).le)]
  have hmain : (∑' k : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ENNReal.ofReal (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k η ^ 2
          * ‖mixedCoeffUncurry (momentOf C t α) (k, η)‖ ^ 2))
      ≤ (∑' k : LatticeVec d,
          ENNReal.ofReal (Cw ^ 2 * Real.exp (-(gap * latticeNorm k ^ Pp.s)))) * I := by
    rw [← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun k => ?_
    calc ∫⁻ η : EuclideanSpace ℝ (Fin d),
          ENNReal.ofReal (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k η ^ 2
            * ‖mixedCoeffUncurry (momentOf C t α) (k, η)‖ ^ 2)
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (Cw ^ 2 * Real.exp (-(gap * latticeNorm k ^ Pp.s))
              * Real.exp (-(gap * jbr η ^ Pp.s))) :=
          lintegral_mono fun η => ENNReal.ofReal_le_ofReal (hptw k η)
      _ = ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (Cw ^ 2 * Real.exp (-(gap * latticeNorm k ^ Pp.s)))
              * ENNReal.ofReal (Real.exp (-(gap * jbr η ^ Pp.s))) := by
          refine lintegral_congr fun η => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (Cw ^ 2 * Real.exp (-(gap * latticeNorm k ^ Pp.s))) * I :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top ?_ hmain
  refine ENNReal.mul_ne_top ?_ hIfin
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hlat]
  exact ENNReal.ofReal_ne_top

/-- **Blueprint item 55 — `GlobalData13.hfinA` (P13 H36) at the constructed limit**, from the
abstract form with item 50 supplying the Gevrey envelope at the working radius.

Faithfulness: exact. -/
theorem weightedCoeffSq_gevrey_picardLimit_ne_top
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (GD : GevData d Pp Gf0 Gin f0 f_in)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) {tau : ℝ} (htau : 0 ≤ tau)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    weightedCoeffSq (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s)
        (mixedCoeffUncurry (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t α)) ≠ ⊤ :=
  weightedCoeffSq_gevrey_of_gevBound_ne_top
    (Ghat := gevLimitMomentConst d P.hbase.hε Pp T C_W S0 Gf0 Gin |t - t0| tau P.budget α)
    htau
    (gevBound_momentOf_picardLimitZero P GD (gevUpgradeRadius_nonneg Pp tau)
      (gevUpgradeRadius_lt_lam1 htau) ht hα)

/-! ## Item 56 — the three fields, packaged, on the local window (GATE P20b-F, branch (F-i)) -/

/-- **Blueprint item 56, GATE P20b-F branch (F-i) — `GlobalData13`'s three solution-side fields at
the window-clamped constructed family, on `Set.Icc 0 T'`.**

The family is `A τ = a(windowClamp t0 r τ)`: the constructed solution read at the window's nearest
point. It is total, so the three clauses hold at **every** `τ ∈ [0, T']`, and under
`hcover : Set.Ico 0 T' ⊆ Set.Ioo (t0 − r) (t0 + r)` it **is** the constructed solution on
`Set.Ico 0 T'` — which is the fourth conjunct, stated so that the disclosure below is a checked
proposition rather than prose.

⚠ **Branch (F-ii) is deliberately absent** — the same three clauses on all of `Set.Ici 0` for the
clamped family is true and was **refused** at the gate: it reads as a global regularity claim for a
family that is a constant extension of the solution outside the window, which is precisely the
shape `MATH-P20a-global-headline-vacuous` exists to flag.

**This theorem stays the unconditional deliverable.** Branch (F-iii)
(`Limit.globalData13_solution_fields_glued`, `Gevrey/FieldsGlobal.lean`) reaches all of `Set.Ici 0`
at the glued global solution, but only under two graded hypotheses on the exhausting family that it
does not discharge. The two are complementary, not a replacement. See `DEC-P20b-gevrey-fieldset`.

faithfulness: weaker: the three fields are produced on the bounded interval `[0, T')` rather than
on `[0, ∞)`, and the family is the constructed solution read at the window's nearest point, which
is the identity on `[0, T')` under `hcover`. -/
theorem globalData13_solution_fields
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (GD : GevData d Pp Gf0 Gin f0 f_in) {T' : ℝ}
    (hcover : Set.Ico (0 : ℝ) T' ⊆ Set.Ioo (t0 - r) (t0 + r)) :
    (∀ tau ∈ Set.Icc (0 : ℝ) T', ∀ k : LatticeVec d,
        S3RegX (Nat.floor Pp.m) (fun ζ : X d =>
          ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ) : ℝ) : ℂ)
            * momentOf (picardLimitZero ε W f0 t0 (f_in 0)) (windowClamp t0 r tau) 0 k
                (xToEuclidean ζ)))
      ∧ (∀ tau ∈ Set.Icc (0 : ℝ) T', ∀ k : LatticeVec d,
          ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m), Integrable
            (fun ξ : EuclideanSpace ℝ (Fin d) =>
              (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k ξ
                  * ‖momentOf (picardLimitZero ε W f0 t0 (f_in 0)) (windowClamp t0 r tau) α k ξ‖)
                ^ 2) volume)
      ∧ (∀ tau ∈ Set.Icc (0 : ℝ) T', ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
          weightedCoeffSq (sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s)
              (mixedCoeffUncurry (momentOf (picardLimitZero ε W f0 t0 (f_in 0))
                (windowClamp t0 r tau) α)) ≠ ⊤)
      ∧ (∀ tau ∈ Set.Ico (0 : ℝ) T',
          momentOf (picardLimitZero ε W f0 t0 (f_in 0)) (windowClamp t0 r tau)
            = momentOf (picardLimitZero ε W f0 t0 (f_in 0)) tau) := by
  have hr : (0 : ℝ) ≤ r := P.hbase.hr
  refine ⟨fun tau htau k => ?_, fun tau htau k α hα => ?_, fun tau htau α hα => ?_,
    fun tau htau => ?_⟩
  · exact S3RegX_gevrey_picardLimit P GD (windowClamp_mem hr tau) htau.1 k
  · exact integrable_gevrey_picardLimit P GD (windowClamp_mem hr tau) htau.1 k hα
  · exact weightedCoeffSq_gevrey_picardLimit_ne_top P GD (windowClamp_mem hr tau) htau.1 hα
  · rw [windowClamp_eq_self (Set.Ioo_subset_Icc_self (hcover htau))]

end Fields

end

end Limit

end LandauDamping
