import LandauDamping.Limit.Existence.Gevrey.WeightedAbstract
import LandauDamping.Limit.Existence.HiPicard
import LandauDamping.Limit.DatumRadiusCore

/-!
# R11 Part A — the datum class is a theorem, not a hypothesis

`Limit.InitialClassAt P lam' f_in` (`Limit/Admissible.lean`) is P13 H27–H31 at a **parameter**
radius. This file constructs it, at any radius strictly below `λ₁`, from the two bundles the
public headline already carries: `Limit.MomentData` and `Limit.GevData`.

## Why a radius strictly below `λ₁` is exactly what is needed, and what it costs

The three analytic fields of the class measure the datum against the Sobolev–Gevrey weight

    Ψ_{σ+b+5, lam', s}(k,ξ) = ⟨k,ξ⟩^{σ+b+5} · e^{lam'·⟨k,ξ⟩^{s}} ,

while `Limit.GevData.hingev` supplies the bare Gevrey envelope
`e^{λ₁⟨k,ξ⟩^{s}}·‖f̂^in_α(k,ξ)‖ ≤ G_in` at the **full** radius `λ₁`. At `lam' = λ₁` the two
exponentials cancel exactly and what is left is the bare polynomial `⟨k,ξ⟩^{σ+b+5}`, which is
unbounded — this is precisely why P13 H27–H31 could not be derived and had to be assumed, and
why `DEC-R10-fielddamping-sibling-not-headline` carried it as a licence.

At any `lam' < λ₁` the surplus `λ₁ − lam' > 0` is spent as
`⟨k,ξ⟩^{p}e^{−δ⟨k,ξ⟩^{s}} ≤ (p/s/δ)^{p/s}e^{−p/s}`
(`AnalysisBase.Analysis.rpow_mul_exp_neg_rpow_le`), half of it absorbing the polynomial and half
surviving as stretched-exponential decay — which is what makes the `L²` and `S3` clauses free as
well. That is `Limit/Existence/Gevrey/WeightedAbstract.lean`, and this file is its datum reading.

This is `main_theorem_repairs_handoff.md` R2's rule — *"polynomial weights such as `⟨k,η⟩^{σ+b+5}`
must be paid for by a strict loss of radius at the same exponent `s`"* — applied to the last
object in the tree that had not paid it.

## The radius, and the chain it sits in

`Limit.datumRadius P := Limit.gevUpgradeRadius P 0 = (3λ₁ + λ†(0))/4` (GATE R branch (R-a)), so

    λ₁  >  datumRadius P  >  gevWindowRadius P  >  λ†(0)  ≥  λ†(t)     (t ≥ 0) ,

with strict inequality at every link: the datum sits above the solution window, and the solution
window keeps its own room. Reusing `gevUpgradeRadius` rather than introducing a fourth radius is
deliberate — it inherits `Limit.gevUpgradeRadius_nonneg` and `Limit.gevUpgradeRadius_lt_lam1`.

## Interval and regime

No time variable and no `ε`: everything here is a statement about a single initial datum. Every
`d`, including `d = 0`, where the velocity fibre is a point and
`Limit.integrable_exp_neg_mixedBracket_rpow` is integrability of a constant over a point mass —
the estimate is `⟨k,ξ⟩ ≥ 1` and `σ + b + 5 ≥ 0`, both dimension-free.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, H27–H31 of `thm:P13-main`, now at the
reduced radius; `cleanLD.tex` `thm:MV` for the bundles that feed it.

## Main declarations

* `Limit.datumRadius`, `Limit.datumGap`, `Limit.datumFibreConst`
* `Limit.bddAbove_weighted_datum_fibre`, `Limit.integrable_weighted_datum_moment_sq`,
  `Limit.s3RegX_weighted_datum_fibre`
* `Limit.initialClass_of_momentGev`
* `Limit.initialClassAt_datumRadius_of_classes`
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## A2 — the radius surplus the estimates spend -/

/-- **The datum's radius surplus** `δ = λ₁ − lam'`: the whole content of this file is that a
*positive* `δ` buys the polynomial weight `⟨k,ξ⟩^{σ+b+5}` and still leaves
`e^{−(δ/2)⟨k,ξ⟩^{s}}` over. -/
def datumGap (P : LDParameters d) (lam' : ℝ) : ℝ := P.lam1 - lam'

theorem datumGap_pos {P : LDParameters d} {lam' : ℝ} (hhi : lam' < P.lam1) :
    0 < datumGap P lam' := by
  rw [datumGap]; linarith

/-- The surplus of `Limit.datumRadius` is a quarter of `λ₁ − λ†(0)`. -/
theorem datumGap_datumRadius (P : LDParameters d) :
    datumGap P (datumRadius P) = (P.lam1 - lam P 0) / 4 := by
  rw [datumGap, datumRadius_eq]; ring

/-- Half the surplus is what `Limit.gevGapAt` calls the gap at the pair `(lam', λ₁)`. -/
theorem gevGapAt_lam1 (P : LDParameters d) (lam' : ℝ) :
    gevGapAt lam' P.lam1 = datumGap P lam' / 2 := rfl

/-! ## The constant of the weighted datum fibre -/

/-- **The datum's weighted-fibre constant**, `G_in · (p/s/δ')^{p/s}e^{−p/s}` at
`p = σ+b+5`, `δ' = δ/2 = (λ₁ − lam')/2`. It is independent of the mode `k` and of the velocity
frequency, which is strictly more than P13 H31's per-mode `BddAbove` asks. -/
def datumFibreConst (P : LDParameters d) (lam' Gin : ℝ) : ℝ :=
  Gin * polyGevAbsorbConst (P.sigma + P.b + 5) (datumGap P lam' / 2) P.s

theorem datumFibreConst_eq (P : LDParameters d) (lam' Gin : ℝ) :
    datumFibreConst P lam' Gin
      = gevWeightedMomentConstAt (P.sigma + P.b + 5) lam' P.lam1 P.s Gin := rfl

theorem datumFibreConst_nonneg {P : LDParameters d} {lam' Gin : ℝ} (hhi : lam' ≤ P.lam1)
    (hG : 0 ≤ Gin) : 0 ≤ datumFibreConst P lam' Gin := by
  rw [datumFibreConst_eq]
  exact gevWeightedMomentConstAt_nonneg (zero_le_weight_order P) hhi (s_pos P).le hG

/-! ## A6 — P13 H31 at the reduced radius -/

/-- **The weighted datum fibre is bounded by a constant independent of the mode** — the pointwise
form of R11 item A6.

    ⟨k,ξ⟩^{σ+b+5}·e^{lam'⟨k,ξ⟩^{s}}·‖f̂^in_0(k,ξ)‖ ≤ datumFibreConst P lam' G_in ,

for every `lam' < λ₁`, from `GevData.hgevin`'s envelope at `λ₁` alone.

Faithfulness: exact (P13 H31 at the reduced radius, mode-uniformly). -/
theorem weighted_datum_fibre_le {P : LDParameters d}
    {f_in : (Fin d → ℕ) → MixedCoeffField d d} {lam' Gin : ℝ} (hlo : 0 ≤ lam')
    (hhi : lam' < P.lam1) (hgev : GevBound P.lam1 P.s Gin (f_in 0)) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖f_in 0 k ξ‖
      ≤ datumFibreConst P lam' Gin := by
  rw [datumFibreConst_eq]
  exact weighted_le_gevWeightedMomentConstAt (zero_le_weight_order P) (s_pos P) hlo hhi hgev k ξ

/-- **R11 item A6 — P13 H31 (`InitialClassAt.hbddin`) at the reduced radius.**

Faithfulness: exact. -/
theorem bddAbove_weighted_datum_fibre {P : LDParameters d}
    {f_in : (Fin d → ℕ) → MixedCoeffField d d} {lam' Gin : ℝ} (hlo : 0 ≤ lam')
    (hhi : lam' < P.lam1) (hgev : GevBound P.lam1 P.s Gin (f_in 0)) (k : LatticeVec d) :
    BddAbove (Set.range fun ξ : EuclideanSpace ℝ (Fin d) =>
      sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖f_in 0 k ξ‖) := by
  refine ⟨datumFibreConst P lam' Gin, ?_⟩
  rintro y ⟨ξ, rfl⟩
  exact weighted_datum_fibre_le hlo hhi hgev k ξ

/-! ## A7 — P13 H29 at the reduced radius -/

/-- **R11 item A7 — P13 H29 (`InitialClassAt.hL2in`) at the reduced radius.**

The squared weighted moment is dominated by `C²·e^{−δ⟨k,ξ⟩^{s}}`, whose fibre integral is
`Limit.integrable_exp_neg_mixedBracket_rpow`. Continuity of the fibre — the only regularity used
— is `Limit.MomentData.hincontAll`.

Faithfulness: exact. -/
theorem integrable_weighted_datum_moment_sq {P : LDParameters d}
    {f_in : (Fin d → ℕ) → MixedCoeffField d d} {lam' Gin : ℝ} (hlo : 0 ≤ lam')
    (hhi : lam' < P.lam1) {α : Fin d → ℕ} (hgev : GevBound P.lam1 P.s Gin (f_in α))
    (k : LatticeVec d) (hcont : Continuous (f_in α k)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖f_in α k ξ‖) ^ 2) volume :=
  integrable_weighted_sq_of_gevBound (zero_le_weight_order P) (s_pos P) hlo hhi k hcont hgev

/-! ## A8 — P13 H28 at the reduced radius -/

/-- **R11 item A8 — P13 H28 (`InitialClassAt.hregin`) at the reduced radius.**

`Limit.S3RegX_gevrey_of_gevBound_abstract` at the **constant-in-time** field `fun _ => f_in 0`,
whose velocity moments are the datum's own family
(`Limit.momentOf_const_of_isVelocityMomentFamily`) — which is what turns `GevData.hingev` into the
abstract lemma's envelope slot.

Faithfulness: exact. -/
theorem s3RegX_weighted_datum_fibre {P : LDParameters d}
    {f_in : (Fin d → ℕ) → MixedCoeffField d d} {lam' Gin : ℝ} (hlo : 0 ≤ lam')
    (hhi : lam' < P.lam1) (hvel : IsVelocityMomentFamily f_in)
    (hsm : ∀ k : LatticeVec d, ContDiff ℝ ∞ fun ζ : X d => f_in 0 k (xToEuclidean ζ))
    (hgev : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), GevBound P.lam1 P.s Gin (f_in α))
    (k : LatticeVec d) :
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
        * f_in 0 k (xToEuclidean ζ)) := by
  have hp1 : P.s ≤ 1 := le_trans P.hs.le P.hsstar
  have hmom : ∀ β : Fin d → ℕ, momentOf (fun _ : ℝ => f_in 0) 0 β = f_in β :=
    fun β => momentOf_const_of_isVelocityMomentFamily hvel 0 β
  have habs := S3RegX_gevrey_of_gevBound_abstract
    (r := P.sigma + P.b + 5) (mu := lam') (lamBig := P.lam1) (p := P.s) (Ghat := Gin)
    (C := fun _ : ℝ => f_in 0) (t := 0) (q := Nat.floor P.m)
    (zero_le_weight_order P) (s_pos P) hp1 hlo hhi k (hsm k)
    (fun α hα => by rw [hmom α]; exact hgev α hα)
  rwa [hmom 0] at habs

/-! ## A9 — the deliverable: the datum class from the headline's own bundles -/

/-- **R11 item A9 — `Limit.InitialClassAt` from `Limit.MomentData` and `Limit.GevData` alone.**

This is the theorem that turns P13 H27–H31 from a hypothesis of the public headline into a
consequence of what the headline already carries, and with it it discharges the licence
`DEC-R10-fielddamping-sibling-not-headline` records.

Field by field: `hvelin` is `MD.hinvel`; `hsmin` is `MD.hinsm`; `hbddin` is A6 at `GD.hgevin`;
`hL2in` is A7 at `GD.hingev` with `MD.hincontAll` for continuity; `hregin` is A8 at
`MD.hinvel`, `MD.hinsm` and `GD.hingev`. **Nothing else is used**, and in particular no
`EquilibriumClass` and no `ε`.

Interval and regime: every radius `lam'` with `λ†(0) ≤ lam' < λ₁`. The upper bound is strict and
is where the whole estimate lives; the lower bound is the class's own admissible-window field and
is what lets the density estimates read `λ†(t) ≤ lam'` at every `t ≥ 0`.

Faithfulness: exact. -/
theorem initialClass_of_momentGev {P : LDParameters d} {q0 Gf0 Gin : ℝ} {Sf0 Sin : ℕ → ℝ}
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} {lam' : ℝ}
    (hlo : lam P 0 ≤ lam') (hhi : lam' < P.lam1)
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in) :
    InitialClassAt P lam' f_in where
  hlamlo := hlo
  hlamhi := hhi.le
  hvelin := MD.hinvel
  hregin := s3RegX_weighted_datum_fibre (le_trans (lam_pos P 0).le hlo) hhi MD.hinvel MD.hinsm
    GD.hingev
  hL2in := fun k α hα =>
    integrable_weighted_datum_moment_sq (le_trans (lam_pos P 0).le hlo) hhi
      (GD.hingev α hα) k (MD.hincontAll α k)
  hbddin := bddAbove_weighted_datum_fibre (le_trans (lam_pos P 0).le hlo) hhi GD.hgevin
  hsmin := MD.hinsm

/-! ## A15 — the packaging Part C uses -/

/-- **R11 item A15 — the datum class at `Limit.datumRadius`**, the instance the public assembly
feeds to the field-damping route. The two arithmetic side conditions are `A1`'s
`lam_zero_lt_datumRadius` and `datumRadius_lt_lam1`.

Faithfulness: exact. -/
theorem initialClassAt_datumRadius_of_classes {P : LDParameters d} {q0 Gf0 Gin : ℝ}
    {Sf0 Sin : ℕ → ℝ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    (MD : MomentData d q0 Sf0 Sin f0 f_in) (GD : GevData d P Gf0 Gin f0 f_in) :
    InitialClassAt P (datumRadius P) f_in :=
  initialClass_of_momentGev (lam_zero_lt_datumRadius P).le (datumRadius_lt_lam1 P) MD GD

end

end Limit

end LandauDamping
