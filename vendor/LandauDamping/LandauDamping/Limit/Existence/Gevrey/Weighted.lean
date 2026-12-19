import LandauDamping.Limit.Existence.Gevrey.Closure
import LandauDamping.Gevrey.Radius
import LandauDamping.Base.GevreySymbol.MomentSum
import LandauDamping.Limit.PolyGevAbsorb

/-!
# P20b Layer G4a — the Sobolev–Gevrey weight is beaten by the constructed limit's envelope

Blueprint item 52 and the constants it needs. `Gevrey/Closure.lean` (item 50) gives the constructed
limit's velocity moments a Gevrey envelope at every radius `λ' < λ₁`; this file spends that envelope
against the **Sobolev–Gevrey weight** `Ψ_{σ+1, λ†(τ), s}` that `GlobalData13.hreg`/`hL2`/`hfinA` are
stated at, and leaves a stretched-exponential margin. `Gevrey/Fields.lean` spends that margin three
times over, once per field.

## The mechanism, in one line

    Ψ_{σ+1,λ†(τ),s}(k,η)·‖a_α(t,k,η)‖ ≤ C·e^{−((λ₁ − λ†(τ))/2)·⟨k,η⟩^{s}} ,

i.e. **the weight is strictly beaten by the envelope**. Item 52 is that inequality after a Leibniz
step, at every coordinate multi-derivative of order at most `⌊Pp.m⌋`.

## The radius hand-off from Layer G3, and the one correction it needed

Item 50 is proved at **every** `0 ≤ λ' < λ₁`. `Gevrey/Closure.lean`'s module docstring predicted
that Layer G4 should instantiate it at the **midpoint** `λ' = (λ₁ + λ†(τ))/2`, for which the
surviving gap `λ' − λ†(τ)` is exactly item 52's stated decay rate `(λ₁ − λ†(τ))/2`.

**That prediction is off by one absorption, and this file corrects it.** The weight is not the bare
exponential `e^{λ†(τ)⟨k,η⟩^{s}}` but that times the **Sobolev factor** `⟨k,η⟩^{σ+1}`, and
`σ > b + d + 10` is large. At the midpoint the whole surplus `λ' − λ†(τ)` is already committed to
item 52's stated conclusion, so there is nothing left to pay for `⟨k,η⟩^{σ+1}` and the estimate
fails. The fix costs nothing, because the radius was quantified rather than chosen: instantiate at
the **three-quarter point**

    λ' := gevUpgradeRadius Pp τ = (3λ₁ + λ†(τ))/4 ,

whose surplus over `λ†(τ)` is `3(λ₁ − λ†(τ))/4`, i.e. **one and a half times** the stated decay rate
`δ = (λ₁ − λ†(τ))/2`. The extra half, `δ/2`, is exactly what absorbs the Sobolev factor through
`Analysis.rpow_mul_exp_neg_rpow_le`. **Item 52's conclusion is unchanged from the blueprint's literal
statement** — only the internal radius moved, and it moved inside a range item 50 already covers.
Register entry `DEC-P20b-gevrey-gradient-radius` records this as the confirmation its trigger asked
for.

**The envelope's exponent and the weight's are the same `Pp.s`**, so no exponent comparison is
spent here at all — the whole estimate is a **radius** gap (`Limit.gevUpgradeGap`). The two
exponent facts that remain are `LandauDamping.s_pos` and `LandauDamping.s_le_one` (the latter so
the weight's all-order derivative bound applies), together with `0 < λ†(τ) < λ₁` at `0 ≤ τ`
(`LandauDamping.lam_pos`, `LandauDamping.lam_lt_lam1`).

## Two times, not one

The statements carry a **field time** `t` (constrained to the Picard window `[t0 − r, t0 + r]`,
which is what item 50 needs) and a **radius time** `τ` (constrained only by `0 ≤ τ`, which is what
`lam_lt_lam1` needs). The blueprint states them at the diagonal `t = τ`; that is the special case,
and the generalization is what item 56 consumes, because under GATE P20b-F's branch (F-i) the field
is read at the **clamped** time `windowClamp t0 r τ` while the weight is read at `τ` itself. No
hypothesis is added by the split: the blueprint's single `τ` had to satisfy both constraints.

## Interval and regime

Every `d`; the graded Picard setup's window `[t0 − r, t0 + r]` about an arbitrary base time `t0` for
the field time; `[0, ∞)` for the radius time; the truncated multi-index range
`multiIndexLeDeg d ⌊Pp.m⌋`; the Gevrey exponent of both the envelope and the weight is `Pp.s`,
which `LDParameters` pins to `(1/3, 1]`; the Sobolev order is `Pp.sigma + 1`, matching
`GlobalData13.hreg` exactly.

## Source

`IntakeTex/P13_density_bootstrap_improvement_pedantic.tex`, hypotheses H34/H35/H36 of
`thm:P13-main`, as transcribed in `LandauDamping/Gevrey/GlobalClosure/Data.lean` — this file is the
single estimate all
three of them are read off in `Gevrey/Fields.lean`;
`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile`, for the family they
are asserted of.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The two radii of the upgrade -/

/-- **The decay rate item 52 delivers**, `δ(τ) = (λ₁ − λ†(τ))/2` — the blueprint's literal
constant, and the half of the radius gap that survives to the conclusion. -/
def gevUpgradeGap (Pp : LDParameters d) (tau : ℝ) : ℝ := (Pp.lam1 - lam Pp tau) / 2

/-- **The internal radius item 50 is instantiated at**, `λ'(τ) = (3λ₁ + λ†(τ))/4`.

Its surplus over the weight's own radius is `λ'(τ) − λ†(τ) = 3δ(τ)/2`: one `δ(τ)` for the
conclusion and a spare `δ(τ)/2` to absorb the Sobolev factor `⟨k,η⟩^{σ+1}`. See the module
docstring for why the midpoint `(λ₁ + λ†(τ))/2` predicted by Layer G3 is one absorption short. -/
def gevUpgradeRadius (Pp : LDParameters d) (tau : ℝ) : ℝ := (3 * Pp.lam1 + lam Pp tau) / 4

theorem gevUpgradeGap_pos {Pp : LDParameters d} {tau : ℝ} (htau : 0 ≤ tau) :
    0 < gevUpgradeGap Pp tau := by
  have h := lam_lt_lam1 Pp htau
  rw [gevUpgradeGap]
  linarith

theorem gevUpgradeRadius_nonneg (Pp : LDParameters d) (tau : ℝ) :
    0 ≤ gevUpgradeRadius Pp tau := by
  have h1 : (0 : ℝ) < lam Pp tau := lam_pos Pp tau
  have h2 : (0 : ℝ) < Pp.lamInf := lamInf_pos Pp
  have h3 : Pp.lamInf < Pp.lam1 := Pp.hlaminf1
  rw [gevUpgradeRadius]
  linarith

theorem gevUpgradeRadius_lt_lam1 {Pp : LDParameters d} {tau : ℝ} (htau : 0 ≤ tau) :
    gevUpgradeRadius Pp tau < Pp.lam1 := by
  have h := lam_lt_lam1 Pp htau
  rw [gevUpgradeRadius]
  linarith

/-- The bookkeeping identity the whole absorption runs on:
`λ'(τ) − δ(τ) − λ†(τ) = δ(τ)/2`. -/
theorem gevUpgradeRadius_sub_gap (Pp : LDParameters d) (tau : ℝ) :
    gevUpgradeRadius Pp tau - gevUpgradeGap Pp tau - lam Pp tau = gevUpgradeGap Pp tau / 2 := by
  rw [gevUpgradeRadius, gevUpgradeGap]
  ring

/-- **Item 50's Gevrey constant at the working radius**, at order `α` and elapsed time
`telapsed = |t − t0|`:

    G_α = G_in + |t − t0|·C_gev(λ'(τ), T, α) .

An absolute-horizon constant times the elapsed time, plus the datum's own envelope — the affine
shape of `Gevrey/Closure.lean`, read at `λ' = gevUpgradeRadius Pp τ`. -/
def gevLimitMomentConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (Pp : LDParameters d)
    (T C_W S0 Gf0 Gin telapsed tau : ℝ) (Sh : ℕ → ℝ) (α : Fin d → ℕ) : ℝ :=
  Gin + telapsed * gevRhsConst d hε (gevUpgradeRadius Pp tau) Pp.s T C_W S0
    (gevGradConst Pp.s Pp.lam1 (gevUpgradeRadius Pp tau) (∑ i, α i) Gf0) Sh α

theorem gevLimitMomentConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {Pp : LDParameters d}
    {T C_W S0 Gf0 Gin telapsed tau : ℝ} (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0)
    (hGf0 : 0 ≤ Gf0) (hGin : 0 ≤ Gin) (helapsed : 0 ≤ telapsed) (htau : 0 ≤ tau)
    {Sh : ℕ → ℝ} (hSh : ∀ n, 0 ≤ Sh n) (α : Fin d → ℕ) :
    0 ≤ gevLimitMomentConst d hε Pp T C_W S0 Gf0 Gin telapsed tau Sh α := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hlt : gevUpgradeRadius Pp tau < Pp.lam1 := gevUpgradeRadius_lt_lam1 htau
  have hG : (0 : ℝ) ≤ gevGradConst Pp.s Pp.lam1 (gevUpgradeRadius Pp tau) (∑ i, α i) Gf0 :=
    gevGradConst_nonneg hs0 hlt hGf0 _
  have hrhs : (0 : ℝ) ≤ gevRhsConst d hε (gevUpgradeRadius Pp tau) Pp.s T C_W S0
      (gevGradConst Pp.s Pp.lam1 (gevUpgradeRadius Pp tau) (∑ i, α i) Gf0) Sh α :=
    gevRhsConst_nonneg d hε hT hCW hS0 hG hSh α
  rw [gevLimitMomentConst]
  have := mul_nonneg helapsed hrhs
  linarith

/-- **The constant of the pointwise weighted-moment bound** (the workhorse of this file):
item 50's constant at order `α`, times the polynomial absorption at rate `δ(τ)/2`. -/
def gevWeightedMomentConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (Pp : LDParameters d)
    (T C_W S0 Gf0 Gin telapsed tau : ℝ) (Sh : ℕ → ℝ) (α : Fin d → ℕ) : ℝ :=
  gevLimitMomentConst d hε Pp T C_W S0 Gf0 Gin telapsed tau Sh α
    * polyGevAbsorbConst (Pp.sigma + 1) (gevUpgradeGap Pp tau / 2) Pp.s

theorem gevWeightedMomentConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {Pp : LDParameters d}
    {T C_W S0 Gf0 Gin telapsed tau : ℝ} (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0)
    (hGf0 : 0 ≤ Gf0) (hGin : 0 ≤ Gin) (helapsed : 0 ≤ telapsed) (htau : 0 ≤ tau)
    {Sh : ℕ → ℝ} (hSh : ∀ n, 0 ≤ Sh n) (α : Fin d → ℕ) :
    0 ≤ gevWeightedMomentConst d hε Pp T C_W S0 Gf0 Gin telapsed tau Sh α := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hsig : (0 : ℝ) ≤ Pp.sigma + 1 := by
    have h1 := Pp.hsigma
    have h2 := Pp.hb
    have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hgap : (0 : ℝ) ≤ gevUpgradeGap Pp tau / 2 := by
    have := gevUpgradeGap_pos (Pp := Pp) htau
    linarith
  rw [gevWeightedMomentConst]
  exact mul_nonneg
    (gevLimitMomentConst_nonneg d hε hT hCW hS0 hGf0 hGin helapsed htau hSh α)
    (polyGevAbsorbConst_nonneg hsig hgap hs0.le)

/-- **Item 52's constant `C_w`.** The Leibniz constant of the landed
`FieldTrace.norm_iteratedCoordDerivX_weightMul_le` — `(#Iic) · 2^q · symbolDerivConst q` — against
the full truncated sum of the pointwise weighted-moment constants. Uniform in the mode `k` and in
the fibre point, which is the shape `GlobalData13`'s three fields need. -/
def gevWeightedDerivConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (Pp : LDParameters d)
    (T C_W S0 Gf0 Gin telapsed tau : ℝ) (Sh : ℕ → ℝ) : ℝ :=
  ((iicCard d (Nat.floor Pp.m) : ℝ) * 2 ^ (Nat.floor Pp.m)
      * symbolDerivConst (Nat.floor Pp.m) (lam Pp tau) Pp.s (Pp.sigma + 1))
    * ∑ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
        gevWeightedMomentConst d hε Pp T C_W S0 Gf0 Gin telapsed tau Sh α

theorem gevWeightedDerivConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {Pp : LDParameters d}
    {T C_W S0 Gf0 Gin telapsed tau : ℝ} (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0)
    (hGf0 : 0 ≤ Gf0) (hGin : 0 ≤ Gin) (helapsed : 0 ≤ telapsed) (htau : 0 ≤ tau)
    {Sh : ℕ → ℝ} (hSh : ∀ n, 0 ≤ Sh n) :
    0 ≤ gevWeightedDerivConst d hε Pp T C_W S0 Gf0 Gin telapsed tau Sh := by
  have hlead : (0 : ℝ) ≤ (iicCard d (Nat.floor Pp.m) : ℝ) * 2 ^ (Nat.floor Pp.m)
      * symbolDerivConst (Nat.floor Pp.m) (lam Pp tau) Pp.s (Pp.sigma + 1) := by
    have h1 : (0 : ℝ) ≤ (iicCard d (Nat.floor Pp.m) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < symbolDerivConst (Nat.floor Pp.m) (lam Pp tau) Pp.s (Pp.sigma + 1) :=
      symbolDerivConst_pos _ _ _ _
    positivity
  have hsum : (0 : ℝ) ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
      gevWeightedMomentConst d hε Pp T C_W S0 Gf0 Gin telapsed tau Sh α :=
    Finset.sum_nonneg fun α _ =>
      gevWeightedMomentConst_nonneg d hε hT hCW hS0 hGf0 hGin helapsed htau hSh α
  rw [gevWeightedDerivConst]
  exact mul_nonneg hlead hsum

/-! ## The same two constants at a *hypothesized* Gevrey envelope

`GATE P20b-F` branch (F-iii) states items 52–55 at a field that is **not**
`Limit.picardLimitZero` — the glued global solution of `Limit/Existence/Glue.lean`, whose graded
Gevrey envelope is a hypothesis rather than a consequence of item 50. The two constants below are
the two above with item 50's `Limit.gevLimitMomentConst` replaced by a free `Ĝ`, uniform in the
multi-index; the two concrete constants are literally the abstract ones at
`Ĝ := gevLimitMomentConst … α`, which is why nothing downstream is proved twice. -/

/-- **The abstract weighted-moment constant**: a hypothesized Gevrey envelope `Ĝ` times the
polynomial absorption at rate `δ(τ)/2`, exactly as `Limit.gevWeightedMomentConst` spends item 50's
constant. -/
def gevAbsWeightedMomentConst (Pp : LDParameters d) (tau Ghat : ℝ) : ℝ :=
  Ghat * polyGevAbsorbConst (Pp.sigma + 1) (gevUpgradeGap Pp tau / 2) Pp.s

theorem gevAbsWeightedMomentConst_nonneg {Pp : LDParameters d} {tau Ghat : ℝ} (htau : 0 ≤ tau)
    (hG : 0 ≤ Ghat) : 0 ≤ gevAbsWeightedMomentConst Pp tau Ghat := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hsig : (0 : ℝ) ≤ Pp.sigma + 1 := by
    have h1 := Pp.hsigma
    have h2 := Pp.hb
    have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hgap : (0 : ℝ) ≤ gevUpgradeGap Pp tau / 2 := by
    have := gevUpgradeGap_pos (Pp := Pp) htau
    linarith
  rw [gevAbsWeightedMomentConst]
  exact mul_nonneg hG (polyGevAbsorbConst_nonneg hsig hgap hs0.le)

/-- **The abstract item-52 constant.** The same Leibniz lead constant as
`Limit.gevWeightedDerivConst`, against the truncated sum of a *uniform* weighted-moment constant —
so the sum collapses to `#{|α| ≤ ⌊Pp.m⌋}` times it. -/
def gevAbsWeightedDerivConst (Pp : LDParameters d) (tau Ghat : ℝ) : ℝ :=
  ((iicCard d (Nat.floor Pp.m) : ℝ) * 2 ^ (Nat.floor Pp.m)
      * symbolDerivConst (Nat.floor Pp.m) (lam Pp tau) Pp.s (Pp.sigma + 1))
    * (((multiIndexLeDeg d (Nat.floor Pp.m)).card : ℝ) * gevAbsWeightedMomentConst Pp tau Ghat)

theorem gevAbsWeightedDerivConst_nonneg {Pp : LDParameters d} {tau Ghat : ℝ} (htau : 0 ≤ tau)
    (hG : 0 ≤ Ghat) : 0 ≤ gevAbsWeightedDerivConst Pp tau Ghat := by
  have hlead : (0 : ℝ) ≤ (iicCard d (Nat.floor Pp.m) : ℝ) * 2 ^ (Nat.floor Pp.m)
      * symbolDerivConst (Nat.floor Pp.m) (lam Pp tau) Pp.s (Pp.sigma + 1) := by
    have h1 : (0 : ℝ) ≤ (iicCard d (Nat.floor Pp.m) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < symbolDerivConst (Nat.floor Pp.m) (lam Pp tau) Pp.s (Pp.sigma + 1) :=
      symbolDerivConst_pos _ _ _ _
    positivity
  have hcard : (0 : ℝ) ≤ ((multiIndexLeDeg d (Nat.floor Pp.m)).card : ℝ) := Nat.cast_nonneg _
  rw [gevAbsWeightedDerivConst]
  exact mul_nonneg hlead (mul_nonneg hcard (gevAbsWeightedMomentConst_nonneg htau hG))

section Pointwise

variable {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} {Pp : LDParameters d} {Gf0 Gin : ℝ}

/-! ## The pointwise weighted-moment bound -/

/-- **The workhorse: the Sobolev–Gevrey weight is beaten by item 50's envelope, with a
stretched-exponential margin.**

    Ψ_{σ+1,λ†(τ),s}(k,η)·‖a_α(t,k,η)‖ ≤ C_α·e^{−δ(τ)⟨k,η⟩^{s}} ,   δ(τ) = (λ₁ − λ†(τ))/2 .

Item 50 at the working radius `λ'(τ)` bounds `‖a_α‖` by `G_α e^{−λ'(τ)⟨k,η⟩^{s}}`; the weight
contributes `⟨k,η⟩^{σ+1} e^{λ†(τ)⟨k,η⟩^{s}}`, and the two exponentials combine *at the same
exponent* into `−(λ'(τ) − λ†(τ))⟨k,η⟩^{s}` — **a pure radius gap; no exponent is traded**. Of that,
`δ(τ)` goes to the conclusion and `δ(τ)/2` absorbs `⟨k,η⟩^{σ+1}` through
`Analysis.rpow_mul_exp_neg_rpow_le`.

⚠ **Stated at a free field carrying the envelope as a hypothesis**, with the constructed-limit form
below as its corollary. That is `run_acceleration.md` §1.1's ordering lesson applied late: branch
(F-iii) of GATE P20b-F needs exactly this estimate at the *glued* field, and the abstraction is what
keeps it from being a second copy of the proof.

Faithfulness: exact (helper; item 52's `α`-wise content). -/
theorem weighted_gevBound_le {Ghat : ℝ} {b : MixedCoeffField d d}
    {tau : ℝ} (htau : 0 ≤ tau)
    (hgev : GevBound (gevUpgradeRadius Pp tau) Pp.s Ghat b)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k η * ‖b k η‖
      ≤ gevAbsWeightedMomentConst Pp tau Ghat
          * Real.exp (-(gevUpgradeGap Pp tau * mixedBracket k η ^ Pp.s)) := by
  set B : ℝ := mixedBracket k η ^ Pp.s with hBdef
  set gap : ℝ := gevUpgradeGap Pp tau with hgapdef
  set lam' : ℝ := gevUpgradeRadius Pp tau with hlamdef
  set G : ℝ := Ghat with hGdef
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hsig : (0 : ℝ) ≤ Pp.sigma + 1 := by
    have h1 := Pp.hsigma
    have h2 := Pp.hb
    have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hgap0 : (0 : ℝ) < gap := gevUpgradeGap_pos (Pp := Pp) htau
  have hlam0 : (0 : ℝ) < lam Pp tau := lam_pos Pp tau
  have hB0 : (0 : ℝ) ≤ B := Real.rpow_nonneg (mixedBracket_nonneg k η) _
  have hG0 : (0 : ℝ) ≤ G := hgev.nonneg
  -- the hypothesized Gevrey envelope at the working radius, rearranged
  have h50' : Real.exp (lam' * B) * ‖b k η‖ ≤ G := hgev k η
  have hnorm : ‖b k η‖ ≤ G * Real.exp (-(lam' * B)) := by
    have hpos : (0 : ℝ) < Real.exp (lam' * B) := Real.exp_pos _
    rw [← le_div_iff₀' hpos] at h50'
    refine h50'.trans (le_of_eq ?_)
    rw [Real.exp_neg]
    field_simp
  -- the weight, unfolded
  have hw : sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k η
      = mixedBracket k η ^ (Pp.sigma + 1) * Real.exp (lam Pp tau * mixedBracket k η ^ Pp.s) := rfl
  -- the Gevrey exponent of the weight is below the envelope's
  -- at equal exponents this comparison is an identity: the estimate is a pure **radius** gap
  have hcmp : mixedBracket k η ^ Pp.s ≤ B := le_rfl
  have hexp : Real.exp (lam Pp tau * mixedBracket k η ^ Pp.s) ≤ Real.exp (lam Pp tau * B) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hcmp hlam0.le)
  -- the Sobolev factor is absorbed by the spare half of the radius surplus
  have habs : mixedBracket k η ^ (Pp.sigma + 1) * Real.exp (-(gap / 2 * B))
      ≤ polyGevAbsorbConst (Pp.sigma + 1) (gap / 2) Pp.s := by
    have h := Analysis.rpow_mul_exp_neg_rpow_le (p := Pp.sigma + 1) (lam := gap / 2) (s := Pp.s)
      (u := mixedBracket k η) hsig (by linarith) hs0 (mixedBracket_nonneg k η)
    rw [polyGevAbsorbConst]
    exact h
  -- the exponent bookkeeping: `λ' = λ†(τ) + gap + gap/2`
  have hsplit : lam' - gap - lam Pp tau = gap / 2 := gevUpgradeRadius_sub_gap Pp tau
  have hexpid : Real.exp (lam Pp tau * B) * Real.exp (-(lam' * B))
      = Real.exp (-(gap / 2 * B)) * Real.exp (-(gap * B)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    nlinarith [hsplit]
  have hwt0 : (0 : ℝ) ≤ mixedBracket k η ^ (Pp.sigma + 1) :=
    Real.rpow_nonneg (mixedBracket_nonneg k η) _
  have hK0 : (0 : ℝ) ≤ polyGevAbsorbConst (Pp.sigma + 1) (gap / 2) Pp.s :=
    polyGevAbsorbConst_nonneg hsig (by linarith) hs0.le
  rw [gevAbsWeightedMomentConst, hw]
  calc mixedBracket k η ^ (Pp.sigma + 1) * Real.exp (lam Pp tau * mixedBracket k η ^ Pp.s)
        * ‖b k η‖
      ≤ mixedBracket k η ^ (Pp.sigma + 1) * Real.exp (lam Pp tau * B)
          * (G * Real.exp (-(lam' * B))) := by
        have h1 : mixedBracket k η ^ (Pp.sigma + 1)
            * Real.exp (lam Pp tau * mixedBracket k η ^ Pp.s)
            ≤ mixedBracket k η ^ (Pp.sigma + 1) * Real.exp (lam Pp tau * B) :=
          mul_le_mul_of_nonneg_left hexp hwt0
        have h2 : (0 : ℝ) ≤ mixedBracket k η ^ (Pp.sigma + 1)
            * Real.exp (lam Pp tau * mixedBracket k η ^ Pp.s) := by positivity
        exact mul_le_mul h1 hnorm (norm_nonneg _) (by positivity)
    _ = G * (mixedBracket k η ^ (Pp.sigma + 1) * Real.exp (-(gap / 2 * B)))
          * Real.exp (-(gap * B)) := by
        rw [show mixedBracket k η ^ (Pp.sigma + 1) * Real.exp (lam Pp tau * B)
              * (G * Real.exp (-(lam' * B)))
            = G * mixedBracket k η ^ (Pp.sigma + 1)
                * (Real.exp (lam Pp tau * B) * Real.exp (-(lam' * B))) from by ring,
          hexpid]
        ring
    _ ≤ G * polyGevAbsorbConst (Pp.sigma + 1) (gap / 2) Pp.s * Real.exp (-(gap * B)) := by
        have := mul_le_mul_of_nonneg_left habs hG0
        exact mul_le_mul_of_nonneg_right this (Real.exp_pos _).le

/-- **The workhorse at the constructed limit** — `Limit.weighted_gevBound_le` with item 50
supplying the Gevrey envelope at the working radius `λ'(τ) = gevUpgradeRadius Pp τ`. The concrete
constant `Limit.gevWeightedMomentConst` is by definition the abstract one at
`Ĝ := Limit.gevLimitMomentConst … α`.

Faithfulness: exact (helper; item 52's `α`-wise content). -/
theorem weighted_momentOf_picardLimitZero_le
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (GD : GevData d Pp Gf0 Gin f0 f_in)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) {tau : ℝ} (htau : 0 ≤ tau)
    {α : Fin d → ℕ} (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k η
        * ‖momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t α k η‖
      ≤ gevWeightedMomentConst d P.hbase.hε Pp T C_W S0 Gf0 Gin |t - t0| tau P.budget α
          * Real.exp (-(gevUpgradeGap Pp tau * mixedBracket k η ^ Pp.s)) :=
  weighted_gevBound_le (Pp := Pp)
    (Ghat := gevLimitMomentConst d P.hbase.hε Pp T C_W S0 Gf0 Gin |t - t0| tau P.budget α)
    htau
    (gevBound_momentOf_picardLimitZero P GD (gevUpgradeRadius_nonneg Pp tau)
      (gevUpgradeRadius_lt_lam1 htau) ht hα) k η

/-! ## Item 52 — the weighted fibre's coordinate derivatives decay -/

/-- **Blueprint item 52 — the single step that turns Part B's Gevrey envelope into `S3RegX`'s
decay conjuncts.**

    ‖∂_η^β(Ψ_{σ+1,λ†(τ),s}(k,·)·f̂(t,k,·))(ζ)‖ ≤ C_w·e^{−δ(τ)⟨k,ζ⟩^{s}} ,

for every `β` of total order `≤ ⌊Pp.m⌋`, every mode `k` and every fibre point, with `C_w`
independent of both.

The landed `FieldTrace.norm_iteratedCoordDerivX_weightMul_le` does the Leibniz step: it consumes
the naming predicate `IsVelocityMomentFamily` (free at `momentOf`, by
`Limit.isVelocityMomentFamily_momentOf`) and item 32's smoothness of the fibre, and returns a
`β`-independent constant times the **full truncated moment sum**
`∑_{|α| ≤ ⌊Pp.m⌋} Ψ·‖a_α‖`. Each summand is then `weighted_momentOf_picardLimitZero_le`.

⚠ **Two times.** The field is read at `t` (constrained to the Picard window, for item 50) and the
weight's radius at `τ` (constrained by `0 ≤ τ`, for `lam_lt_lam1`). The blueprint states the
diagonal case `t = τ`; the split is what GATE P20b-F's clamped field needs, and adds no
hypothesis.

Faithfulness: exact (a conservative two-time generalization of the blueprint's statement; its
constant and decay rate are the stated ones). -/
theorem pointwise_weighted_moment_le
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (GD : GevData d Pp Gf0 Gin f0 f_in)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) {tau : ℝ} (htau : 0 ≤ tau)
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d (Nat.floor Pp.m))
    (k : LatticeVec d) (ζ : X d) :
    ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean z) : ℝ) : ℂ)
          * picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean z)) ζ‖
      ≤ gevWeightedDerivConst d P.hbase.hε Pp T C_W S0 Gf0 Gin |t - t0| tau P.budget
          * Real.exp (-(gevUpgradeGap Pp tau * mixedBracket k (xToEuclidean ζ) ^ Pp.s)) := by
  set q : ℕ := Nat.floor Pp.m with hqdef
  set a : ℝ → (Fin d → ℕ) → MixedCoeffField d d :=
    momentOf (picardLimitZero ε W f0 t0 (f_in 0)) with hadef
  have hp1 : Pp.s ≤ 1 := le_trans Pp.hs.le Pp.hsstar
  have hsm : ContDiff ℝ ∞ (fun ζ : X d => a t 0 k (xToEuclidean ζ)) := by
    simp only [hadef, momentOf_zero]
    exact contDiff_picardLimitZero_fibre P ht k
  have hvel : IsVelocityMomentFamily (a t) :=
    isVelocityMomentFamily_momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t
  -- the Leibniz step: the landed weighted-product bound, at the truncated order
  have hleib := norm_iteratedCoordDerivX_weightMul_le (mu := lam Pp tau) (p := Pp.s)
    (r := Pp.sigma + 1) hp1 q (a t) hvel k
    (CoordSobolev.contDiff_nat_of_infty hsm (q + 2)) hβ ζ
  have hfun : (fun z : X d =>
        ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean z) : ℝ) : ℂ)
          * a t 0 k (xToEuclidean z))
      = fun z : X d =>
        ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean z) : ℝ) : ℂ)
          * picardLimitZero ε W f0 t0 (f_in 0) t k (xToEuclidean z) := by
    simp only [hadef, momentOf_zero]
  rw [hfun] at hleib
  -- each moment fibre of the sum is beaten by the envelope
  have hterm : ∀ α ∈ multiIndexLeDeg d q,
      sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ)
          * ‖a t α k (xToEuclidean ζ)‖
        ≤ gevWeightedMomentConst d P.hbase.hε Pp T C_W S0 Gf0 Gin |t - t0| tau P.budget α
            * Real.exp (-(gevUpgradeGap Pp tau
                * mixedBracket k (xToEuclidean ζ) ^ Pp.s)) := fun α hα =>
    weighted_momentOf_picardLimitZero_le P GD ht htau hα k (xToEuclidean ζ)
  have hsum : (∑ α ∈ multiIndexLeDeg d q,
        sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ)
          * ‖a t α k (xToEuclidean ζ)‖)
      ≤ (∑ α ∈ multiIndexLeDeg d q,
          gevWeightedMomentConst d P.hbase.hε Pp T C_W S0 Gf0 Gin |t - t0| tau P.budget α)
        * Real.exp (-(gevUpgradeGap Pp tau * mixedBracket k (xToEuclidean ζ) ^ Pp.s)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hlead : (0 : ℝ) ≤ (iicCard d q : ℝ) * 2 ^ q
      * symbolDerivConst q (lam Pp tau) Pp.s (Pp.sigma + 1) := by
    have h1 : (0 : ℝ) ≤ (iicCard d q : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < symbolDerivConst q (lam Pp tau) Pp.s (Pp.sigma + 1) :=
      symbolDerivConst_pos _ _ _ _
    positivity
  refine hleib.trans ?_
  rw [gevWeightedDerivConst, ← hqdef]
  refine (mul_le_mul_of_nonneg_left hsum hlead).trans (le_of_eq ?_)
  ring

/-- **Item 52 at a hypothesized graded Gevrey envelope** — the abstract sibling of
`Limit.pointwise_weighted_moment_le`, and the estimate GATE P20b-F branch (F-iii) instantiates at
the glued global solution.

Two differences from the concrete form, both forced by the hypothesis being free rather than
derived. The Gevrey constant `Ĝ` is **uniform in the multi-index** (item 50's is `α`-graded), so the
truncated sum collapses to `#{|α| ≤ ⌊Pp.m⌋}·Ĝ` rather than staying a sum; and the field's smoothness
is the hypothesis `hsm` rather than Part A's item 32. Everything else — the Leibniz step
`FieldTrace.norm_iteratedCoordDerivX_weightMul_le`, whose naming hypothesis `IsVelocityMomentFamily`
is free at `Limit.momentOf`, and the per-term bound `Limit.weighted_gevBound_le` — is shared.

**Interval and regime:** every `d`; every field time `t` (the hypotheses are read at that one time
only, since `Limit.momentOf C t` depends on `C` only through `C t`) and every radius time `0 ≤ τ`;
the truncated multi-index range `multiIndexLeDeg d ⌊Pp.m⌋`.

Faithfulness: exact (helper; the abstract form of item 52's conclusion, at a uniform `Ĝ`). -/
theorem pointwise_weighted_gevBound_le {Ghat : ℝ} {C : ℝ → MixedCoeffField d d} {t : ℝ}
    {tau : ℝ} (htau : 0 ≤ tau) (k : LatticeVec d)
    (hsm : ContDiff ℝ ∞ (fun ζ : X d => C t k (xToEuclidean ζ)))
    (hgev : ∀ α ∈ multiIndexLeDeg d (Nat.floor Pp.m),
      GevBound (gevUpgradeRadius Pp tau) Pp.s Ghat (momentOf C t α))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d (Nat.floor Pp.m)) (ζ : X d) :
    ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean z) : ℝ) : ℂ)
          * C t k (xToEuclidean z)) ζ‖
      ≤ gevAbsWeightedDerivConst Pp tau Ghat
          * Real.exp (-(gevUpgradeGap Pp tau * mixedBracket k (xToEuclidean ζ) ^ Pp.s)) := by
  set q : ℕ := Nat.floor Pp.m with hqdef
  have hp1 : Pp.s ≤ 1 := le_trans Pp.hs.le Pp.hsstar
  have hsm0 : ContDiff ℝ ∞ (fun z : X d => momentOf C t 0 k (xToEuclidean z)) := by
    simpa only [momentOf_zero] using hsm
  have hvel : IsVelocityMomentFamily (momentOf C t) := isVelocityMomentFamily_momentOf C t
  have hleib := norm_iteratedCoordDerivX_weightMul_le (mu := lam Pp tau) (p := Pp.s)
    (r := Pp.sigma + 1) hp1 q (momentOf C t) hvel k
    (CoordSobolev.contDiff_nat_of_infty hsm0 (q + 2)) hβ ζ
  simp only [momentOf_zero] at hleib
  set Ca : ℝ := gevAbsWeightedMomentConst Pp tau Ghat with hCadef
  set E : ℝ := Real.exp (-(gevUpgradeGap Pp tau * mixedBracket k (xToEuclidean ζ) ^ Pp.s))
    with hEdef
  have hterm : ∀ α ∈ multiIndexLeDeg d q,
      sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ)
          * ‖momentOf C t α k (xToEuclidean ζ)‖ ≤ Ca * E := fun α hα =>
    weighted_gevBound_le htau (hgev α hα) k (xToEuclidean ζ)
  have hsum : (∑ α ∈ multiIndexLeDeg d q,
        sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ)
          * ‖momentOf C t α k (xToEuclidean ζ)‖)
      ≤ ((multiIndexLeDeg d q).card : ℝ) * Ca * E := by
    have h := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at h
    calc (∑ α ∈ multiIndexLeDeg d q,
            sobolevGevreyWeight (Pp.sigma + 1) (lam Pp tau) Pp.s k (xToEuclidean ζ)
              * ‖momentOf C t α k (xToEuclidean ζ)‖)
        ≤ ((multiIndexLeDeg d q).card : ℝ) * (Ca * E) := h
      _ = ((multiIndexLeDeg d q).card : ℝ) * Ca * E := by ring
  have hlead : (0 : ℝ) ≤ (iicCard d q : ℝ) * 2 ^ q
      * symbolDerivConst q (lam Pp tau) Pp.s (Pp.sigma + 1) := by
    have h1 : (0 : ℝ) ≤ (iicCard d q : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) < symbolDerivConst q (lam Pp tau) Pp.s (Pp.sigma + 1) :=
      symbolDerivConst_pos _ _ _ _
    positivity
  refine hleib.trans ?_
  rw [gevAbsWeightedDerivConst, ← hqdef, ← hCadef]
  refine (mul_le_mul_of_nonneg_left hsum hlead).trans (le_of_eq ?_)
  ring

end Pointwise

end

end Limit

end LandauDamping
