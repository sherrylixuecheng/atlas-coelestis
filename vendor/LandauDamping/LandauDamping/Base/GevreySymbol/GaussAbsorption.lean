import Mathlib
import LandauDamping.Parameters
import LandauDamping.Base.GevreySymbol.HeatKernel
import LandauDamping.Volterra.Resolvent.Scalars
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolBound

/-!
# Gevrey-weighted heat-kernel absorption — `def:P11-Gamma`, `lem:P11-heat`, `lem:P11-heat-moment`

P11 items 6, 7, 8: the statement that smearing against `Θ_ε` costs a **constant**, uniformly in
`ε ∈ (0,1]`, even against a Gevrey-exponential and a polynomial weight, and that each power of
the smearing variable buys a factor `ε`:

    ∫ Θ_ε(w) e^{μ⟨w⟩^p} ⟨w⟩^r dw                ≤ Γ_*(r,μ,p)                (`lem:P11-heat`)
    ∫ Θ_ε(w) ‖w‖^j e^{μ⟨w⟩^p} ⟨w⟩^r dw          ≤ ε^j · Γ_*^{(j)}(r,μ,p)    (`lem:P11-heat-moment`)

**This is the only source of `ε`-smallness in the whole P11 packet** — every other estimate is
`ε`-uniform — which is why `rem:P11-heat-moment` asks that the `j = 0` case be *derived from* the
moment lemma rather than the other way round, and why the moment lemma is proved first here.

## Regime, and where each hypothesis is spent

`0 < ε ≤ 1`, `0 ≤ r`, `0 ≤ μ`, `0 < p < 2`.

* **`ε ≤ 1`** is spent exactly twice, and is deliberately *not* a global convention
  (`rem:P11-eps-le-1`): once in `jbr_smul_le` (`⟨εy⟩ ≤ ⟨y⟩` after the substitution `w = εy`), and
  once in `GammaStarMoment_le_GammaStar`'s Gaussian split.
* **`p < 2`** is what makes the profile bounded at all: the Gevrey gain `e^{μ⟨w⟩^p}` must be
  beaten by the Gaussian `e^{-‖w‖²/8}`, and at `p = 2` it is not. It enters through
  `GevreyScalarInequalities.exp_gevrey_mul_exp_neg_le`, whose `s < 1` becomes `p/2 < 1`.
* **`0 ≤ r`, `0 ≤ μ`** are the monotonicity directions of the weight in `⟨·⟩`.

## The `sSup` trap

`Γ_*` is a supremum. Mathlib's `Real.sSup`/`⨆` returns the **junk value `0`** on a set that is
not bounded above, so a `Γ_*` used before its `BddAbove` obligation is discharged would make
every bound below silently vacuous in the wrong direction (`MATH-P09-closure`'s `bddE` field
records the same trap, and P09's blueprint calls it "the single most important faithfulness
line"). Accordingly this file states, in order:

1. `gaussAbsorptionBound`, an **explicit closed-form majorant** of the profile, with its
   positivity lemma;
2. `gevreyGaussProfile_le` and `bddAbove_range_gevreyGaussProfile`;
3. only then `GammaStar`, whose entire public API is `gevreyGaussProfile_le_GammaStar`,
   `one_le_GammaStar` and `GammaStar_pos`.

The explicit majorant is built from the two landed one-dimensional atoms
`GevreyScalarInequalities.exp_gevrey_mul_exp_neg_le` (`lem:P10-sup-gevrey`) and
`polyExpSup_le` (`lem:P10-sup-poly`), each spending half of the Gaussian `e^{-X/8}` at `X = ‖w‖²`.
Nothing here re-derives a supremum by calculus.

## Placement

Namespace `FieldTrace`, beside `thetaepsHeat`; `PROM-P11-symbol` earmarks the whole
`Base/GevreySymbol/` layer for promotion, and only `LandauDamping.jbr` (a bracket, not a
parameter) is imported from the Landau-damping side.

Split off from `HeatKernel.lean` for a structural reason, not for length: the P11 repair makes
`Base/FieldTrace/Defs.lean` import `HeatKernel.lean`, so that file must stay free of everything
downstream of `Defs.lean`. This file has no such constraint.
-/

open MeasureTheory
open LandauDamping (jbr jbr_pos one_le_jbr)

namespace FieldTrace

variable {n : ℕ}

/-! ## Two bracket identities the substitution needs -/

/-- `⟨x⟩^t = (1 + ‖x‖²)^{t/2}` — the form in which every `rpow` of the bracket is manipulated
below, so that `Real.sqrt` never appears inside the analysis (`run_acceleration.md` §3.6). -/
theorem jbr_rpow_eq {E : Type*} [SeminormedAddGroup E] (x : E) (t : ℝ) :
    jbr x ^ t = (1 + ‖x‖ ^ 2) ^ (t / 2) := by
  rw [jbr, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- `⟨εy⟩ ≤ ⟨y⟩` for `0 ≤ ε ≤ 1`. **This is one of the two places `ε ≤ 1` is spent**, and it is
what lets the Gevrey weight at the rescaled point be dominated by the weight at `y`. -/
theorem jbr_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (y : E) : jbr (ε • y) ≤ jbr y := by
  have hnorm : ‖ε • y‖ = ε * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0]
  rw [jbr, jbr, hnorm]
  refine Real.sqrt_le_sqrt ?_
  have hεsq : ε ^ 2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - ε ^ 2) (sq_nonneg ‖y‖)]

/-- The Gevrey-weight leg of the substitution: for `0 ≤ ε ≤ 1`, `0 ≤ μ`, `0 ≤ r` and `0 < p`,

`e^{μ⟨εy⟩^p}⟨εy⟩^r ≤ e^{μ⟨y⟩^p}⟨y⟩^r`. -/
theorem gevrey_weight_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p)
    (y : E) :
    Real.exp (mu * jbr (ε • y) ^ p) * jbr (ε • y) ^ r
      ≤ Real.exp (mu * jbr y ^ p) * jbr y ^ r := by
  have hle : jbr (ε • y) ≤ jbr y := jbr_smul_le hε0 hε1 y
  have h1 : jbr (ε • y) ^ p ≤ jbr y ^ p :=
    Real.rpow_le_rpow (jbr_pos _).le hle hp0.le
  have h2 : jbr (ε • y) ^ r ≤ jbr y ^ r :=
    Real.rpow_le_rpow (jbr_pos _).le hle hr
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h1 hmu)) h2
    (Real.rpow_nonneg (jbr_pos _).le _) (Real.exp_pos _).le

/-! ## Item 6 — the profile, its explicit majorant, and `Γ_*` -/

/-- The **Gevrey–Gauss profile** whose supremum is `Γ_*`:

`G_{r,μ,p}(w) = e^{μ⟨w⟩^p} ⟨w⟩^r e^{-‖w‖²/8}`.

The Gaussian factor is at rate `1/8`, not `1/(4ε²)`: it is what survives the split
`e^{-‖w‖²/(4ε²)} = e^{-‖w‖²/(8ε²)}·e^{-‖w‖²/(8ε²)}` after `ε ≤ 1` is used on the second half. -/
noncomputable def gevreyGaussProfile (n : ℕ) (r mu p : ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (mu * jbr w ^ p) * jbr w ^ r * Real.exp (-(‖w‖ ^ 2) / 8)

/-- **The explicit closed-form majorant of the profile**, built from the two landed
one-dimensional atoms of `Volterra/Resolvent/Scalars.lean`:

`B(r,μ,p) = e^μ · e^{Λ(μ, 1/32, p/2)} · P(r/2, 1/16)`.

`Λ = supGevrey` is the Gevrey-versus-exponential supremum (`lem:P10-sup-gevrey`) and
`P = polyExpSupConst` the polynomial-versus-exponential bound (`lem:P10-sup-poly`); the Gaussian
`e^{-X/8}` at `X = ‖w‖²` is split in half, one half paying for each. The leading `e^μ` pays for
the difference between `⟨w⟩^p = (1+X)^{p/2}` and `X^{p/2}`, through
`(1+X)^{p/2} ≤ 1 + X^{p/2}` — which needs `p/2 ≤ 1`.

Named, positive and finite for every argument; it is a *bound*, never claimed sharp. -/
noncomputable def gaussAbsorptionBound (r mu p : ℝ) : ℝ :=
  Real.exp mu * Real.exp (GevreyScalarInequalities.supGevrey mu (1 / 32) (p / 2))
    * GevreyScalarInequalities.polyExpSupConst (r / 2) (1 / 16)

theorem gaussAbsorptionBound_pos (r mu p : ℝ) : 0 < gaussAbsorptionBound r mu p :=
  mul_pos (mul_pos (Real.exp_pos _) (Real.exp_pos _))
    (GevreyScalarInequalities.polyExpSupConst_pos _ _)

/-- The scalar core of item 6, at `X = ‖w‖²`: for `X ≥ 0`, `0 ≤ r`, `0 ≤ μ`, `0 < p < 2`,

`e^{μ(1+X)^{p/2}} (1+X)^{r/2} e^{-X/8} ≤ B(r,μ,p)`.

Three steps, each an inequality between nonnegative factors: `(1+X)^{p/2} ≤ 1 + X^{p/2}`
(subadditivity of a power `≤ 1`), then the Gevrey atom on `e^{μX^{p/2}}e^{-X/16}`, then the
polynomial atom on `(1+X)^{r/2}e^{-X/16}`, and finally the retained `e^{-X/32} ≤ 1`. -/
theorem gevrey_gauss_scalar_le {r mu p X : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p)
    (hp2 : p < 2) (hX : 0 ≤ X) :
    Real.exp (mu * (1 + X) ^ (p / 2)) * (1 + X) ^ (r / 2) * Real.exp (-X / 8)
      ≤ gaussAbsorptionBound r mu p := by
  have h1X : (0 : ℝ) ≤ 1 + X := by linarith
  -- (1) `(1+X)^{p/2} ≤ 1 + X^{p/2}`, valid because `0 ≤ p/2 ≤ 1`
  have hsub : (1 + X) ^ (p / 2) ≤ 1 + X ^ (p / 2) := by
    have h := Real.rpow_add_le_add_rpow (zero_le_one (α := ℝ)) hX
      (by linarith : (0 : ℝ) ≤ p / 2) (by linarith : p / 2 ≤ 1)
    simpa [Real.one_rpow] using h
  have hexp1 : Real.exp (mu * (1 + X) ^ (p / 2))
      ≤ Real.exp mu * Real.exp (mu * X ^ (p / 2)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    calc mu * (1 + X) ^ (p / 2) ≤ mu * (1 + X ^ (p / 2)) :=
          mul_le_mul_of_nonneg_left hsub hmu
      _ = mu + mu * X ^ (p / 2) := by ring
  -- (2) the Gevrey atom at `μ' = 1/32`, consuming `e^{-X/16}`
  have hgev : Real.exp (mu * X ^ (p / 2)) * Real.exp (-(X / 16))
      ≤ Real.exp (GevreyScalarInequalities.supGevrey mu (1 / 32) (p / 2))
          * Real.exp (-(X / 32)) := by
    have h := GevreyScalarInequalities.exp_gevrey_mul_exp_neg_le (c := mu) (mu := 1 / 32)
      (s := p / 2) (x := X) hmu (by norm_num) (by linarith) (by linarith) hX
    rw [show (2 : ℝ) * (1 / 32) * X = X / 16 by ring,
      show (1 : ℝ) / 32 * X = X / 32 by ring] at h
    exact h
  -- (3) the polynomial atom at `β = 1/16`, consuming the other `e^{-X/16}`
  have hpoly : (1 + X) ^ (r / 2) * Real.exp (-(X / 16))
      ≤ GevreyScalarInequalities.polyExpSupConst (r / 2) (1 / 16) := by
    have h := GevreyScalarInequalities.polyExpSup_le (p := r / 2) (beta := 1 / 16) (x := X)
      (by linarith) (by norm_num) hX
    rw [show (1 : ℝ) / 16 * X = X / 16 by ring] at h
    exact h
  have hsplit : Real.exp (-X / 8) = Real.exp (-(X / 16)) * Real.exp (-(X / 16)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdrop : Real.exp (-(X / 32)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  calc Real.exp (mu * (1 + X) ^ (p / 2)) * (1 + X) ^ (r / 2) * Real.exp (-X / 8)
      = (Real.exp (mu * (1 + X) ^ (p / 2)) * Real.exp (-(X / 16)))
          * ((1 + X) ^ (r / 2) * Real.exp (-(X / 16))) := by rw [hsplit]; ring
    _ ≤ (Real.exp mu * Real.exp (mu * X ^ (p / 2)) * Real.exp (-(X / 16)))
          * ((1 + X) ^ (r / 2) * Real.exp (-(X / 16))) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hexp1 (Real.exp_pos _).le) ?_
        positivity
    _ = Real.exp mu * (Real.exp (mu * X ^ (p / 2)) * Real.exp (-(X / 16)))
          * ((1 + X) ^ (r / 2) * Real.exp (-(X / 16))) := by ring
    _ ≤ Real.exp mu * (Real.exp (GevreyScalarInequalities.supGevrey mu (1 / 32) (p / 2))
              * Real.exp (-(X / 32)))
          * GevreyScalarInequalities.polyExpSupConst (r / 2) (1 / 16) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hgev (Real.exp_pos _).le) hpoly
          (by positivity) (by positivity)
    _ ≤ Real.exp mu * (Real.exp (GevreyScalarInequalities.supGevrey mu (1 / 32) (p / 2)) * 1)
          * GevreyScalarInequalities.polyExpSupConst (r / 2) (1 / 16) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdrop (Real.exp_pos _).le)
            (Real.exp_pos _).le) ?_
        exact (GevreyScalarInequalities.polyExpSupConst_pos _ _).le
    _ = gaussAbsorptionBound r mu p := by rw [gaussAbsorptionBound]; ring

/-- **Item 6, the boundedness obligation.** The Gevrey–Gauss profile is bounded by the explicit
constant `B(r,μ,p)`, pointwise on all of `ℝ^n`. -/
theorem gevreyGaussProfile_le {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p)
    (hp2 : p < 2) (w : EuclideanSpace ℝ (Fin n)) :
    gevreyGaussProfile n r mu p w ≤ gaussAbsorptionBound r mu p := by
  rw [gevreyGaussProfile, jbr_rpow_eq w p, jbr_rpow_eq w r]
  exact gevrey_gauss_scalar_le hr hmu hp0 hp2 (sq_nonneg ‖w‖)

/-- **`BddAbove` before `⨆`** — the trap this file's docstring is about. -/
theorem bddAbove_range_gevreyGaussProfile {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p)
    (hp2 : p < 2) : BddAbove (Set.range (gevreyGaussProfile n r mu p)) :=
  ⟨gaussAbsorptionBound r mu p, by
    rintro y ⟨w, rfl⟩
    exact gevreyGaussProfile_le hr hmu hp0 hp2 w⟩

/-- **`def:P11-Gamma` (`eq:P11-Gamma`) — the absorption constant**

`Γ_*(r,μ,p) = 2^{n/2} · sup_{w ∈ ℝ^n} (e^{μ⟨w⟩^p} ⟨w⟩^r e^{-‖w‖²/8})`.

Finite exactly in the regime `0 ≤ r`, `0 ≤ μ`, `0 < p < 2` of
`bddAbove_range_gevreyGaussProfile`; outside it the `⨆` is Mathlib's junk value `0` and no
statement below applies. `1 ≤ Γ_*` (`one_le_GammaStar`), so it can be freely dropped into a
product without a sign check.

The `2^{n/2}` is `∫(4π)^{-n/2}e^{-‖y‖²/8} dy`, i.e. exactly the mass of the Gaussian half that
`lem:P11-heat` does *not* spend on the profile — which is why `Γ_*` bounds the smeared integral
with constant `1`. -/
noncomputable def GammaStar (n : ℕ) (r mu p : ℝ) : ℝ :=
  2 ^ ((n : ℝ) / 2) * ⨆ w : EuclideanSpace ℝ (Fin n), gevreyGaussProfile n r mu p w

/-- **`Γ_*` is nondecreasing in the Gevrey radius `μ`** — the exact analogue of
`FieldTrace.Csup_mono_mu`, and for the same reason: the profile `G_{r,μ,p}` is pointwise
nondecreasing in `μ`, and the larger radius's supremum is still finite
(`bddAbove_range_gevreyGaussProfile`), which is what `ciSup_mono` needs.

R11 Part A spends it in one direction only: the datum's estimates run at a radius `lam' ≤ λ₁`, so
their constant is **smaller** than the landed `λ₁` one and the landed conclusion survives verbatim.

Faithfulness: exact (helper). -/
theorem GammaStar_mono_mu {r mu mu' p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (h : mu ≤ mu')
    (hp0 : 0 < p) (hp2 : p < 2) : GammaStar n r mu p ≤ GammaStar n r mu' p := by
  have hmu' : (0 : ℝ) ≤ mu' := le_trans hmu h
  have hpt : ∀ w : EuclideanSpace ℝ (Fin n),
      gevreyGaussProfile n r mu p w ≤ gevreyGaussProfile n r mu' p w := by
    intro w
    have hjb : (0 : ℝ) ≤ jbr w ^ p := Real.rpow_nonneg ((jbr_pos w).le) _
    have hexp : Real.exp (mu * jbr w ^ p) ≤ Real.exp (mu' * jbr w ^ p) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hjb)
    have hr0 : (0 : ℝ) ≤ jbr w ^ r := Real.rpow_nonneg ((jbr_pos w).le) _
    rw [gevreyGaussProfile, gevreyGaussProfile]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp hr0)
      (Real.exp_pos _).le
  have hsup : (⨆ w : EuclideanSpace ℝ (Fin n), gevreyGaussProfile n r mu p w)
      ≤ ⨆ w : EuclideanSpace ℝ (Fin n), gevreyGaussProfile n r mu' p w :=
    ciSup_mono (bddAbove_range_gevreyGaussProfile hr hmu' hp0 hp2) hpt
  rw [GammaStar, GammaStar]
  exact mul_le_mul_of_nonneg_left hsup (by positivity)

/-- The only way the `⨆` in `GammaStar` is ever used: the profile is dominated by
`2^{-n/2}·Γ_*`. -/
theorem gevreyGaussProfile_le_GammaStar {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p)
    (hp2 : p < 2) (w : EuclideanSpace ℝ (Fin n)) :
    gevreyGaussProfile n r mu p w ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) * GammaStar n r mu p := by
  have hsup : gevreyGaussProfile n r mu p w
      ≤ ⨆ v : EuclideanSpace ℝ (Fin n), gevreyGaussProfile n r mu p v :=
    le_ciSup (bddAbove_range_gevreyGaussProfile hr hmu hp0 hp2) w
  have hcancel : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by norm_num), show (-(n : ℝ) / 2 + (n : ℝ) / 2) = 0 by ring,
      Real.rpow_zero]
  calc gevreyGaussProfile n r mu p w
      = (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2) * gevreyGaussProfile n r mu p w := by
        rw [hcancel, one_mul]
    _ ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ ((n : ℝ) / 2)
          * ⨆ v : EuclideanSpace ℝ (Fin n), gevreyGaussProfile n r mu p v := by
        refine mul_le_mul_of_nonneg_left hsup ?_
        positivity
    _ = (2 : ℝ) ^ (-(n : ℝ) / 2) * GammaStar n r mu p := by rw [GammaStar]; ring

/-- `1 ≤ Γ_*(r,μ,p)`: the profile at `w = 0` is `e^μ ≥ 1`, and `2^{n/2} ≥ 1`. -/
theorem one_le_GammaStar {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p) (hp2 : p < 2) :
    1 ≤ GammaStar n r mu p := by
  have hzero : gevreyGaussProfile n r mu p (0 : EuclideanSpace ℝ (Fin n)) = Real.exp mu := by
    rw [gevreyGaussProfile, LandauDamping.jbr_zero, Real.one_rpow, Real.one_rpow, norm_zero]
    norm_num
  have hsup : Real.exp mu
      ≤ ⨆ v : EuclideanSpace ℝ (Fin n), gevreyGaussProfile n r mu p v := by
    rw [← hzero]
    exact le_ciSup (bddAbove_range_gevreyGaussProfile hr hmu hp0 hp2) 0
  have h1 : (1 : ℝ) ≤ Real.exp mu := Real.one_le_exp hmu
  have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  rw [GammaStar]
  calc (1 : ℝ) = 1 * 1 := by ring
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2) * Real.exp mu := by
        exact mul_le_mul h2 h1 zero_le_one (by positivity)
    _ ≤ (2 : ℝ) ^ ((n : ℝ) / 2)
          * ⨆ v : EuclideanSpace ℝ (Fin n), gevreyGaussProfile n r mu p v := by
        refine mul_le_mul_of_nonneg_left hsup ?_
        positivity

theorem GammaStar_pos {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p) (hp2 : p < 2) :
    0 < GammaStar n r mu p :=
  lt_of_lt_of_le zero_lt_one (one_le_GammaStar hr hmu hp0 hp2)

/-! ## Continuity and the two `π`-logarithms -/

/-- `⟨·⟩` is continuous. -/
theorem continuous_jbr {E : Type*} [SeminormedAddCommGroup E] :
    Continuous fun x : E => jbr x :=
  Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))

/-- `x ↦ ⟨x⟩^t` is continuous for every real `t` — the bracket never vanishes. -/
theorem continuous_jbr_rpow {E : Type*} [SeminormedAddCommGroup E] (t : ℝ) :
    Continuous fun x : E => jbr x ^ t :=
  continuous_jbr.rpow_const fun x => Or.inl (ne_of_gt (jbr_pos x))

private theorem log_pi_bases :
    Real.log (4 * Real.pi) = 2 * Real.log 2 + Real.log Real.pi
      ∧ Real.log (8 * Real.pi) = 3 * Real.log 2 + Real.log Real.pi := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hlog8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  exact ⟨by rw [Real.log_mul (by norm_num) (ne_of_gt hpi), hlog4],
    by rw [Real.log_mul (by norm_num) (ne_of_gt hpi), hlog8]⟩

/-! ## Item 7 — the heat-kernel moments, and the `ε^j` they produce -/

/-- The integrand of `Γ_*^{(j)}`, i.e. the `ε = 1` heat kernel against `‖y‖^j` and the Gevrey
weight:

`(4π)^{-n/2} e^{-‖y‖²/4} ‖y‖^j e^{μ⟨y⟩^p} ⟨y⟩^r`.

Isolated as a definition so that its integrability (`integrable_gaussMomentIntegrand`) is stated
once and consumed twice. -/
noncomputable def gaussMomentIntegrand (n : ℕ) (j : ℕ) (r mu p : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / 4) * ‖y‖ ^ j
    * Real.exp (mu * jbr y ^ p) * jbr y ^ r

theorem gaussMomentIntegrand_nonneg (j : ℕ) (r mu p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussMomentIntegrand n j r mu p y := by
  rw [gaussMomentIntegrand]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · exact Real.rpow_nonneg (by positivity) _
  · exact (Real.exp_pos _).le
  · exact pow_nonneg (norm_nonneg y) _
  · exact (Real.exp_pos _).le
  · exact Real.rpow_nonneg (jbr_pos y).le _

theorem continuous_gaussMomentIntegrand (j : ℕ) (r mu p : ℝ) :
    Continuous (gaussMomentIntegrand n j r mu p) := by
  unfold gaussMomentIntegrand
  exact ((((continuous_const.mul
    (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 4))).mul
      (continuous_norm.pow j)).mul
        (Real.continuous_exp.comp ((continuous_jbr_rpow p).const_mul mu))).mul
          (continuous_jbr_rpow r))

/-- **`def:P11-Gamma`'s moment companion `Γ_*^{(j)}(r,μ,p)`** (`eq:P11-heat-moment`):

`Γ_*^{(j)}(r,μ,p) = ∫ (4π)^{-n/2} e^{-‖y‖²/4} ‖y‖^j e^{μ⟨y⟩^p} ⟨y⟩^r dy`.

Finite in the regime `0 ≤ r`, `0 ≤ μ`, `0 < p < 2` (`integrable_gaussMomentIntegrand`); it is a
Bochner integral, so outside that regime it is Mathlib's junk value `0` and nothing below
applies. -/
noncomputable def GammaStarMoment (n : ℕ) (j : ℕ) (r mu p : ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), gaussMomentIntegrand n j r mu p y

theorem GammaStarMoment_def (j : ℕ) (r mu p : ℝ) :
    GammaStarMoment n j r mu p
      = ∫ y : EuclideanSpace ℝ (Fin n),
          (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / 4) * ‖y‖ ^ j
            * Real.exp (mu * jbr y ^ p) * jbr y ^ r :=
  rfl

/-- The `‖y‖^j`-loaded profile bound: absorbing `j` powers of the norm costs `j` extra Sobolev
orders, i.e. `‖y‖^j ≤ ⟨y⟩^j` and then `⟨y⟩^j⟨y⟩^r = ⟨y⟩^{r+j}`. Item 6's bound at order `r + j`
does the rest. -/
theorem norm_pow_mul_gevreyGauss_le {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p)
    (hp2 : p < 2) (j : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖y‖ ^ j * Real.exp (mu * jbr y ^ p) * jbr y ^ r * Real.exp (-(‖y‖ ^ 2) / 8)
      ≤ gaussAbsorptionBound (r + (j : ℝ)) mu p := by
  have hnle : ‖y‖ ≤ jbr y := by
    rw [jbr]
    calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
      _ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hpow : ‖y‖ ^ j ≤ jbr y ^ ((j : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    gcongr
  have hsplit : jbr y ^ ((j : ℕ) : ℝ) * jbr y ^ r = jbr y ^ (r + (j : ℝ)) := by
    rw [← Real.rpow_add (jbr_pos y)]
    congr 1
    ring
  calc ‖y‖ ^ j * Real.exp (mu * jbr y ^ p) * jbr y ^ r * Real.exp (-(‖y‖ ^ 2) / 8)
      ≤ jbr y ^ ((j : ℕ) : ℝ) * Real.exp (mu * jbr y ^ p) * jbr y ^ r
          * Real.exp (-(‖y‖ ^ 2) / 8) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) ?_) (Real.exp_pos _).le
        exact Real.rpow_nonneg (jbr_pos y).le _
    _ = gevreyGaussProfile n (r + (j : ℝ)) mu p y := by
        rw [gevreyGaussProfile, ← hsplit]; ring
    _ ≤ gaussAbsorptionBound (r + (j : ℝ)) mu p :=
        gevreyGaussProfile_le (by positivity) hmu hp0 hp2 y

/-- **Item 7's finiteness clause.** For `0 ≤ r`, `0 ≤ μ`, `0 < p < 2` the moment integrand is
integrable, so `Γ_*^{(j)}` is a genuine finite number.

Dominated by `(4π)^{-n/2}·B(r+j,μ,p)·e^{-‖y‖²/8}`: half of the Gaussian `e^{-‖y‖²/4}` is kept and
the other half absorbs the whole weight through `norm_pow_mul_gevreyGauss_le`. The Gaussian's own
integrability is the landed `integrable_gaussian_normSq`. -/
theorem integrable_gaussMomentIntegrand {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p)
    (hp2 : p < 2) (j : ℕ) :
    Integrable (gaussMomentIntegrand n j r mu p) volume := by
  have hgauss : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) volume :=
    integrable_gaussian_normSq (by norm_num)
  have hmaj : Integrable (fun y : EuclideanSpace ℝ (Fin n) =>
      (4 * Real.pi) ^ (-(n : ℝ) / 2) * gaussAbsorptionBound (r + (j : ℝ)) mu p
        * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) volume :=
    hgauss.const_mul _
  refine hmaj.mono' (continuous_gaussMomentIntegrand j r mu p).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gaussMomentIntegrand_nonneg j r mu p y),
    gaussMomentIntegrand]
  have hexpsplit : Real.exp (-(‖y‖ ^ 2) / 4)
      = Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(‖y‖ ^ 2) / 8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hkey := norm_pow_mul_gevreyGauss_le (n := n) hr hmu hp0 hp2 j y
  rw [hexpsplit]
  calc (4 * Real.pi) ^ (-(n : ℝ) / 2)
        * (Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(‖y‖ ^ 2) / 8)) * ‖y‖ ^ j
        * Real.exp (mu * jbr y ^ p) * jbr y ^ r
      = (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)
          * (‖y‖ ^ j * Real.exp (mu * jbr y ^ p) * jbr y ^ r
              * Real.exp (-(‖y‖ ^ 2) / 8)) := by ring
    _ ≤ (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)
          * gaussAbsorptionBound (r + (j : ℝ)) mu p := by
        refine mul_le_mul_of_nonneg_left hkey ?_
        positivity
    _ = (4 * Real.pi) ^ (-(n : ℝ) / 2) * gaussAbsorptionBound (r + (j : ℝ)) mu p
          * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by ring

/-- **`lem:P11-heat-moment` (`eq:P11-heat-moment`) — every power of the smearing variable buys an
`ε`.** For `0 < ε ≤ 1`, `0 ≤ r`, `0 ≤ μ`, `0 < p < 2` and every `j : ℕ`,

`∫ Θ_ε(w) ‖w‖^j e^{μ⟨w⟩^p} ⟨w⟩^r dw ≤ ε^j · Γ_*^{(j)}(r,μ,p)`.

**This is the only source of `ε`-smallness in the packet.** `thm:P11-defect-repaired` spends it
at `j = 1`, and `lem:P11-heat` is its `j = 0` case.

Route: the substitution `w = εy`, i.e. Mathlib's `integral_comp_smul` at
`Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n`. It contributes the three cancellations that
make the statement work:

* `ε^n · (4πε²)^{-n/2} = (4π)^{-n/2}` — the kernel's prefactor loses all its `ε`;
* `e^{-ε²‖y‖²/(4ε²)} = e^{-‖y‖²/4}` — the Gaussian loses all its `ε`;
* `‖εy‖^j = ε^j‖y‖^j` — **the only surviving `ε`**.

The weight is then dominated by `gevrey_weight_smul_le`, which is where `ε ≤ 1` is spent
(`⟨εy⟩ ≤ ⟨y⟩`); the majorant's integrability is `integrable_gaussMomentIntegrand`, so the
comparison is `integral_mono_of_nonneg` and the left-hand integral needs no separate
integrability. -/
theorem integral_thetaepsHeat_mul_pow_gevrey_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (j : ℕ)
    {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p) (hp2 : p < 2) :
    ∫ w : EuclideanSpace ℝ (Fin n),
        thetaepsHeat ε w * ‖w‖ ^ j * Real.exp (mu * jbr w ^ p) * jbr w ^ r
      ≤ ε ^ j * GammaStarMoment n j r mu p := by
  obtain ⟨hlog4pi, -⟩ := log_pi_bases
  set F : EuclideanSpace ℝ (Fin n) → ℝ := fun w =>
    thetaepsHeat ε w * ‖w‖ ^ j * Real.exp (mu * jbr w ^ p) * jbr w ^ r with hFdef
  set G : EuclideanSpace ℝ (Fin n) → ℝ := fun y =>
    (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / 4) * ‖y‖ ^ j
      * Real.exp (mu * jbr (ε • y) ^ p) * jbr (ε • y) ^ r with hGdef
  -- (1) the prefactor cancellation `ε^n (4πε²)^{-n/2} = (4π)^{-n/2}`
  have hconst : ε ^ n * (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2)
      = (4 * Real.pi) ^ (-(n : ℝ) / 2) := by
    have hlogeps : Real.log (4 * Real.pi * ε ^ 2)
        = Real.log (4 * Real.pi) + 2 * Real.log ε := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      push_cast; ring
    rw [← Real.rpow_natCast ε n]
    refine rpow_mul_rpow_eq_rpow_of_log hε0 (by positivity) (by positivity) ?_
    rw [hlogeps]
    ring
  -- (2) the pointwise identity `ε^n · F(εy) = ε^j · G y`
  have hpt : ∀ y : EuclideanSpace ℝ (Fin n), ε ^ n * F (ε • y) = ε ^ j * G y := by
    intro y
    have hnorm : ‖ε • y‖ = ε * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε0.le]
    have hgaussarg : -(‖ε • y‖ ^ 2) / (4 * ε ^ 2) = -(‖y‖ ^ 2) / 4 := by
      rw [hnorm, mul_pow]
      field_simp
    have hnormpow : ‖ε • y‖ ^ j = ε ^ j * ‖y‖ ^ j := by
      rw [hnorm, mul_pow]
    rw [hFdef, hGdef]
    simp only [thetaepsHeat_def, hgaussarg, hnormpow]
    rw [← hconst]
    ring
  -- (3) the change of variables
  have hcov : ∫ y : EuclideanSpace ℝ (Fin n), F (ε • y) = (ε ^ n)⁻¹ * ∫ w, F w := by
    have h := MeasureTheory.Measure.integral_comp_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) F ε
    rw [finrank_euclideanSpace_fin] at h
    rw [h, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((ε ^ n)⁻¹)), smul_eq_mul]
  have hεn : (0 : ℝ) < ε ^ n := by positivity
  have hFint : ∫ w : EuclideanSpace ℝ (Fin n), F w
      = ε ^ j * ∫ y : EuclideanSpace ℝ (Fin n), G y := by
    have h1 : ∫ y : EuclideanSpace ℝ (Fin n), ε ^ j * G y
        = ∫ y : EuclideanSpace ℝ (Fin n), ε ^ n * F (ε • y) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => (hpt y).symm)
    rw [MeasureTheory.integral_const_mul] at h1
    rw [MeasureTheory.integral_const_mul, hcov] at h1
    rw [h1]
    field_simp
  -- (4) the weight comparison `G ≤ gaussMomentIntegrand`
  have hGle : ∀ y : EuclideanSpace ℝ (Fin n), G y ≤ gaussMomentIntegrand n j r mu p y := by
    intro y
    rw [hGdef, gaussMomentIntegrand]
    have hw := gevrey_weight_smul_le (E := EuclideanSpace ℝ (Fin n)) hε0.le hε1 hr hmu hp0 y
    calc (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / 4) * ‖y‖ ^ j
            * Real.exp (mu * jbr (ε • y) ^ p) * jbr (ε • y) ^ r
        = ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / 4) * ‖y‖ ^ j)
            * (Real.exp (mu * jbr (ε • y) ^ p) * jbr (ε • y) ^ r) := by ring
      _ ≤ ((4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / 4) * ‖y‖ ^ j)
            * (Real.exp (mu * jbr y ^ p) * jbr y ^ r) := by
          refine mul_le_mul_of_nonneg_left hw ?_
          positivity
      _ = (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(‖y‖ ^ 2) / 4) * ‖y‖ ^ j
            * Real.exp (mu * jbr y ^ p) * jbr y ^ r := by ring
  have hGnn : ∀ y : EuclideanSpace ℝ (Fin n), 0 ≤ G y := by
    intro y
    rw [hGdef]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
    · exact Real.rpow_nonneg (by positivity) _
    · exact (Real.exp_pos _).le
    · exact pow_nonneg (norm_nonneg y) _
    · exact (Real.exp_pos _).le
    · exact Real.rpow_nonneg (jbr_pos _).le _
  have hmono : ∫ y : EuclideanSpace ℝ (Fin n), G y ≤ GammaStarMoment n j r mu p :=
    MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall hGnn)
      (integrable_gaussMomentIntegrand hr hmu hp0 hp2 j)
      (Filter.Eventually.of_forall hGle)
  rw [hFint]
  exact mul_le_mul_of_nonneg_left hmono (by positivity)

/-- The integrand of `lem:P11-heat` is integrable, at the `ε`-scaled kernel. Needed by
`lem:P11-Jsup`, which compares against it as a majorant rather than integrating it.

Dominated by `(4πε²)^{-n/2}·B(r,μ,p)·e^{-‖w‖²/(8ε²)}`: the kernel's Gaussian is split in half, and
`e^{-‖w‖²/(8ε²)} ≤ e^{-‖w‖²/8}` because `ε ≤ 1` — the *second* place that hypothesis is spent. -/
theorem integrable_thetaepsHeat_mul_gevrey {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {r mu p : ℝ}
    (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p) (hp2 : p < 2) :
    Integrable (fun w : EuclideanSpace ℝ (Fin n) =>
      thetaepsHeat ε w * Real.exp (mu * jbr w ^ p) * jbr w ^ r) volume := by
  have hrate : (0 : ℝ) < 1 / (8 * ε ^ 2) := by positivity
  have hgauss : Integrable
      (fun w : EuclideanSpace ℝ (Fin n) =>
        Real.exp (-(1 / (8 * ε ^ 2)) * ‖w‖ ^ 2)) volume :=
    integrable_gaussian_normSq hrate
  have hmaj : Integrable (fun w : EuclideanSpace ℝ (Fin n) =>
      (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * gaussAbsorptionBound r mu p
        * Real.exp (-(1 / (8 * ε ^ 2)) * ‖w‖ ^ 2)) volume :=
    hgauss.const_mul _
  have hcont : Continuous fun w : EuclideanSpace ℝ (Fin n) =>
      thetaepsHeat ε w * Real.exp (mu * jbr w ^ p) * jbr w ^ r := by
    have h1 : Continuous fun w : EuclideanSpace ℝ (Fin n) => thetaepsHeat ε w := by
      unfold thetaepsHeat
      exact continuous_const.mul
        (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const (4 * ε ^ 2)))
    exact (h1.mul (Real.continuous_exp.comp ((continuous_jbr_rpow p).const_mul mu))).mul
      (continuous_jbr_rpow r)
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  have hnn : 0 ≤ thetaepsHeat ε w * Real.exp (mu * jbr w ^ p) * jbr w ^ r := by
    refine mul_nonneg (mul_nonneg (thetaepsHeat_nonneg hε0 w) (Real.exp_pos _).le) ?_
    exact Real.rpow_nonneg (jbr_pos w).le _
  rw [Real.norm_eq_abs, abs_of_nonneg hnn, thetaepsHeat_def]
  have hsplit : Real.exp (-(‖w‖ ^ 2) / (4 * ε ^ 2))
      = Real.exp (-(1 / (8 * ε ^ 2)) * ‖w‖ ^ 2) * Real.exp (-(‖w‖ ^ 2) / (8 * ε ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp
    ring
  -- `ε ≤ 1` makes the retained half of the kernel's Gaussian dominate the profile's
  have hεgauss : Real.exp (-(‖w‖ ^ 2) / (8 * ε ^ 2)) ≤ Real.exp (-(‖w‖ ^ 2) / 8) := by
    refine Real.exp_le_exp.mpr ?_
    have hA : (0 : ℝ) ≤ ‖w‖ ^ 2 := sq_nonneg _
    have hden : (0 : ℝ) < 8 * ε ^ 2 := by positivity
    rw [neg_div, neg_div, neg_le_neg_iff]
    gcongr
    nlinarith [hA, sq_nonneg ε]
  have hprof : Real.exp (mu * jbr w ^ p) * jbr w ^ r * Real.exp (-(‖w‖ ^ 2) / (8 * ε ^ 2))
      ≤ gaussAbsorptionBound r mu p := by
    refine le_trans (mul_le_mul_of_nonneg_left hεgauss ?_) (gevreyGaussProfile_le hr hmu hp0 hp2 w)
    refine mul_nonneg (Real.exp_pos _).le ?_
    exact Real.rpow_nonneg (jbr_pos w).le _
  rw [hsplit]
  calc (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2)
        * (Real.exp (-(1 / (8 * ε ^ 2)) * ‖w‖ ^ 2) * Real.exp (-(‖w‖ ^ 2) / (8 * ε ^ 2)))
        * Real.exp (mu * jbr w ^ p) * jbr w ^ r
      = (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / (8 * ε ^ 2)) * ‖w‖ ^ 2)
          * (Real.exp (mu * jbr w ^ p) * jbr w ^ r
              * Real.exp (-(‖w‖ ^ 2) / (8 * ε ^ 2))) := by ring
    _ ≤ (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / (8 * ε ^ 2)) * ‖w‖ ^ 2)
          * gaussAbsorptionBound r mu p := by
        refine mul_le_mul_of_nonneg_left hprof ?_
        exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
    _ = (4 * Real.pi * ε ^ 2) ^ (-(n : ℝ) / 2) * gaussAbsorptionBound r mu p
          * Real.exp (-(1 / (8 * ε ^ 2)) * ‖w‖ ^ 2) := by ring

/-! ## Item 8 — the `j = 0` absorption -/

/-- `Γ_*^{(0)}(r,μ,p) ≤ Γ_*(r,μ,p)`.

The `2^{n/2}` in `def:P11-Gamma` is exactly `∫(4π)^{-n/2}e^{-‖y‖²/8} dy = (4π)^{-n/2}(8π)^{n/2}`,
so splitting `e^{-‖y‖²/4} = e^{-‖y‖²/8}·e^{-‖y‖²/8}` and bounding the second half together with
the whole weight by `2^{-n/2}Γ_*` (item 6) leaves exactly `Γ_*`. -/
theorem GammaStarMoment_zero_le_GammaStar {r mu p : ℝ} (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p)
    (hp2 : p < 2) : GammaStarMoment n 0 r mu p ≤ GammaStar n r mu p := by
  obtain ⟨hlog4pi, hlog8pi⟩ := log_pi_bases
  set C : ℝ := (2 : ℝ) ^ (-(n : ℝ) / 2) * GammaStar n r mu p with hCdef
  have hCnn : 0 ≤ C := by
    rw [hCdef]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (GammaStar_pos hr hmu hp0 hp2).le
  -- the Gaussian half integrates to `2^{n/2}`
  have hgaussval : ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)
      = (8 * Real.pi) ^ ((n : ℝ) / 2) := by
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num : (0 : ℝ) < 1 / 8),
      finrank_euclideanSpace_fin]
    congr 1
    field_simp
  have hprefac : (4 * Real.pi) ^ (-(n : ℝ) / 2) * (8 * Real.pi) ^ ((n : ℝ) / 2)
      = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    refine rpow_mul_rpow_eq_rpow_of_log (by positivity) (by positivity) (by norm_num) ?_
    rw [hlog4pi, hlog8pi]
    ring
  have hgauss : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) => Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) volume :=
    integrable_gaussian_normSq (by norm_num)
  -- the majorant and its integral
  have hmajint : ∫ y : EuclideanSpace ℝ (Fin n),
      (4 * Real.pi) ^ (-(n : ℝ) / 2) * C * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)
      = GammaStar n r mu p := by
    rw [MeasureTheory.integral_const_mul, hgaussval, hCdef]
    calc (4 * Real.pi) ^ (-(n : ℝ) / 2) * ((2 : ℝ) ^ (-(n : ℝ) / 2) * GammaStar n r mu p)
          * (8 * Real.pi) ^ ((n : ℝ) / 2)
        = ((4 * Real.pi) ^ (-(n : ℝ) / 2) * (8 * Real.pi) ^ ((n : ℝ) / 2))
            * ((2 : ℝ) ^ (-(n : ℝ) / 2) * GammaStar n r mu p) := by ring
      _ = (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (-(n : ℝ) / 2) * GammaStar n r mu p := by
          rw [hprefac]; ring
      _ = GammaStar n r mu p := by
          rw [← Real.rpow_add (by norm_num), show ((n : ℝ) / 2 + -(n : ℝ) / 2) = 0 by ring,
            Real.rpow_zero, one_mul]
  refine le_trans (MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y => gaussMomentIntegrand_nonneg 0 r mu p y)
    (hgauss.const_mul _) (Filter.Eventually.of_forall fun y => ?_)) (le_of_eq hmajint)
  rw [gaussMomentIntegrand]
  have hexpsplit : Real.exp (-(‖y‖ ^ 2) / 4)
      = Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(‖y‖ ^ 2) / 8) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hprof := gevreyGaussProfile_le_GammaStar (n := n) hr hmu hp0 hp2 y
  rw [gevreyGaussProfile] at hprof
  rw [hexpsplit]
  calc (4 * Real.pi) ^ (-(n : ℝ) / 2)
        * (Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(‖y‖ ^ 2) / 8)) * ‖y‖ ^ 0
        * Real.exp (mu * jbr y ^ p) * jbr y ^ r
      = (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)
          * (Real.exp (mu * jbr y ^ p) * jbr y ^ r * Real.exp (-(‖y‖ ^ 2) / 8)) := by
        rw [pow_zero]; ring
    _ ≤ (4 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * C := by
        refine mul_le_mul_of_nonneg_left hprof ?_
        positivity
    _ = (4 * Real.pi) ^ (-(n : ℝ) / 2) * C * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by ring

/-- **`lem:P11-heat` (`eq:P11-heat`) — Gevrey-weighted heat-kernel absorption, `ε`-uniformly.**
For `0 < ε ≤ 1`, `0 ≤ r`, `0 ≤ μ`, `0 < p < 2`,

`∫ Θ_ε(w) e^{μ⟨w⟩^p} ⟨w⟩^r dw ≤ Γ_*(r,μ,p)`,

with `Γ_*` independent of `ε`. This is the step that makes the whole packet's constants
`ε`-uniform (`C_in`, `C_nl`): the smearing is absorbed at cost `Γ_*` and not at cost `1`, and
`C5` of the source is explicit that a formalizer who writes `1` cannot close the step.

Derived from `lem:P11-heat-moment` at `j = 0` (per `rem:P11-heat-moment`), where `‖w‖^0 = 1` and
`ε^0 = 1`, composed with `GammaStarMoment_zero_le_GammaStar`. -/
theorem integral_thetaepsHeat_mul_gevrey_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {r mu p : ℝ}
    (hr : 0 ≤ r) (hmu : 0 ≤ mu) (hp0 : 0 < p) (hp2 : p < 2) :
    ∫ w : EuclideanSpace ℝ (Fin n),
        thetaepsHeat ε w * Real.exp (mu * jbr w ^ p) * jbr w ^ r
      ≤ GammaStar n r mu p := by
  have h := integral_thetaepsHeat_mul_pow_gevrey_le (n := n) hε0 hε1 0 hr hmu hp0 hp2
  rw [pow_zero] at h
  have hcongr : ∫ w : EuclideanSpace ℝ (Fin n),
      thetaepsHeat ε w * ‖w‖ ^ 0 * Real.exp (mu * jbr w ^ p) * jbr w ^ r
      = ∫ w : EuclideanSpace ℝ (Fin n),
          thetaepsHeat ε w * Real.exp (mu * jbr w ^ p) * jbr w ^ r :=
    MeasureTheory.integral_congr_ae
      (Filter.Eventually.of_forall fun w => by simp only [pow_zero, mul_one])
  rw [hcongr] at h
  exact le_trans h (le_trans (le_of_eq (one_mul _))
    (GammaStarMoment_zero_le_GammaStar hr hmu hp0 hp2))

end FieldTrace
