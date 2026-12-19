import LandauDamping.Limit.Existence.Gevrey.Terms
import LandauDamping.Limit.Existence.MomentEqn

/-!
# P20b Layer G3 — the a-posteriori Gevrey upgrade of the constructed limit

Blueprint items 50 and 51. `Gevrey/Terms.lean` bounds `eq:reg-profile`'s right-hand side at the
Gevrey weight; this file integrates that bound along the Duhamel identity of item 35 and reads the
result back as a Gevrey envelope of the constructed limit's velocity moments.

## The mechanism, in one line

    a_α(t) = f^in_α + ∫_{t0}^{t} R_ε[f⁰](u, a(u))_α du ,

and the Gevrey envelope of the integrand does **not** depend on the solution's own Gevrey envelope
(`Gevrey/Terms.lean`'s module docstring: the background term's decay comes from `Π_ε`'s finite mode
support, the quadratic term's from the regularizer's retained half-Gaussian). So the estimate is
**affine in the elapsed time**, with no fixed point and no smallness condition:

    Gev_{λ'}(a_α(t)) ≤ G_in + |t − t0| · C_gev(T, α) .

**Role check (blueprint §2 / R-A0).** `C_gev` is built from `gevShiftConst d hε s T`,
`shearEnvConst d hε 0 T` and `dtSepsMomentEnv d T ε …` — every one of them at the **absolute**
horizon `T`. The factor multiplying it is the **elapsed** time `|t − t0|`, delivered by
`Limit.gevBound_intervalIntegral` at a general base point. Coarsening `|t − t0| ≤ r ≤ T` to the
absolute `|t| ≤ T` would still be true and would destroy the point: a restart at a far base time
would inherit a
constant growing with the absolute horizon rather than with its own window.

## The radius: what this file concludes at, and why it is not `λ₁`

**Blueprint item 50 states its conclusion at the full radius `Pp.lam1`. That is unattainable, and
the deviation is pre-approved and recorded on `DEC-P20b-gevrey-gradient-radius`.** The background
term of `eq:reg-profile` needs the equilibrium gradient's Gevrey envelope, and
`Limit.gradVCoeff f⁰ α j = i·η_j·f̂⁰_α + α_j·f̂⁰_{α−e_j}` carries a degree-one factor `η_j`. The
polynomial analogue (`Limit.envBound_gradVCoeff`) pays for that factor with one extra bracket
**order**; a `Limit.GevBound` has no order to spend, so the landed `Limit.gevBound_gradVCoeff` pays
with a strictly smaller **radius**, at the explicit cost `((1/s)/(λ − λ'))^{1/s}e^{−1/s}`.

**The resolution taken here: quantify, do not choose.** Items 50 and 51 are proved at *every*
`lam'` with `0 ≤ lam' < Pp.lam1`, universally quantified in the statement, with the constant a
named `def` of `lam'`. Nothing downstream is painted into a corner, and the deferral's open question
("*which* `lam'` does the construction run at") dissolves rather than being answered by a magic
number.

**What Layer G4 instantiates, and why it composes.** Item 52 wants, for a window time `τ` with
`0 ≤ τ`, a decay `exp(−((Pp.lam1 − lam Pp τ)/2)·⟨k,η⟩^{s})` against the time-graded radius
`lam Pp τ` (`Parameters.lean:236`) that `GlobalData13.hreg`/`hL2`/`hfinA` are actually stated at
(`Gevrey/GlobalClosure/Data.lean:205–217`).

⚠ **This docstring originally predicted the midpoint `(Pp.lam1 + lam Pp τ)/2`. Layer G4 measured
that prediction and it is one absorption short**; the landed instantiation is the **three-quarter
point**

    lam' := Limit.gevUpgradeRadius Pp τ = (3·Pp.lam1 + lam Pp τ) / 4 .

The reason is that `GlobalData13`'s weight is not the bare exponential `exp(lam Pp τ·⟨k,η⟩^{Pp.s})`
but that times the **Sobolev factor** `⟨k,η⟩^{Pp.sigma+1}`, and `Pp.sigma > b + d + 10`. At the
midpoint the entire surplus `lam' − lam Pp τ` is already committed to item 52's stated gap, leaving
nothing to absorb the polynomial; at the three-quarter point the surplus is `3/2` times that gap
and the spare half pays for it through `Analysis.rpow_mul_exp_neg_rpow_le`. **Item 52's stated
constant `(Pp.lam1 − lam Pp τ)/2` is unchanged either way** — which is the part of the prediction
that did hold, and it holds *because* this file quantifies over the radius instead of choosing one.
`LandauDamping.lam_lt_lam1` (gated at `0 ≤ τ`) and `LandauDamping.lam_pos` supply `0 ≤ lam'` and
`lam' < Pp.lam1` at either value. See `Gevrey/Weighted.lean`'s module docstring and
`DEC-P20b-gevrey-gradient-radius`.

`Gevrey/Radius.lean` is deliberately *not* imported here: the radius is a parameter of these
statements, not a commitment of them.

**Why a time-varying radius could not have been used instead.** Item 51 needs one radius `lam` for
which `GevBound lam s G (F u)` holds at *every* `u` of the integration range `Set.uIoc t0 t` — the
Gevrey weight passes through `intervalIntegral.norm_integral_le_of_norm_le_const` precisely because
it is **constant in the integration variable**. `lam Pp ·` is strictly decreasing in time, so it
cannot be read at the running variable; a fixed value of it (or, as above, of a midpoint built from
it) is what the integral tolerates.

## Interval and regime

Every `d`; the graded Picard setup's own window `[t0 − r, t0 + r]` about an arbitrary base time
`t0`; the truncated multi-index range `multiIndexLeDeg d ⌊Pp.m⌋` on which `Limit.GevData` states the
data's envelopes; every radius `0 ≤ lam' < Pp.lam1`; the Gevrey exponent is `Pp.s`, which
`LDParameters` pins to `(1/3, 1]`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`, `eq:reg-profile` / `def:P15-eqn`, at
every truncated velocity moment; `IntakeTex/P10_density_volterra_reduction_pedantic.tex`,
`eq:P10-D-duhamel`, for the Duhamel identity item 35 supplies.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## Item 51 — the Gevrey weight passes inside a Duhamel integral -/

/-- **Blueprint item 51 — the Gevrey-weight analogue of the landed
`Limit.envBound_intervalIntegral`.**

    e^{λ⟨k,η⟩^{s}}‖∫_{t0}^{t} F(u)(k,η) du‖ ≤ G·|t − t0| .

The landed proof verbatim, with the polynomial weight `⟨k,η⟩^{q0}` replaced by
`e^{λ⟨k,η⟩^{s}}`. The **only** property of the weight that is used is that it is a constant in the
integration variable, which is why the Gevrey radius `λ` here must be one number and cannot be read
at the running time (see the module docstring).

The integration variable is bound as `u`: `s` is the Gevrey exponent in this file.

Faithfulness: exact. -/
theorem gevBound_intervalIntegral {lam s G t0 t : ℝ} {F : ℝ → MixedCoeffField d d}
    (hbound : ∀ u ∈ Set.uIoc t0 t, GevBound lam s G (F u))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Real.exp (lam * mixedBracket k η ^ s) * ‖∫ u in t0..t, F u k η‖ ≤ G * |t - t0| := by
  have hw0 : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  have hwc : ‖((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ)‖
      = Real.exp (lam * mixedBracket k η ^ s) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  have hpull : ((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * ∫ u in t0..t, F u k η
      = ∫ u in t0..t, ((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * F u k η :=
    (intervalIntegral.integral_const_mul _ _).symm
  have hkey : ‖∫ u in t0..t, ((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * F u k η‖
      ≤ G * |t - t0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [norm_mul, hwc]
    exact hbound u hu k η
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖∫ u in t0..t, F u k η‖
      = ‖((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * ∫ u in t0..t, F u k η‖ := by
        rw [norm_mul, hwc]
    _ = ‖∫ u in t0..t, ((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * F u k η‖ := by
        rw [hpull]
    _ ≤ G * |t - t0| := hkey

/-- The same bound for an increment `∫_{t'}^{t}` — the Gevrey twin of the landed
`Limit.envBound_intervalIntegral_sub`, inheriting its asymmetry: `hbound` is asked on
`Set.uIoc t' t` while the two integrability slots are at the base point `t0`.

Blueprint item 51's addendum. It is **not spent in this packet** (its consumer is the optional item
57, `Limit.enerModulus_picardLimit`, skipped here); it is landed with item 51 because it is the same
proof and because leaving the Gevrey side of the pair missing is what makes the two drift.

Faithfulness: exact. -/
theorem gevBound_intervalIntegral_sub {lam s G t0 : ℝ} {F : ℝ → MixedCoeffField d d} {t t' : ℝ}
    (hbound : ∀ u ∈ Set.uIoc t' t, GevBound lam s G (F u))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hint : IntervalIntegrable (fun u => F u k η) volume t0 t)
    (hint' : IntervalIntegrable (fun u => F u k η) volume t0 t') :
    Real.exp (lam * mixedBracket k η ^ s)
        * ‖(∫ u in t0..t, F u k η) - ∫ u in t0..t', F u k η‖ ≤ G * |t - t'| := by
  have hw0 : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  have hwc : ‖((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ)‖
      = Real.exp (lam * mixedBracket k η ^ s) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw0]
  have hsplit : (∫ u in t0..t, F u k η) - ∫ u in t0..t', F u k η = ∫ u in t'..t, F u k η :=
    intervalIntegral.integral_interval_sub_left hint hint'
  have hkey : ‖∫ u in t'..t, ((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * F u k η‖
      ≤ G * |t - t'| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    rw [norm_mul, hwc]
    exact hbound u hu k η
  have hpull : ((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * ∫ u in t'..t, F u k η
      = ∫ u in t'..t, ((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * F u k η :=
    (intervalIntegral.integral_const_mul _ _).symm
  rw [hsplit]
  calc Real.exp (lam * mixedBracket k η ^ s) * ‖∫ u in t'..t, F u k η‖
      = ‖((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * ∫ u in t'..t, F u k η‖ := by
        rw [norm_mul, hwc]
    _ = ‖∫ u in t'..t, ((Real.exp (lam * mixedBracket k η ^ s) : ℝ) : ℂ) * F u k η‖ := by
        rw [hpull]
    _ ≤ G * |t - t'| := hkey

/-! ## The equilibrium gradient's Gevrey envelope, uniform in the component -/

/-- **The Gevrey constant of the equilibrium's velocity gradient at total order `n`, at radius
`lam'`:**

    Γ^{grad}(s, λ, λ', n, G) = (((1/s)/(λ − λ'))^{1/s}·e^{−1/s} + n)·G .

The landed `Limit.gevBound_gradVCoeff` produces `(… + α_j)·G`, which depends on the component `j`;
`eq:reg-profile`'s background term needs one constant for all `j`, and `α_j ≤ |α|` supplies it. The
first summand is the price of the degree-one factor `η_j`, and it is the whole reason this file's
conclusion sits strictly below `λ₁`. -/
def gevGradConst (s lam lam' : ℝ) (n : ℕ) (G : ℝ) : ℝ :=
  ((1 / s / (lam - lam')) ^ (1 / s) * Real.exp (-(1 / s)) + (n : ℝ)) * G

theorem gevGradConst_nonneg {s lam lam' G : ℝ} (hs : 0 < s) (hlt : lam' < lam) (hG : 0 ≤ G)
    (n : ℕ) : 0 ≤ gevGradConst s lam lam' n G := by
  have hgap : (0 : ℝ) < lam - lam' := by linarith
  have hbase : (0 : ℝ) ≤ 1 / s / (lam - lam') := by positivity
  have hrp : (0 : ℝ) ≤ (1 / s / (lam - lam')) ^ (1 / s) := Real.rpow_nonneg hbase _
  have hexp : (0 : ℝ) ≤ Real.exp (-(1 / s)) := (Real.exp_pos _).le
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [gevGradConst]
  have : (0 : ℝ) ≤ (1 / s / (lam - lam')) ^ (1 / s) * Real.exp (-(1 / s)) + (n : ℝ) := by
    have := mul_nonneg hrp hexp
    linarith
  exact mul_nonneg this hG

/-- **The equilibrium's velocity gradient carries a Gevrey envelope at every radius below `λ₁`,
uniformly in the component** — `Limit.gevBound_gradVCoeff` off `Limit.GevData.hf0gev`, collapsed to
the total order.

`α − e_j` has total degree at most that of `α`, so it stays inside the truncated range
`multiIndexLeDeg d ⌊P.m⌋` on which `GevData` states its envelopes; that is the only thing the
truncation costs here.

**The exponent is `P.s`, the datum's**, while `hf0gev` is stated at the equilibrium's `P.sstar`:
`GevBound.mono_exponent_down` bridges the equilibrium's envelope down at the same radius and
constant (free, since `1 ≤ ⟨k,η⟩` and `P.s ≤ P.sstar`). This is the single point at which the
exempt equilibrium path enters the `P.s`-typed solution carrier.

Faithfulness: exact (helper; the labelled statement is item 49's, which consumes this). -/
theorem gevBound_gradVCoeff_total {P : LDParameters d} {Gf0 Gin : ℝ}
    {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} (GD : GevData d P Gf0 Gin f0 f_in)
    {lam' : ℝ} (hlt : lam' < P.lam1) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m)) (j : Fin d) :
    GevBound lam' P.s (gevGradConst P.s P.lam1 lam' (∑ i, α i) Gf0)
      (gradVCoeff f0 α j) := by
  have hs : (0 : ℝ) < P.s := by
    have h1 := P.hs_lo
    have h2 := P.hs
    linarith
  have hdeg : ∑ i, (α - Pi.single j 1 : Fin d → ℕ) i ≤ ∑ i, α i :=
    Finset.sum_le_sum fun i _ => Nat.sub_le _ _
  have hα' : (α - Pi.single j 1 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg]
    exact le_trans hdeg (mem_multiIndexLeDeg.mp hα)
  -- the equilibrium's envelope is stated at `P.sstar` (`ass:P07-f0`'s exponent, which stays);
  -- it bridges DOWN to the datum-side exponent `P.s` for free, at the same radius and constant
  have hlam1 : (0 : ℝ) ≤ P.lam1 := (lt_trans (lamInf_pos P) P.hlaminf1).le
  have hbase := gevBound_gradVCoeff (lam := P.lam1) (lam' := lam') (s := P.s) (G := Gf0)
    hlt hs α j ((GD.hf0gev α hα).mono_exponent_down hlam1 P.hs.le)
    ((GD.hf0gev _ hα').mono_exponent_down hlam1 P.hs.le)
  refine hbase.mono ?_
  have hG : (0 : ℝ) ≤ Gf0 := GD.Gf0_nonneg
  have hj : ((α j : ℕ) : ℝ) ≤ ((∑ i, α i : ℕ) : ℝ) :=
    Nat.cast_le.mpr
      (Finset.single_le_sum (f := fun i : Fin d => α i) (fun i _ => Nat.zero_le (α i))
        (Finset.mem_univ j))
  rw [gevGradConst]
  exact mul_le_mul_of_nonneg_right (by linarith) hG

/-! ## The Duhamel integrand's Gevrey envelope along a graded iterate -/

/-- **The Gevrey constant of `eq:reg-profile`'s right-hand side at order `α`, radius `lam'` and
absolute horizon `T`:**

    C_gev(α) = Σ^{gev}_ε(λ',s,T)·C_W·S₀·Γ^{grad}
             + Λ^{gev}_ε(λ',s,α)[β ↦ Σ_ε(0,T)·C_W·S₀·𝒟(T,ε,β)] .

This is exactly the constant `Limit.gevBound_regProfileRhs` produces once the graded class's own
data are substituted — the budget `Sh` read at the total order, and the Leibniz remainder at
`Limit.Nonlinear.GammaConst`, as in the landed polynomial
`Limit.RegIterHi.envBound_regProfileRhs_momentOf`. Every slot carrying a time is the **absolute**
horizon `T`; no elapsed factor appears here. -/
def gevRhsConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (lam s T C_W S0 G : ℝ) (Sh : ℕ → ℝ)
    (α : Fin d → ℕ) : ℝ :=
  shearEnvGevConst d hε lam s T * (C_W * S0 * G)
    + gevSepsMomentEnv d ε lam s α
        (fun β => shearEnvConst d hε 0 T
          * (C_W * S0 * dtSepsMomentEnv d T ε β (fun δ => Sh (∑ j, δ j))
              (Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1))))

theorem gevRhsConst_nonneg (d : ℕ) {ε lam s T C_W S0 G : ℝ} (hε : 0 < ε) (hT : 0 ≤ T)
    (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hG : 0 ≤ G) {Sh : ℕ → ℝ} (hSh : ∀ n, 0 ≤ Sh n)
    (α : Fin d → ℕ) : 0 ≤ gevRhsConst d hε lam s T C_W S0 G Sh α := by
  have hshear : (0 : ℝ) ≤ shearEnvGevConst d hε lam s T := shearEnvGevConst_nonneg d hε lam s T
  have hbudget : ∀ δ : Fin d → ℕ, (0 : ℝ) ≤ Sh (∑ j, δ j) := fun δ => hSh _
  have hterm : ∀ β : Fin d → ℕ, (0 : ℝ) ≤ shearEnvConst d hε 0 T
      * (C_W * S0 * dtSepsMomentEnv d T ε β (fun δ => Sh (∑ j, δ j))
          (Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1))) := by
    intro β
    have h1 : (0 : ℝ) ≤ shearEnvConst d hε 0 T := shearEnvConst_nonneg d hε 0 T
    have hR : (0 : ℝ) ≤ Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1) :=
      mul_nonneg (le_trans zero_le_one (Nonlinear.one_le_GammaConst d _)) (hSh _)
    have h2 : (0 : ℝ) ≤ dtSepsMomentEnv d T ε β (fun δ => Sh (∑ j, δ j))
        (Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1)) :=
      dtSepsMomentEnv_nonneg d hε hT β hbudget hR
    have h3 : (0 : ℝ) ≤ C_W * S0 := mul_nonneg hCW hS0
    exact mul_nonneg h1 (mul_nonneg h3 h2)
  have hsum : (0 : ℝ) ≤ gevSepsMomentEnv d ε lam s α
      (fun β => shearEnvConst d hε 0 T
        * (C_W * S0 * dtSepsMomentEnv d T ε β (fun δ => Sh (∑ j, δ j))
            (Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1)))) := by
    rw [gevSepsMomentEnv]
    refine Finset.sum_nonneg fun γ _ => ?_
    have h1 : (0 : ℝ) ≤ ((Nonlinear.multiChoose α γ : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ Hermite.hermiteSupConst γ * ε ^ (∑ j, γ j) :=
      mul_nonneg (Hermite.hermiteSupConst_nonneg γ) (pow_nonneg hε.le _)
    have h3 : (0 : ℝ) ≤ gaussGevConst (ε ^ 2 / 2) lam s := gaussGevConst_nonneg _ _ _
    have h4 := hterm (α - γ)
    positivity
  have hfirst : (0 : ℝ) ≤ shearEnvGevConst d hε lam s T * (C_W * S0 * G) :=
    mul_nonneg hshear (mul_nonneg (mul_nonneg hCW hS0) hG)
  rw [gevRhsConst]
  linarith

/-- **The Duhamel integrand's Gevrey envelope at order `α`, along any graded iterate of the setup's
own budget** — the Gevrey counterpart of the landed
`Limit.RegIterHi.envBound_regProfileRhs_momentOf`.

Item 49 (`Limit.gevBound_regProfileRhs`) at the graded class's data: the polynomial envelopes come
from `Limit.RegIterHi.henv`, the equilibrium gradient's Gevrey envelope from
`Limit.gevBound_gradVCoeff_total`, and the Leibniz remainder from the landed
`Limit.sepsMomentEnv_sub_single_le`. **The solution's own Gevrey envelope is not an input** — that
is §0.6b's mechanism, and it is what makes the a-posteriori upgrade an affine estimate rather than a
fixed point.

`|u| ≤ T` is reached from window membership by `Limit.abs_le_of_mem_window`, so the constant is at
the absolute horizon.

Faithfulness: exact (helper). -/
theorem gevBound_regProfileRhs_momentOf {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin L : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ}
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (GD : GevData d Pp Gf0 Gin f0 f_in) {lam' : ℝ} (hlam0 : 0 ≤ lam') (hlt : lam' < Pp.lam1)
    {c : ℝ → MixedCoeffField d d} (hc : RegIterHi q0 P.budget L t0 r c)
    {u : ℝ} (hu : u ∈ Set.Icc (t0 - r) (t0 + r)) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    GevBound lam' Pp.s
      (gevRhsConst d P.hbase.hε lam' Pp.s T C_W S0
        (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) P.budget α)
      (regProfileRhs ε W f0 u (momentOf c u) α) := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have huT : |u| ≤ T := abs_le_of_mem_window P.hbase.hwin hu
  have hb0 : EnvBound q0 S0 (momentOf c u 0) := by
    have h := hc.henv u hu 0
    rw [MomentData.sum_zero_multiIndex d, P.budget_zero] at h
    exact h
  have hR0 : ∀ γ : Fin d → ℕ,
      0 ≤ Nonlinear.GammaConst d (∑ j, γ j) * P.budget ((∑ j, γ j) - 1) := fun γ =>
    mul_nonneg (le_trans zero_le_one (Nonlinear.one_le_GammaConst d _)) (P.budget_nonneg _)
  have hR : ∀ (γ : Fin d → ℕ) (i : Fin d), γ i ≠ 0 →
      sepsMomentEnv d (γ - Pi.single i 1) (fun δ => P.budget (∑ j, δ j))
        ≤ Nonlinear.GammaConst d (∑ j, γ j) * P.budget ((∑ j, γ j) - 1) := fun γ i hi =>
    sepsMomentEnv_sub_single_le d P.budget_monotone P.budget_nonneg γ i hi
  have hg : ∀ j : Fin d,
      GevBound lam' Pp.s (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0)
        (gradVCoeff f0 α j) := fun j => gevBound_gradVCoeff_total GD hlt hα j
  have hmain := gevBound_regProfileRhs (d := d) (ε := ε) (lam := lam') (s := Pp.s) (q0 := q0)
    (S0 := S0) (G := gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) (C_W := C_W)
    (gamma := gamma) (t := u) (T := T) P.hbase.hε hs0 (s_le_one Pp) hlam0 P.hbase.hq0 huT
    P.hbase.hCW P.hbase.hgam W P.hbase.hW (S := fun δ => P.budget (∑ j, δ j))
    (R := fun γ => Nonlinear.GammaConst d (∑ j, γ j) * P.budget ((∑ j, γ j) - 1))
    (b := momentOf c u) (hc.henv u hu) hb0 hR0 hR α hg
  rw [gevRhsConst]
  exact hmain

/-! ## Item 50 — the constructed limit's velocity moments are Gevrey -/

/-- **Blueprint item 50 — the a-posteriori Gevrey upgrade of `Limit.picardLimitZero`'s velocity
moments**, at every window time and every truncated multi-index:

    e^{λ'⟨k,η⟩^{s}}‖a_α(t,k,η)‖ ≤ G_in + |t − t0|·C_gev(T, α) .

Item 35's Duhamel identity (`Limit.momentOf_picardLimitZero_duhamel`), the datum's own Gevrey
envelope at the **base time** (`Limit.GevData.hingev`, where `picardLimitZero` takes its datum),
and item 51 at the Gevrey weight on the integral of the right-hand side, whose envelope is
`Limit.gevBound_regProfileRhs_momentOf`.

**Affine in the elapsed time, no fixed point, no smallness** (§0.6b). `C_gev` is an absolute-horizon
constant and the factor multiplying it is the elapsed `|t − t0|`, *not* the absolute `|t|`.

⚠ **Radius: `lam'`, not `Pp.lam1`.** The blueprint states this item at the full radius; the
background term makes that unattainable, and the deviation is pre-approved and recorded on
`DEC-P20b-gevrey-gradient-radius`. The statement is quantified over **every** `0 ≤ lam' < Pp.lam1`
rather than committed to one value. **Layer G4 instantiates it at
`lam' := Limit.gevUpgradeRadius Pp τ = (3·Pp.lam1 + lam Pp τ)/4`**, not at the midpoint this
docstring first predicted, and item 52's literal surviving gap `(Pp.lam1 − lam Pp τ)/2` is the same
either way; the two radius hypotheses come free from the landed `LandauDamping.lam_lt_lam1` (at
`0 ≤ τ`) and `LandauDamping.lam_pos`. See the module docstring.

Faithfulness: exact apart from that disclosed radius change. -/
theorem gevBound_momentOf_picardLimitZero {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin : ℕ → ℝ}
    {W : LatticeVec d → ℂ} {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d}
    {Pp : LDParameters d} {Gf0 Gin : ℝ}
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (GD : GevData d Pp Gf0 Gin f0 f_in) {lam' : ℝ} (hlam0 : 0 ≤ lam') (hlt : lam' < Pp.lam1)
    {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor Pp.m)) :
    GevBound lam' Pp.s
      (Gin + |t - t0| * gevRhsConst d P.hbase.hε lam' Pp.s T C_W S0
        (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) P.budget α)
      (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) t α) := by
  have hs0 : (0 : ℝ) < Pp.s := by
    have h1 := Pp.hs_lo
    have h2 := Pp.hs
    linarith
  have hlim := regIterHi_picardLimitZero P
  -- the datum's Gevrey envelope, dropped from `λ₁` to the working radius
  have hin : GevBound lam' Pp.s Gin (f_in α) :=
    (GD.hingev α hα).mono_radius hlt.le hs0.le
  -- the integrand's Gevrey envelope, uniform on the integration range
  have hbound : ∀ u ∈ Set.uIoc t0 t,
      GevBound lam' Pp.s
        (gevRhsConst d P.hbase.hε lam' Pp.s T C_W S0
          (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) P.budget α)
        (regProfileRhs ε W f0 u
          (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) u) α) := fun u hu =>
    gevBound_regProfileRhs_momentOf P GD hlam0 hlt hlim
      (uIoc_subset_window P.hbase.hr ht hu) hα
  intro k η
  have hduh := momentOf_picardLimitZero_duhamel P ht α k η
  have hI := gevBound_intervalIntegral
    (F := fun u => regProfileRhs ε W f0 u
      (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) u) α) hbound k η
  have hw0 : (0 : ℝ) ≤ Real.exp (lam' * mixedBracket k η ^ Pp.s) := (Real.exp_pos _).le
  rw [hduh]
  calc Real.exp (lam' * mixedBracket k η ^ Pp.s)
        * ‖f_in α k η + ∫ u in t0..t,
            regProfileRhs ε W f0 u (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) u) α k η‖
      ≤ Real.exp (lam' * mixedBracket k η ^ Pp.s) * ‖f_in α k η‖
          + Real.exp (lam' * mixedBracket k η ^ Pp.s)
            * ‖∫ u in t0..t, regProfileRhs ε W f0 u
                (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) u) α k η‖ := by
        have hnorm := norm_add_le (f_in α k η)
          (∫ u in t0..t,
            regProfileRhs ε W f0 u (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) u) α k η)
        nlinarith [hw0, hnorm]
    _ ≤ Gin + |t - t0| * gevRhsConst d P.hbase.hε lam' Pp.s T C_W S0
          (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) P.budget α := by
        have h2 : Real.exp (lam' * mixedBracket k η ^ Pp.s)
            * ‖∫ u in t0..t,
                regProfileRhs ε W f0 u (momentOf (picardLimitZero ε W f0 t0 (f_in 0)) u) α k η‖
            ≤ |t - t0| * gevRhsConst d P.hbase.hε lam' Pp.s T C_W S0
                (gevGradConst Pp.s Pp.lam1 lam' (∑ i, α i) Gf0) P.budget α := by
          linarith [hI]
        have h1 := hin k η
        linarith

end

end Limit

end LandauDamping
