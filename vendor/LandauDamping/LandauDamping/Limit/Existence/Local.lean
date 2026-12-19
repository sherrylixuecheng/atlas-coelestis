import LandauDamping.Limit.Existence.Picard

/-!
# P20 Layers D and F — the Picard limit, the fixed point, and local existence for `eq:reg-profile`

Blueprint items 25–30, at `α = 0`. **This is the module that constructs a solution.** Before it,
nothing in this repository produced a non-trivial solution of `eq:reg-profile`: the two landed
witnesses (`Limit.regProfileSolution_zero`, `Limit.regProfileSolution_of_zeroMode`) are the zero
datum and the stationary spatially homogeneous family, both of which generate **no field at all**
(`Limit.fieldCoeff_eq_zero_of_homogeneous`), so the equation degenerates to `∂_t a = 0`.

## What is constructed, and on which equation

By blueprint §0.4 the `α = 0` component of `eq:reg-profile` is a **closed** equation in the single
field `t ↦ â_0(t)` — `Limit.regQuadMoment_zero` is unconditional and neither `regQuad` nor `regBg`
sees the family beyond its zeroth moment. `Limit.regProfileRhsZero` is that vector field and this
module solves

    ∂_t â_0(t, k, η) = −(𝓕_ε[â_0(t)]·(∇_v f⁰)_0)(k, η) − S_ε(𝓕_ε[â_0(t)]·𝒟ₜ S_ε â_0(t))(k, η) ,

pointwise in `(k, η)`, with `â_0(t0) = f̂^in_0`, on the two-sided window `[t0 − r, t0 + r]` about an
**arbitrary base time** `t0`. That is `Limit.RegProfileSolution.heqn` at `α = 0`, which the landed
module docstring of `Limit/Profile/Solution.lean` describes as `eq:reg-profile` "with **no**
conditionality at all".

## The contraction

`Limit.PicardSetup` bundles the hypotheses: the class radius `S` must absorb the datum plus the ball
estimate (`hball`), and the window radius must beat the Lipschitz constant (`hcontr`). Both are
smallness conditions on the **elapsed** radius `r` at fixed `ε` and fixed absolute horizon `T`, and
both are genuinely needed — the vector field is quadratic. The iteration is then geometric rather
than factorial: `θ = L(T)·r ≤ 1/2` gives `‖a^{(n+1)} − a^{(n)}‖_env ≤ C·θ^n`, which is all a *local*
existence statement needs.

## The two roles of a time, separated

⚠ **Base-time generalization (P20a Part A, GATE P20a-A branch (A-i)), disclosed.** `PicardSetup`
now carries three time parameters where the landed structure carried one:

* `t0` — the base time, free, no sign condition;
* `r` — the **window radius** (elapsed time), `0 ≤ r` (`hr`); the window is `[t0 − r, t0 + r]`;
* `T` — the **absolute horizon**, tied to the window by `hwin : |t0| + r ≤ T`.

`hball` reads `S_in + C_rhs(T)(S)·r ≤ S` and `hcontr` reads `L(T)(S,S)·r ≤ 1/2`: in each, the
*constant* is evaluated at the **absolute** `T` (because `eq:reg-profile` is non-autonomous through
the shear `η − s·ℓ`, so the envelope constants grow with `|s|`) while the *factor* is the
**elapsed** `r` (because the Duhamel integral contributes `C·|t − t0| ≤ C·r`). Keeping one parameter
for both roles would force the elapsed bound up to `2r` and confine the base point near `0`,
buying nothing — blueprint §0.1. The landed field `hT : 0 ≤ T` is now the *derived*
`Limit.PicardSetup.hT`. Every landed statement is the present one at `(t0, r, T) := (0, T, T)`,
since `|0| + T ≤ T`, so no fidelity verdict changes.

⚠ **Divergence from blueprint item 26, disclosed.** The blueprint asks for the factorial telescope
`(Lt)^n/n!` (its math-check (ii)). A geometric telescope is used instead: the factorial buys
convergence for *arbitrarily large* `T`, which is only useful for a **linear** equation, and this
equation is quadratic, so the elapsed radius is already restricted by `hball`. The conclusion — a
fixed point on the window `[t0 − r, t0 + r]` — is the same.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ q0`, every real base time `t0`, every `(r, T)` satisfying
`PicardSetup`, every `W` with `C_W > 0`, `γ ≥ 1`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:reg-profile` / `def:P15-eqn`
(`:257–279`). `IntakeTex/P10_density_volterra_reduction_pedantic.tex`: `eq:P10-D-duhamel` (`:1694`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The hypothesis bundle -/

/-- **The hypotheses of the `α = 0` Picard construction, bundled.**

Everything the contraction needs, in one object, so that the declarations below carry one hypothesis
instead of fifteen. The two non-trivial fields are the last two:

* `hball` — `S_in + C_rhs(T)(S)·r ≤ S`: the ball of radius `S` is preserved. `C_rhs` is quadratic in
  `S`, so this is a genuine restriction on the **elapsed** radius `r`.
* `hcontr` — `L(T)(S,S)·r ≤ 1/2`: the Duhamel map is a contraction on that ball.

In both, the constant is at the **absolute** horizon `T` and the factor is the **elapsed** radius
`r` — see the module docstring for why that separation is the whole content of the base-time
generalization.

Faithfulness: exact (a definition; no source label). -/
structure PicardSetup (d : ℕ) (ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ) (W : LatticeVec d → ℂ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) (c_in : MixedCoeffField d d) : Prop where
  /-- The regularization is positive. -/
  hε : 0 < ε
  /-- The Sobolev order of the envelope is nonnegative. -/
  hq0 : 0 ≤ q0
  /-- The window radius — the **elapsed** time — is nonnegative. -/
  hr : 0 ≤ r
  /-- **The window sits inside the absolute horizon.** This is the only tie between the elapsed
  radius `r` and the absolute horizon `T` at which the shear's envelope constants are evaluated;
  it replaces the landed `hT : 0 ≤ T`, which is now the derived `Limit.PicardSetup.hT`. -/
  hwin : |t0| + r ≤ T
  /-- The ball radius is nonnegative. -/
  hS : 0 ≤ S
  /-- `ass:P00-potential`'s amplitude is positive. -/
  hCW : 0 < C_W
  /-- `ass:P00-potential`'s decay exponent. -/
  hgam : 1 ≤ gamma
  /-- `ass:P00-potential`. -/
  hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma))
  /-- The equilibrium's envelope, one order above the solution's. -/
  hf0 : EnvBound (q0 + 1) Sf0 (f0 0)
  /-- Nonnegativity of the equilibrium's envelope constant. -/
  hSf0 : 0 ≤ Sf0
  /-- Continuity of the equilibrium's velocity fibres. -/
  hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)
  /-- The datum's envelope. -/
  hin : EnvBound q0 Sin c_in
  /-- Continuity of the datum's velocity fibres. -/
  hincont : ∀ m : LatticeVec d, Continuous (c_in m)
  /-- **The ball condition** — absolute constant, elapsed factor. -/
  hball : Sin + rhsEnvConst d hε q0 T C_W Sf0 S * r ≤ S
  /-- **The contraction condition** — absolute constant, elapsed factor. -/
  hcontr : rhsLipEnvConst d hε q0 T C_W Sf0 S S * r ≤ 1 / 2

namespace PicardSetup

variable {ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ} {W : LatticeVec d → ℂ}
  {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}

/-- The absolute horizon is nonnegative — **derived** from `hwin` and `hr`, where the landed
`PicardSetup` assumed it as a field. -/
theorem hT (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) : 0 ≤ T :=
  le_trans (add_nonneg (abs_nonneg t0) P.hr) P.hwin

/-- The base time lies in its own window. One token at the ~20 call sites that used to read
`⟨by linarith [P.hT], P.hT⟩`. -/
theorem base_mem (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    t0 ∈ Set.Icc (t0 - r) (t0 + r) := base_mem_window P.hr

/-- Every time in the window obeys the absolute bound the shear constants are stated at. One token
at the call sites that used to read `abs_le.mpr ⟨hs.1, hs.2⟩`. -/
theorem abs_le_of_mem (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) : |t| ≤ T := abs_le_of_mem_window P.hwin ht

/-- **A setup shrinks freely in the elapsed radius, at the same absolute horizon.**

Both smallness conditions have the shape "absolute constant times elapsed factor", and the constant
is nonnegative, so decreasing `r` only makes them easier. This is exactly what the base-time /
absolute-horizon separation buys: at a single `T` the constants are *fixed*, so a shorter window is
admissible without re-deriving any monotonicity in the horizon.

Used by the chained-uniqueness induction (`Limit.duhamel_unique_long`), whose last step must fit a
window inside `[−ρ, ρ]` and therefore uses a radius smaller than the uniform step length. -/
theorem mono_radius (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) {r' : ℝ}
    (hr' : 0 ≤ r') (hle : r' ≤ r) :
    PicardSetup d ε q0 t0 r' T Sin Sf0 S C_W gamma W f0 c_in where
  hε := P.hε
  hq0 := P.hq0
  hr := hr'
  hwin := by
    have h := P.hwin
    linarith
  hS := P.hS
  hCW := P.hCW
  hgam := P.hgam
  hW := P.hW
  hf0 := P.hf0
  hSf0 := P.hSf0
  hf0cont := P.hf0cont
  hin := P.hin
  hincont := P.hincont
  hball := by
    have hC : (0 : ℝ) ≤ rhsEnvConst d P.hε q0 T C_W Sf0 S :=
      rhsEnvConst_nonneg d P.hε P.hT P.hCW.le P.hSf0 P.hS
    have h := P.hball
    have hmul : rhsEnvConst d P.hε q0 T C_W Sf0 S * r'
        ≤ rhsEnvConst d P.hε q0 T C_W Sf0 S * r := mul_le_mul_of_nonneg_left hle hC
    linarith
  hcontr := by
    have hL : (0 : ℝ) ≤ rhsLipEnvConst d P.hε q0 T C_W Sf0 S S :=
      rhsLipEnvConst_nonneg d P.hε P.hT P.hCW.le P.hSf0 P.hS P.hS
    have h := P.hcontr
    have hmul : rhsLipEnvConst d P.hε q0 T C_W Sf0 S S * r'
        ≤ rhsLipEnvConst d P.hε q0 T C_W Sf0 S S * r := mul_le_mul_of_nonneg_left hle hL
    linarith

/-- The ball constant of the setup, `C_rhs(T)(S)` — **absolute** role, evaluated at `T`. -/
def ballConst (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) : ℝ :=
  rhsEnvConst d P.hε q0 T C_W Sf0 S

/-- The Lipschitz constant of the setup, `L(T)(S, S)` — **absolute** role, evaluated at `T`. -/
def lipConst (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) : ℝ :=
  rhsLipEnvConst d P.hε q0 T C_W Sf0 S S

theorem ballConst_nonneg (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    0 ≤ P.ballConst :=
  rhsEnvConst_nonneg d P.hε P.hT P.hCW.le P.hSf0 P.hS

theorem lipConst_nonneg (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    0 ≤ P.lipConst :=
  rhsLipEnvConst_nonneg d P.hε P.hT P.hCW.le P.hSf0 P.hS P.hS

theorem sin_nonneg (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) : 0 ≤ Sin :=
  P.hin.nonneg

theorem sin_le (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) : Sin ≤ S := by
  have h := P.hball
  have h2 : (0 : ℝ) ≤ P.ballConst * r := mul_nonneg P.ballConst_nonneg P.hr
  rw [ballConst] at h2
  linarith

/-- The contraction ratio, `θ = L(T)·r` — absolute constant, **elapsed** factor. -/
def theta (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) : ℝ := P.lipConst * r

theorem theta_nonneg (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    0 ≤ P.theta := mul_nonneg P.lipConst_nonneg P.hr

theorem theta_le_half (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    P.theta ≤ 1 / 2 := by
  rw [theta, lipConst]
  exact P.hcontr

theorem theta_lt_one (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    P.theta < 1 := lt_of_le_of_lt P.theta_le_half (by norm_num)

theorem one_sub_theta_pos (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) :
    0 < 1 - P.theta := by
  have := P.theta_lt_one
  linarith

end PicardSetup

/-! ## Item 25 — every Picard iterate is in the class -/

/-- **Blueprint item 25 at `α = 0`.** Induction off `Limit.regIterZero_duhamelMapZero`; the base
case is the constant-in-time datum, whose three fields are `hin` (widened to the ball radius by
`PicardSetup.sin_le`), the trivial Lipschitz bound at a constant family, and `hincont`. -/
theorem picardIterZero_mem_class {ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) (n : ℕ) :
    RegIterZero q0 S P.ballConst t0 r (picardIterZero ε W f0 t0 c_in n) := by
  induction n with
  | zero =>
      refine ⟨fun t _ => P.hin.mono P.sin_le, ?_, fun t _ k => P.hincont k⟩
      intro t _ t' _ k η
      have hzero : (picardIterZero ε W f0 t0 c_in 0 t - picardIterZero ε W f0 t0 c_in 0 t') k η
          = 0 := by
        have h1 : (picardIterZero ε W f0 t0 c_in 0 t - picardIterZero ε W f0 t0 c_in 0 t') k η
            = c_in k η - c_in k η := rfl
        rw [h1, sub_self]
      rw [hzero, norm_zero, mul_zero]
      exact mul_nonneg P.ballConst_nonneg (abs_nonneg _)
  | succ n ih =>
      rw [picardIterZero_succ]
      exact regIterZero_duhamelMapZero P.hε P.hq0 P.hr P.hwin P.hCW P.hgam W P.hW P.hf0 P.hSf0
        P.hf0cont P.hin P.hincont ih P.hball le_rfl

/-! ## Item 26 — the geometric telescope -/

/-- The step-`0` increment: `a^{(1)}(t) − a^{(0)}(t) = ∫_{t0}^t R_ε[f⁰](s, f̂^in_0) ds`, bounded by
the **elapsed** radius times the absolute ball constant. -/
theorem picardIterZero_diff_zero {ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) :
    EnvBound q0 (P.ballConst * r)
      (picardIterZero ε W f0 t0 c_in 1 t - picardIterZero ε W f0 t0 c_in 0 t) := by
  have helap : |t - t0| ≤ r := abs_sub_base_le_of_mem_window ht
  have hcls := picardIterZero_mem_class P 0
  have hFb : ∀ s ∈ Set.Icc (t0 - r) (t0 + r),
      EnvBound q0 P.ballConst
        (regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in 0 s)) := by
    intro s hs
    rw [PicardSetup.ballConst]
    exact envBound_regProfileRhsZero P.hε P.hq0 (P.abs_le_of_mem hs) P.hSf0 P.hCW P.hgam
      W P.hW P.hf0 (hcls.henv s hs)
  intro k η
  have hval : (picardIterZero ε W f0 t0 c_in 1 t - picardIterZero ε W f0 t0 c_in 0 t) k η
      = ∫ s in t0..t,
          regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in 0 s) k η := by
    have h1 : (picardIterZero ε W f0 t0 c_in 1 t - picardIterZero ε W f0 t0 c_in 0 t) k η
        = (c_in k η
            + ∫ s in t0..t,
                regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in 0 s) k η)
          - c_in k η := rfl
    rw [h1]
    ring
  rw [hval]
  refine le_trans (envBound_intervalIntegral
    (fun s hs => hFb s (uIoc_subset_window P.hr ht hs)) k η) ?_
  exact mul_le_mul_of_nonneg_left helap P.ballConst_nonneg

/-- **Blueprint item 26 at `α = 0`, geometric form.** Induction: the increment of the Duhamel map is
the integral of the difference of the vector field, so the Lipschitz estimate
`Limit.envBound_regProfileRhsZero_sub` contracts by `θ = L(T)·r` at each step. -/
theorem picardIterZero_diff_env {ε q0 t0 r T Sin Sf0 S C_W gamma : ℝ} {W : LatticeVec d → ℂ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} {c_in : MixedCoeffField d d}
    (P : PicardSetup d ε q0 t0 r T Sin Sf0 S C_W gamma W f0 c_in) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (t0 - r) (t0 + r)) :
    EnvBound q0 (P.ballConst * r * P.theta ^ n)
      (picardIterZero ε W f0 t0 c_in (n + 1) t - picardIterZero ε W f0 t0 c_in n t) := by
  induction n generalizing t with
  | zero =>
      simpa using picardIterZero_diff_zero P ht
  | succ n ih =>
      have helap : |t - t0| ≤ r := abs_sub_base_le_of_mem_window ht
      have hclsn := picardIterZero_mem_class P n
      have hclsn1 := picardIterZero_mem_class P (n + 1)
      -- the integrand's Lipschitz envelope
      have hGb : ∀ s ∈ Set.Icc (t0 - r) (t0 + r), EnvBound q0
          (P.lipConst * (P.ballConst * r * P.theta ^ n))
          (fun k η => regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in (n + 1) s) k η
            - regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η) := by
        intro s hs k η
        rw [PicardSetup.lipConst]
        exact envBound_regProfileRhsZero_sub P.hε P.hq0 (P.abs_le_of_mem hs) P.hSf0 P.hCW
          P.hgam W P.hW P.hf0 (hclsn1.henv s hs) (hclsn.henv s hs) (ih hs)
          (fun m => hclsn1.aemeas hs m) (fun m => hclsn.aemeas hs m) k η
      intro k η
      have hi1 := intervalIntegrable_regProfileRhsZero P.hε P.hq0 P.hr W hclsn1 P.hf0cont k η ht
      have hi0 := intervalIntegrable_regProfileRhsZero P.hε P.hq0 P.hr W hclsn P.hf0cont k η ht
      have hval : (picardIterZero ε W f0 t0 c_in (n + 2) t
            - picardIterZero ε W f0 t0 c_in (n + 1) t) k η
          = ∫ s in t0..t,
              (regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in (n + 1) s) k η
                - regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η) := by
        have h1 : (picardIterZero ε W f0 t0 c_in (n + 2) t
              - picardIterZero ε W f0 t0 c_in (n + 1) t) k η
            = (c_in k η
                + ∫ s in t0..t,
                    regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in (n + 1) s) k η)
              - (c_in k η
                + ∫ s in t0..t,
                    regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η) := rfl
        rw [h1, intervalIntegral.integral_sub hi1 hi0]
        ring
      rw [hval]
      have hstep := envBound_intervalIntegral
        (F := fun s => fun k η =>
          regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in (n + 1) s) k η
            - regProfileRhsZero ε W f0 s (picardIterZero ε W f0 t0 c_in n s) k η)
        (fun s hs => hGb s (uIoc_subset_window P.hr ht hs)) k η
      refine le_trans hstep ?_
      have hD0 : (0 : ℝ) ≤ P.ballConst * r * P.theta ^ n := by
        have h1 := P.ballConst_nonneg
        have h2 := P.hr
        have h3 : (0 : ℝ) ≤ P.theta ^ n := pow_nonneg P.theta_nonneg n
        positivity
      have habs : P.lipConst * (P.ballConst * r * P.theta ^ n) * |t - t0|
          ≤ P.lipConst * (P.ballConst * r * P.theta ^ n) * r :=
        mul_le_mul_of_nonneg_left helap (mul_nonneg P.lipConst_nonneg hD0)
      refine le_trans habs (le_of_eq ?_)
      rw [PicardSetup.theta, pow_succ]
      ring

/-! ## The setup is satisfiable, so nothing downstream is vacuous -/

/-- **`Limit.PicardSetup` has inhabitants at every admissible datum and at every base time, with a
window radius `r > 0` that depends only on `(ε, q0, T, C_W, S_{f⁰}, S_in)` — not on the base point
and not on the datum.**

`run_acceleration.md` §7's requirement: the hypothesis bundle of a construction must be shown
non-vacuous, or the construction proves nothing. Take the ball radius `S := S_in + 1`; the two
constants are evaluated at the **fixed absolute horizon** `T`, giving numbers `C₁`, `L₁`, and

    r := min 1 (min (1/(C₁+1)) (1/(2(L₁+1))))

satisfies both smallness conditions. **No monotonicity step is needed** — the landed proof evaluated
the constants at `T = 1` and coarsened with `Limit.rhsEnvConst_le_of_le`; here they already sit at
`T`. (`max 0` is taken so that the choice of `r` is legitimate without assuming `0 ≤ T`; at `T < 0`
the inner quantifier is vacuous anyway, since `|t0| + r ≤ T` is unsatisfiable for `r > 0`.)

**The quantifier order is `∃ r, ∀ t0`, never `∀ t0, ∃ r`** — `AGENTS.md`'s constants-uniform-by-type
rule, and the order of `AnalysisBase.AbstractODE.UniformLocalExistence`. That uniformity is what a
continuation induction consumes: a step length that does not shrink as the base point moves.

⚠ Degenerate parameters (`run_acceleration.md` §8.4). At `T := 0` the inner `∀` is vacuous — no
`t0` satisfies `|t0| + r ≤ 0` with `r > 0` — so the statement is true but says nothing, which is why
every consumer passes a `T` strictly larger than the base times it needs. At `d := 0` all shear
constants vanish through the `(d : ℝ)` factor, so `r = 1` works and the conclusion is genuine, but
the equation itself is degenerate.

Faithfulness: exact — an inhabitation statement for the setup, in the `∃ δ(R), ∀ t₀` quantifier
order of `AnalysisBase.AbstractODE.UniformLocalExistence`. -/
theorem exists_picardSetup {ε q0 Sin Sf0 C_W gamma T : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hSf0 : 0 ≤ Sf0) (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) (hSin : 0 ≤ Sin) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t0 : ℝ, |t0| + r ≤ T →
      ∀ c_in : MixedCoeffField d d, EnvBound q0 Sin c_in →
        (∀ m : LatticeVec d, Continuous (c_in m)) →
        PicardSetup d ε q0 t0 r T Sin Sf0 (Sin + 1) C_W gamma W f0 c_in := by
  have hS0 : (0 : ℝ) ≤ Sin + 1 := by linarith
  set C1 := max 0 (rhsEnvConst d hε q0 T C_W Sf0 (Sin + 1)) with hC1def
  set L1 := max 0 (rhsLipEnvConst d hε q0 T C_W Sf0 (Sin + 1) (Sin + 1)) with hL1def
  have hC10 : (0 : ℝ) ≤ C1 := le_max_left _ _
  have hL10 : (0 : ℝ) ≤ L1 := le_max_left _ _
  have hCle : rhsEnvConst d hε q0 T C_W Sf0 (Sin + 1) ≤ C1 := le_max_right _ _
  have hLle : rhsLipEnvConst d hε q0 T C_W Sf0 (Sin + 1) (Sin + 1) ≤ L1 := le_max_right _ _
  set r := min 1 (min (1 / (C1 + 1)) (1 / (2 * (L1 + 1)))) with hrdef
  have hr0 : (0 : ℝ) < r := by
    rw [hrdef]
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · positivity
    · positivity
  have hr1 : r ≤ 1 := by
    rw [hrdef]
    exact min_le_left _ _
  have hball : Sin + rhsEnvConst d hε q0 T C_W Sf0 (Sin + 1) * r ≤ Sin + 1 := by
    have hrle : r ≤ 1 / (C1 + 1) := by
      rw [hrdef]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have h1 : rhsEnvConst d hε q0 T C_W Sf0 (Sin + 1) * r ≤ C1 * r :=
      mul_le_mul_of_nonneg_right hCle hr0.le
    have h2 : C1 * r ≤ C1 * (1 / (C1 + 1)) := mul_le_mul_of_nonneg_left hrle hC10
    have h3 : C1 * (1 / (C1 + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by linarith : (0 : ℝ) < C1 + 1)]
      linarith
    linarith
  have hcontr : rhsLipEnvConst d hε q0 T C_W Sf0 (Sin + 1) (Sin + 1) * r ≤ 1 / 2 := by
    have hrle : r ≤ 1 / (2 * (L1 + 1)) := by
      rw [hrdef]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : rhsLipEnvConst d hε q0 T C_W Sf0 (Sin + 1) (Sin + 1) * r ≤ L1 * r :=
      mul_le_mul_of_nonneg_right hLle hr0.le
    have h2 : L1 * r ≤ L1 * (1 / (2 * (L1 + 1))) := mul_le_mul_of_nonneg_left hrle hL10
    have h3 : L1 * (1 / (2 * (L1 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (L1 + 1))]
      linarith
    linarith
  refine ⟨r, hr0, hr1, fun t0 hwin c_in hin hincont => ?_⟩
  exact ⟨hε, hq0, hr0.le, hwin, hS0, hCW, hgam, hW, hf0, hSf0, hf0cont, hin, hincont,
    hball, hcontr⟩

/-- **The landed base-time-`0` inhabitation statement, recovered.**

`Limit.exists_picardSetup` at `t0 = 0` with the absolute horizon taken equal to the window radius,
so that the constants are evaluated exactly where the window ends. The monotonicity of both
constants in the horizon (`Limit.rhsEnvConst_le_of_le`, `Limit.rhsLipEnvConst_le_of_le`) is what
lets them be pinned at `T = 1` and then coarsened, which is why this corollary is proved directly
rather than by specializing the base-point-uniform statement.

Faithfulness: exact (an inhabitation statement; no source label). -/
theorem exists_picardSetup_zero {ε q0 Sin Sf0 C_W gamma : ℝ} (hε : 0 < ε) (hq0 : 0 ≤ q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hSf0 : 0 ≤ Sf0) (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    {c_in : MixedCoeffField d d} (hin : EnvBound q0 Sin c_in)
    (hincont : ∀ m : LatticeVec d, Continuous (c_in m)) :
    ∃ T : ℝ, 0 < T ∧ PicardSetup d ε q0 0 T T Sin Sf0 (Sin + 1) C_W gamma W f0 c_in := by
  have hSin0 : (0 : ℝ) ≤ Sin := hin.nonneg
  have hS0 : (0 : ℝ) ≤ Sin + 1 := by linarith
  set C1 := rhsEnvConst d hε q0 1 C_W Sf0 (Sin + 1) with hC1def
  set L1 := rhsLipEnvConst d hε q0 1 C_W Sf0 (Sin + 1) (Sin + 1) with hL1def
  have hC10 : (0 : ℝ) ≤ C1 := by
    rw [hC1def]
    exact rhsEnvConst_nonneg d hε zero_le_one hCW.le hSf0 hS0
  have hL10 : (0 : ℝ) ≤ L1 := by
    rw [hL1def]
    exact rhsLipEnvConst_nonneg d hε zero_le_one hCW.le hSf0 hS0 hS0
  set T := min 1 (min (1 / (C1 + 1)) (1 / (2 * (L1 + 1)))) with hTdef
  have hT0 : (0 : ℝ) < T := by
    rw [hTdef]
    refine lt_min zero_lt_one (lt_min ?_ ?_)
    · positivity
    · positivity
  have hT1 : T ≤ 1 := by
    rw [hTdef]
    exact min_le_left _ _
  have hwin : |(0 : ℝ)| + T ≤ T := by
    rw [abs_zero]
    linarith
  refine ⟨T, hT0, ?_⟩
  refine ⟨hε, hq0, hT0.le, hwin, hS0, hCW, hgam, hW, hf0, hSf0, hf0cont, hin, hincont, ?_, ?_⟩
  · have hmono : rhsEnvConst d hε q0 T C_W Sf0 (Sin + 1) ≤ C1 := by
      rw [hC1def]
      exact rhsEnvConst_le_of_le d hε hq0 hT0.le hT1 hCW.le hSf0 hS0
    have hTle : T ≤ 1 / (C1 + 1) := by
      rw [hTdef]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hkey : rhsEnvConst d hε q0 T C_W Sf0 (Sin + 1) * T ≤ 1 := by
      have h1 : rhsEnvConst d hε q0 T C_W Sf0 (Sin + 1) * T ≤ C1 * (1 / (C1 + 1)) :=
        mul_le_mul hmono hTle hT0.le hC10
      have h2 : C1 * (1 / (C1 + 1)) ≤ 1 := by
        rw [mul_one_div, div_le_one (by linarith : (0 : ℝ) < C1 + 1)]
        linarith
      linarith
    linarith
  · have hmono : rhsLipEnvConst d hε q0 T C_W Sf0 (Sin + 1) (Sin + 1) ≤ L1 := by
      rw [hL1def]
      exact rhsLipEnvConst_le_of_le d hε hq0 hT0.le hT1 hCW.le hSf0 hS0 hS0
    have hTle : T ≤ 1 / (2 * (L1 + 1)) := by
      rw [hTdef]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    have h1 : rhsLipEnvConst d hε q0 T C_W Sf0 (Sin + 1) (Sin + 1) * T
        ≤ L1 * (1 / (2 * (L1 + 1))) := mul_le_mul hmono hTle hT0.le hL10
    have h2 : L1 * (1 / (2 * (L1 + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (L1 + 1))]
      linarith
    linarith

end

end Limit

end LandauDamping
