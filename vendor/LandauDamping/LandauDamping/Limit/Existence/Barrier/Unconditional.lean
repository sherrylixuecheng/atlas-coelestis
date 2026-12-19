import LandauDamping.Limit.Existence.Barrier.Main

/-!
# P20 barrier — the order-`0` estimate discharged: global existence with **no** barrier hypothesis

The closing file of the P20 order-`0` barrier packet. `Limit/Existence/Continuation.lean`'s headline
`Limit.exists_global_regProfileRhsZeroSolution_of_barrier` produces a global solution of
`eq:reg-profile` at `α = 0` *given* a horizon-graded a-priori barrier;
`Limit/Existence/Barrier/Main.lean`'s `Limit.barrier_regProfileRhsZero` *proves* that barrier, at
`Limit.barrierConst` built from the datum alone. This file composes them, and the composition is the
concrete evidence that `MATH-P20-apriori-barrier`'s order-`0` form is genuinely discharged rather
than merely asserted: `Limit.exists_global_regProfileRhsZeroSolution_unconditional` carries **no**
barrier hypothesis at all.

## The one piece of glue: the barrier must be a *monotone function on all of `ℝ`*

`hbarrier`'s grading `B : ℝ → ℝ` is asked to be `Monotone`, i.e. on all of `ℝ`, while
`Limit.barrierConst d hε q0 σ …` is monotone in `σ` only for `σ ≥ 0` — below `0` its `(1 + σ)`
streaming factor changes sign and `Limit.shearEnvConst` turns around, because
`Limit.regModeWeight` grows with `|σ|`. Since `hbarrier` is applied only at `σ ≥ 0` and the
conclusion is read only at `(Limit.glueIndex t : ℝ) ≥ 0`, the values below `0` are irrelevant, and
the honest fix is the clamp

    Limit.barrierGrade … σ  =  Limit.barrierConst … (max σ 0) … ,

which is globally monotone, agrees with `barrierConst` on `[0, ∞)`, and takes the datum's own
envelope `S_in` at `σ = 0`. Nothing in the estimate is weakened by the clamp: the conclusion below
is stated at `barrierConst` itself.

## What is proved, precisely, and what is not

The theorem is *unconditional in the barrier*, at `α = 0`. It still carries: the standing `α = 0`
restriction (`DEC-P20-moment-construction`), the threshold `q₀ > d`
(`MATH-P20-barrier-q0-threshold`), and item 7's conjugate-symmetry hypotheses on `Ŵ`, on the
equilibrium and on the datum (`MATH-P08-Wreal`) — the solution's own conjugate symmetry is proved,
not assumed. The **graded** (`Hi`) and Gevrey chains still carry `hbarrierHi`; nothing here closes
those (`MATH-P20-apriori-barrier`, `DEC-P20-barrier-horizon-uniform`).

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `prop:P00-continuation` /
`eq:P00-continuation` — the continuation criterion, here composed with the continuation induction so
that its `T_ε^max = ∞` conclusion is reached with no hypothesis left over. (There is no separate
global-existence label in that source: `prop:P00-local` is the local half and
`prop:P00-continuation` is what upgrades it, exactly as here.)
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## The constants of `eq:P00-continuation` grow with the horizon

Each is a product of nonnegative factors, every one of which is monotone in `σ` on `[0, ∞)`; the
root of the induction is `Limit.shearEnvConst`, monotone because `Limit.regModeWeight` is.
Everything below is stated on `[0, ∞)` and **only** there — see the module docstring for why the
global grading is the clamped `Limit.barrierGrade` rather than `Limit.barrierConst` itself. -/

/-- **The shear constant grows with the horizon**, on `[0, ∞)`: `Limit.shearEnvConst_le_of_abs_le`
with `|σ| = σ`.

Interval and regime: `0 ≤ σ ≤ σ'`; every `d`, every `0 < ε`, every `0 ≤ q₀`.

Faithfulness: exact (helper). -/
theorem shearEnvConst_mono_of_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 σ σ' : ℝ} (hq0 : 0 ≤ q0)
    (hσ : 0 ≤ σ) (hle : σ ≤ σ') :
    shearEnvConst d hε q0 σ ≤ shearEnvConst d hε q0 σ' :=
  shearEnvConst_le_of_abs_le d hε hq0 (by rw [abs_of_nonneg hσ]; exact hle)

/-- **The `L²` growth rate of `eq:P00-L2-growth` grows with the horizon**, on `[0, ∞)`: it is
`√(bracket mass)·Σ_ε(q₀,σ)·C_fld·S_{f⁰}`, and only `Σ_ε` moves.

Interval and regime: `0 ≤ σ ≤ σ'`; every `d`, every `0 < ε`, every `0 ≤ q₀`, `C_W ≥ 0`,
`S_{f⁰} ≥ 0`.

Faithfulness: exact (helper). -/
theorem l2GrowthRate_mono_of_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 σ σ' C_W gamma Sf0 : ℝ}
    (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hσ : 0 ≤ σ) (hle : σ ≤ σ') :
    l2GrowthRate d hε q0 σ C_W gamma Sf0 ≤ l2GrowthRate d hε q0 σ' C_W gamma Sf0 := by
  have hK : (0 : ℝ) ≤ Real.sqrt (bracketMass d q0) := Real.sqrt_nonneg _
  have hC0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma := regFieldL2Const_nonneg d hε hCW gamma
  have hSig : shearEnvConst d hε q0 σ ≤ shearEnvConst d hε q0 σ' :=
    shearEnvConst_mono_of_nonneg d hε hq0 hσ hle
  rw [l2GrowthRate, l2GrowthRate]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hSig (mul_nonneg hC0 hSf0)) hK

/-- **The horizon's `L²` budget grows with the horizon**, on `[0, ∞)`: `N̄(σ) = N_in·exp(κ(σ)·σ)`
with `κ` nonnegative and monotone.

Interval and regime: `0 ≤ σ ≤ σ'`; every `d`, every `0 < ε`, every `0 ≤ q₀`, `C_W ≥ 0`,
`S_{f⁰} ≥ 0`, `N_in ≥ 0`.

Faithfulness: exact (helper). -/
theorem barrierL2Bound_mono_of_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {q0 σ σ' C_W gamma Sf0 Nin : ℝ} (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0)
    (hNin : 0 ≤ Nin) (hσ : 0 ≤ σ) (hle : σ ≤ σ') :
    barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin ≤ barrierL2Bound d hε q0 σ' C_W gamma Sf0 Nin := by
  have hκ : l2GrowthRate d hε q0 σ C_W gamma Sf0 ≤ l2GrowthRate d hε q0 σ' C_W gamma Sf0 :=
    l2GrowthRate_mono_of_nonneg d hε hq0 hCW hSf0 hσ hle
  have hκ' : (0 : ℝ) ≤ l2GrowthRate d hε q0 σ' C_W gamma Sf0 :=
    l2GrowthRate_nonneg d hε hCW hSf0
  have harg : l2GrowthRate d hε q0 σ C_W gamma Sf0 * σ
      ≤ l2GrowthRate d hε q0 σ' C_W gamma Sf0 * σ' := mul_le_mul hκ hle hσ hκ'
  rw [barrierL2Bound, barrierL2Bound]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr harg) hNin

/-- **The forcing of `eq:P00-Y-ode` grows with the horizon**, on `[0, ∞)`:
`a(σ) = Σ_ε(q₀,σ)·C_fld·N̄(σ)·S_{f⁰}`, a product of nonnegative monotone factors.

Interval and regime: `0 ≤ σ ≤ σ'`; every `d`, every `0 < ε`, every `0 ≤ q₀`, `C_W ≥ 0`,
`S_{f⁰} ≥ 0`, `N_in ≥ 0`.

Faithfulness: exact (helper). -/
theorem barrierForcing_mono_of_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {q0 σ σ' C_W gamma Sf0 Nin : ℝ} (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0)
    (hNin : 0 ≤ Nin) (hσ : 0 ≤ σ) (hle : σ ≤ σ') :
    barrierForcing d hε q0 σ C_W gamma Sf0 Nin ≤ barrierForcing d hε q0 σ' C_W gamma Sf0 Nin := by
  have hC0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma := regFieldL2Const_nonneg d hε hCW gamma
  have hSig : shearEnvConst d hε q0 σ ≤ shearEnvConst d hε q0 σ' :=
    shearEnvConst_mono_of_nonneg d hε hq0 hσ hle
  have hSig' : (0 : ℝ) ≤ shearEnvConst d hε q0 σ' := shearEnvConst_nonneg d hε q0 σ'
  have hN : barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin
      ≤ barrierL2Bound d hε q0 σ' C_W gamma Sf0 Nin :=
    barrierL2Bound_mono_of_nonneg d hε hq0 hCW hSf0 hNin hσ hle
  have hN0 : (0 : ℝ) ≤ barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin :=
    barrierL2Bound_nonneg d hε hNin
  have hinner : regFieldL2Const d hε C_W gamma * barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin * Sf0
      ≤ regFieldL2Const d hε C_W gamma * barrierL2Bound d hε q0 σ' C_W gamma Sf0 Nin * Sf0 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC0) hSf0
  have hinner0 : (0 : ℝ)
      ≤ regFieldL2Const d hε C_W gamma * barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin * Sf0 :=
    mul_nonneg (mul_nonneg hC0 hN0) hSf0
  rw [barrierForcing, barrierForcing, rhsLinForcing, rhsLinForcing]
  exact mul_le_mul hSig hinner hinner0 hSig'

/-- **The rate of `eq:P00-Y-ode` grows with the horizon**, on `[0, ∞)`:
`b(σ) = Σ_ε(q₀,σ)·C_fld·N̄(σ)·(1+σ)·ε⁻¹`, a product of nonnegative monotone factors — the streaming
factor `(1 + σ)` is the one that would turn around below `−1`, which is why this is stated on
`[0, ∞)` only.

Interval and regime: `0 ≤ σ ≤ σ'`; every `d`, every `0 < ε`, every `0 ≤ q₀`, `C_W ≥ 0`,
`S_{f⁰} ≥ 0`, `N_in ≥ 0`.

Faithfulness: exact (helper). -/
theorem barrierRate_mono_of_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {q0 σ σ' C_W gamma Sf0 Nin : ℝ} (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0)
    (hNin : 0 ≤ Nin) (hσ : 0 ≤ σ) (hle : σ ≤ σ') :
    barrierRate d hε q0 σ C_W gamma Sf0 Nin ≤ barrierRate d hε q0 σ' C_W gamma Sf0 Nin := by
  have hεi : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have hC0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma := regFieldL2Const_nonneg d hε hCW gamma
  have hSig : shearEnvConst d hε q0 σ ≤ shearEnvConst d hε q0 σ' :=
    shearEnvConst_mono_of_nonneg d hε hq0 hσ hle
  have hSig' : (0 : ℝ) ≤ shearEnvConst d hε q0 σ' := shearEnvConst_nonneg d hε q0 σ'
  have hN : barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin
      ≤ barrierL2Bound d hε q0 σ' C_W gamma Sf0 Nin :=
    barrierL2Bound_mono_of_nonneg d hε hq0 hCW hSf0 hNin hσ hle
  have hN0 : (0 : ℝ) ≤ barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin :=
    barrierL2Bound_nonneg d hε hNin
  have hCN : regFieldL2Const d hε C_W gamma * barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin
      ≤ regFieldL2Const d hε C_W gamma * barrierL2Bound d hε q0 σ' C_W gamma Sf0 Nin :=
    mul_le_mul_of_nonneg_left hN hC0
  have hCN0 : (0 : ℝ)
      ≤ regFieldL2Const d hε C_W gamma * barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin :=
    mul_nonneg hC0 hN0
  have hstream : (1 + σ) * ε⁻¹ ≤ (1 + σ') * ε⁻¹ :=
    mul_le_mul_of_nonneg_right (by linarith) hεi
  have hstream0 : (0 : ℝ) ≤ (1 + σ) * ε⁻¹ := mul_nonneg (by linarith) hεi
  have hinner : regFieldL2Const d hε C_W gamma * barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin
        * ((1 + σ) * ε⁻¹)
      ≤ regFieldL2Const d hε C_W gamma * barrierL2Bound d hε q0 σ' C_W gamma Sf0 Nin
        * ((1 + σ') * ε⁻¹) :=
    mul_le_mul hCN hstream hstream0
      (mul_nonneg hC0 (barrierL2Bound_nonneg d hε hNin))
  have hinner0 : (0 : ℝ) ≤ regFieldL2Const d hε C_W gamma
      * barrierL2Bound d hε q0 σ C_W gamma Sf0 Nin * ((1 + σ) * ε⁻¹) :=
    mul_nonneg hCN0 hstream0
  rw [barrierRate, barrierRate, rhsLinRate, rhsLinRate]
  exact mul_le_mul hSig hinner hinner0 hSig'

/-- **The barrier constant grows with the horizon**, on `[0, ∞)`:
`B(σ) = (S_in + a(σ)·σ)·exp(b(σ)·σ)` with `a`, `b` nonnegative and monotone.

Interval and regime: `0 ≤ σ ≤ σ'`; every `d`, every `0 < ε`, every `0 ≤ q₀`, `C_W ≥ 0`,
`S_{f⁰} ≥ 0`, `S_in ≥ 0`, `N_in ≥ 0`.

Faithfulness: exact — the horizon grading of `eq:P00-continuation`'s constant, which GATE P20-A
branch (A-i) made the shape of `hbarrier` (`DEC-P20-barrier-horizon-uniform`). -/
theorem barrierConst_mono_of_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε)
    {q0 σ σ' C_W gamma Sf0 Sin Nin : ℝ} (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0)
    (hSin : 0 ≤ Sin) (hNin : 0 ≤ Nin) (hσ : 0 ≤ σ) (hle : σ ≤ σ') :
    barrierConst d hε q0 σ C_W gamma Sf0 Sin Nin
      ≤ barrierConst d hε q0 σ' C_W gamma Sf0 Sin Nin := by
  have hσ' : (0 : ℝ) ≤ σ' := le_trans hσ hle
  have ha : barrierForcing d hε q0 σ C_W gamma Sf0 Nin
      ≤ barrierForcing d hε q0 σ' C_W gamma Sf0 Nin :=
    barrierForcing_mono_of_nonneg d hε hq0 hCW hSf0 hNin hσ hle
  have ha' : (0 : ℝ) ≤ barrierForcing d hε q0 σ' C_W gamma Sf0 Nin :=
    barrierForcing_nonneg d hε hCW hSf0 hNin
  have hb : barrierRate d hε q0 σ C_W gamma Sf0 Nin ≤ barrierRate d hε q0 σ' C_W gamma Sf0 Nin :=
    barrierRate_mono_of_nonneg d hε hq0 hCW hSf0 hNin hσ hle
  have hb' : (0 : ℝ) ≤ barrierRate d hε q0 σ' C_W gamma Sf0 Nin :=
    barrierRate_nonneg d hε hσ' hCW hNin
  have hlin : Sin + barrierForcing d hε q0 σ C_W gamma Sf0 Nin * σ
      ≤ Sin + barrierForcing d hε q0 σ' C_W gamma Sf0 Nin * σ' := by
    have := mul_le_mul ha hle hσ ha'
    linarith
  have hlin' : (0 : ℝ) ≤ Sin + barrierForcing d hε q0 σ' C_W gamma Sf0 Nin * σ' :=
    add_nonneg hSin (mul_nonneg ha' hσ')
  have hexp : Real.exp (barrierRate d hε q0 σ C_W gamma Sf0 Nin * σ)
      ≤ Real.exp (barrierRate d hε q0 σ' C_W gamma Sf0 Nin * σ') :=
    Real.exp_le_exp.mpr (mul_le_mul hb hle hσ hb')
  rw [barrierConst, barrierConst]
  exact mul_le_mul hlin hexp (Real.exp_pos _).le hlin'

/-- **At the degenerate horizon the barrier constant is the datum's own envelope.** Both `·σ`
factors vanish and the exponential is `1`. This is what makes `hbarrier`'s "the datum lies inside
`B 0`" slot free at the datum's own bound.

Faithfulness: exact (helper). -/
theorem barrierConst_zero (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Sf0 Sin Nin : ℝ) :
    barrierConst d hε q0 0 C_W gamma Sf0 Sin Nin = Sin := by
  rw [barrierConst, mul_zero, add_zero, mul_zero, Real.exp_zero, mul_one]

/-! ## The globally monotone grading -/

/-- **The barrier constant, clamped below `0` so that it is monotone on all of `ℝ`.**

`Limit.exists_global_regProfileRhsZeroSolution_of_barrier` asks its grading `B : ℝ → ℝ` for
`Monotone B` — on all of `ℝ` — while `Limit.barrierConst` is monotone in the horizon only on
`[0, ∞)`. The clamp is harmless because the headline reads `B` only at `σ ≥ 0` (in `hbarrier`) and
at `(Limit.glueIndex t : ℝ) ≥ 0` (in its conclusion), so no value below `0` is ever used.

Faithfulness: exact (a definition; no source label). -/
def barrierGrade (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Sf0 Sin Nin σ : ℝ) : ℝ :=
  barrierConst d hε q0 (max σ 0) C_W gamma Sf0 Sin Nin

/-- On `[0, ∞)` the clamp does nothing. -/
theorem barrierGrade_of_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 C_W gamma Sf0 Sin Nin σ : ℝ}
    (hσ : 0 ≤ σ) :
    barrierGrade d hε q0 C_W gamma Sf0 Sin Nin σ
      = barrierConst d hε q0 σ C_W gamma Sf0 Sin Nin := by
  rw [barrierGrade, max_eq_left hσ]

/-- At the degenerate horizon the grading is the datum's own envelope. -/
theorem barrierGrade_zero (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 C_W gamma Sf0 Sin Nin : ℝ) :
    barrierGrade d hε q0 C_W gamma Sf0 Sin Nin 0 = Sin := by
  rw [barrierGrade_of_nonneg d hε (le_refl (0 : ℝ)), barrierConst_zero]

/-- **The grading is monotone on all of `ℝ`**, which is the shape `hbarrier` asks for: `max · 0` is
monotone into `[0, ∞)`, where `Limit.barrierConst` is.

Interval and regime: all of `ℝ`; every `d`, every `0 < ε`, every `0 ≤ q₀`, `C_W ≥ 0`,
`S_{f⁰} ≥ 0`, `S_in ≥ 0`, `N_in ≥ 0`.

Faithfulness: exact (helper). -/
theorem barrierGrade_monotone (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 C_W gamma Sf0 Sin Nin : ℝ}
    (hq0 : 0 ≤ q0) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hSin : 0 ≤ Sin) (hNin : 0 ≤ Nin) :
    Monotone (barrierGrade d hε q0 C_W gamma Sf0 Sin Nin) := by
  intro σ σ' hle
  exact barrierConst_mono_of_nonneg d hε hq0 hCW hSf0 hSin hNin (le_max_right σ 0)
    (max_le_max hle (le_refl (0 : ℝ)))

/-! ## The order-`0` barrier, discharged -/

/-- **Global existence for `eq:reg-profile` at `α = 0`, with NO barrier hypothesis.**

This is `Limit.exists_global_regProfileRhsZeroSolution_of_barrier` with its one remaining
mathematical hypothesis discharged by `Limit.barrier_regProfileRhsZero`: for every admissible datum
there is a **single** field on all of `ℝ` taking the datum at `t = 0`, with continuous velocity
fibres, satisfying `eq:reg-profile` at `α = 0` at every real time as a genuine two-sided
`HasDerivAt`, and obeying the a-priori bound of `eq:P00-continuation`

    EnvBound q₀ ( Limit.barrierConst d hε q₀ ⌈|t|⌉ C_W γ S_{f⁰} S_in N_in ) (C t)

at every time — a constant built from the parameters and the datum alone, graded through the
covering horizon `Limit.glueIndex t = ⌈|t|⌉₊`.

**Why this is the concrete discharge of `MATH-P20-apriori-barrier`'s order-`0` form.** Nothing about
the barrier is hypothesized: the hypothesis list below contains the standing regularity and decay of
the potential and equilibrium, the conjugate symmetries item 7 needs, the datum's envelope and `L²`
size, and nothing else. The composition is what makes the claim checkable rather than asserted —
`Limit.barrier_regProfileRhsZero` is fed into the `hbarrier` slot by the type checker.

**What is still restricted, and it is disclosed on the row.** `α = 0` only
(`DEC-P20-moment-construction`); `q₀ > d` (`MATH-P20-barrier-q0-threshold`); the conjugate-symmetry
hypotheses on `Ŵ`, on the equilibrium and on the datum (`MATH-P08-Wreal`) — the *solution's* own
conjugate symmetry is proved, not assumed (`Limit.conjSymmetric_of_duhamel`); and the estimate is
two-sided in time where the source states `[0, T]`. The graded (`Hi`) and Gevrey chains still carry
`hbarrierHi` and are untouched by this theorem.

Interval and regime: all of `ℝ`; every `d`, every `0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every
`W` with `C_W > 0`, `γ ≥ 1` and `Ŵ` conjugate-symmetric, every conjugate-symmetric equilibrium and
datum.

Faithfulness: weaker: `α = 0` only (`DEC-P20-moment-construction`); it needs `q₀ > d`
(`MATH-P20-barrier-q0-threshold`) and item 7's conjugate-symmetry hypotheses on `Ŵ`, the
equilibrium and the datum (`MATH-P08-Wreal`), which `ass:P00-potential` as landed does not supply;
and the bound is horizon-graded, which is faithful to `eq:P00-continuation` but is GATE P20-A's
departure from the landed hypothesis shape. -/
theorem exists_global_regProfileRhsZeroSolution_unconditional {ε q0 Sf0 Sin Nin C_W gamma : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    (hWconj : ∀ l : LatticeVec d, W (-l) = conj (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m)) (hf0conj : conjRefl (f0 0) = f0 0)
    {c_in : MixedCoeffField d d} (hin : EnvBound q0 Sin c_in)
    (hincont : ∀ m : LatticeVec d, Continuous (c_in m)) (hinconj : conjRefl c_in = c_in)
    (hNin : mixedL2Norm c_in ≤ Nin) :
    ∃ C : ℝ → MixedCoeffField d d,
      C 0 = c_in
        ∧ (∀ t : ℝ, EnvBound q0
            (barrierConst d hε q0 (glueIndex t : ℝ) C_W gamma Sf0 Sin Nin) (C t))
        ∧ (∀ (t : ℝ) (k : LatticeVec d), Continuous (C t k))
        ∧ ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
            HasDerivAt (fun s => C s k η) (regProfileRhsZero ε W f0 t (C t) k η) t := by
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have hSin : (0 : ℝ) ≤ Sin := hin.nonneg
  have hNin0 : (0 : ℝ) ≤ Nin := le_trans (mixedL2Norm_nonneg c_in) hNin
  -- the grading, and the two facts the headline asks of it
  have hBmono : Monotone (barrierGrade d hε q0 C_W gamma Sf0 Sin Nin) :=
    barrierGrade_monotone d hε hq0 hCW.le hSf0 hSin hNin0
  have hinB : EnvBound q0 (barrierGrade d hε q0 C_W gamma Sf0 Sin Nin 0) c_in := by
    rw [barrierGrade_zero]
    exact hin
  -- item 11, read at the clamped grading: on `[0, ∞)` the clamp does nothing
  have hbar := barrier_regProfileRhsZero hε hd hSf0 hCW hgam W hW hWconj hf0 hf0cont hf0conj
    hin hinconj hNin
  have hbarrier : ∀ (σ : ℝ) (w : ℝ → MixedCoeffField d d), 0 ≤ σ →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ k : LatticeVec d, Continuous (w t k)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        IntervalIntegrable (fun s => regProfileRhsZero ε W f0 s (w s) k η) volume 0 t) →
      (∃ S : ℝ, ∀ t ∈ Set.Icc (-σ) σ, EnvBound q0 S (w t)) →
      (∀ t ∈ Set.Icc (-σ) σ, ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
        w t k η = c_in k η + ∫ s in (0 : ℝ)..t, regProfileRhsZero ε W f0 s (w s) k η) →
      ∀ t ∈ Set.Icc (-σ) σ,
        EnvBound q0 (barrierGrade d hε q0 C_W gamma Sf0 Sin Nin σ) (w t) := by
    intro σ w hσ hcont hint henv hduh t ht
    rw [barrierGrade_of_nonneg d hε hσ]
    exact hbar σ w hσ hcont hint henv hduh t ht
  obtain ⟨C, hzero, hbnd, hcont, heqn⟩ :=
    exists_global_regProfileRhsZeroSolution_of_barrier hε hq0 hCW hgam W hW hf0 hSf0 hf0cont
      hBmono hinB hincont hbarrier
  refine ⟨C, hzero, ?_, hcont, heqn⟩
  intro t
  have h := hbnd t
  rwa [barrierGrade_of_nonneg d hε (Nat.cast_nonneg (glueIndex t))] at h

end

end Limit

end LandauDamping
