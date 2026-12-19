import LandauDamping.Limit.Profile.Solution
import LandauDamping.Volterra.Resolvent.Perturbative.Kernel
import LandauDamping.Base.GevreySymbol.HeatKernel
import LandauDamping.Base.FieldTrace.FiberSobolev.SupEmbedding

/-!
# The two admissibility classes the headline quantifies over

`landau_damping`'s statement quantifies over *an admissible equilibrium* and *an admissible initial
datum*. Both are, today, long lists of hypotheses scattered across the packets that consume them:
`ass:P07-f0` and `ass:P10a-analytic` + `eq:P10a-star` for the equilibrium, P13's H27–H31 for the
datum. This file bundles each list once, as `Limit.EquilibriumClass` and `Limit.InitialClass`, so
that a later packet quotes one name instead of re-reading a fifty-field structure.

## Two representations of the equilibrium, and the seam between them

P13's four equilibrium hypotheses (`GlobalData13.hgrad`/`hG0bd`/`hf0meas`/`hf0bd`) are statements
about the **velocity fibre** — a function `f̂⁰ : EuclideanSpace ℝ (Fin d) → ℂ` and its Fréchet
derivative — while `Limit.RegProfileSolution.f0` is the **moment family**
`(Fin d → ℕ) → MixedCoeffField d d` on the coefficient carrier. The two meet only through a naming
equation, and that equation is the repository's landed convention:

    hf0hat : ∀ v, f0hat v = f0 0 0 v

quoted verbatim from `Limit.bgTrace_integrand_eq` / `Limit.volterra_hprofile_of_solution`. **There
is no `2π` factor and no transform**: `f0hat` is a binder plus this equation, not a substitution
(`Limit/Profile/Volterra.lean` states that explicitly, and flags itself as the one place a wrong
normalization constant would survive `ring`). `EquilibriumClass` therefore carries `f0hat`,
`gradf0hat` **and** `hf0hat`; anything else would be a class that cannot state the hypotheses it is
supposed to bundle.

## What is a field and what is derived

* `C_W` is a **parameter**, not a field, because `eq:P10a-star` (`hstar`) couples the potential's
  constant to the equilibrium's. `ass:P00-potential` itself stays outside the class, in the theorem
  that consumes it.
* P13's sup bound `hf0bd : ‖f̂⁰ ζ‖ ≤ M` and its constant `Mbd` are **not** fields: they are the
  theorem `EquilibriumClass.hf0bd` at `M := C_f0`, free from `ass:P10a-analytic` because
  `e^{-λ₀‖η‖} ≤ 1`. Recorded here because a reader comparing field lists against `GlobalData13`
  would otherwise think a hypothesis was dropped.
* `InitialClass` is **ε-free**, with four fields. P13's H30 (`hintin`, the only one of the five that
  mentions the regularization) is the theorem `InitialClass.hintin`, available at **every** `ε > 0`
  — which is the form the `ε → 0` limit actually needs, and it is free: `hbddin` plus
  `1 ≤ sobolevGevreyWeight` bounds `‖f_in 0 k ·‖` itself, and `Θ_ε(η−·)` is a nonnegative
  integrable function.

## Elaboration probes

`resolvent_of_equilibriumClass`, `globalData13_equilibrium_fields` and `globalData13_initial_fields`
are deliberately trivial: each is a typechecked assertion that the class's fields are *exactly* the
hypothesis list it claims to bundle. If one field of `EquilibriumClass` had the wrong shape — a
missing coercion, a swapped argument, a `jbr` where a `‖·‖` belongs — those three lines would fail
to elaborate rather than quietly diverge from the list they claim to reproduce.

`resolvent_of_equilibriumClass` states its conclusion at `Volterra.Resolvent.kernP10 W f0hat`, not
at `Density.Kern W f0hat`. The two differ by a cast (`((|k| : ℝ) : ℂ)^2` versus `((|k|^2 : ℝ) : ℂ)`)
and bridging them is `MATH-P10a-downstream-unconditional`'s seam, not this file's.

## Inhabitation, and what it does not show

Both classes are inhabited at the all-zero datum (`Limit/AdmissibleWitness.lean`,
`equilibriumClass_zero` / `initialClass_zero`), so **a headline quantifying over them proves nothing
by itself**: the nondegeneracy conjunct is the headline's obligation, not the class's. A
nondegenerate equilibrium witness — Gaussian `f̂⁰`, with a genuine velocity-moment family — is
`equilibriumClass_gaussian`, in the same file.

## Interval and regime

Nothing here is time-dependent: both classes describe a single equilibrium and a single initial
datum. `InitialClass`'s weight is `sobolevGevreyWeight (σ + b + 5) λ₁ s`, at the **fixed** Gevrey
radius `λ₁` — deliberately not the solution-side weight `(σ+1, lam P τ, s)`, and it is the fixed
radius that makes `InitialClass.hintin` go through. `hintin` is stated at every `ε > 0`.

## Source

`IntakeTex/`: `ass:P07-f0`, `ass:P10a-analytic`, `eq:P10a-star`, and P13's H8–H11 / H27–H31.
Bundling, with no new mathematics on the equilibrium side.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

variable {d : ℕ}

/-! ## Two parameter facts, stated locally

Both duplicate a landed `LandauDamping.Density` lemma (`zero_le_sigma_add_b_add_five`,
`lam1_pos`) that lives in the `Gevrey/Density/` import island this file deliberately does not
reach. Four lines each, from `LDParameters`' own fields; recorded here so the duplication is a
disclosed choice rather than an accident. -/

/-- The order of `InitialClass`'s weight is nonnegative — `σ > b + d + 10` and `b > 6`. -/
theorem zero_le_weight_order (P : LDParameters d) : (0 : ℝ) ≤ P.sigma + P.b + 5 := by
  have hb := P.hb
  have hs := P.hsigma
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  linarith

/-- `0 ≤ λ₁`, the fixed Gevrey radius. -/
theorem zero_le_lam1 (P : LDParameters d) : (0 : ℝ) ≤ P.lam1 := by
  have h1 := P.hlam2
  have h2 := P.hlam2inf
  have h3 := P.hlaminf1
  linarith

/-! ## `ass:P07-f0` + `ass:P10a-analytic` + `eq:P10a-star` — the equilibrium class -/

/-- **The admissible equilibria of the headline.**

A moment family `f0` on the coefficient carrier, together with the velocity-fibre pair
`(f0hat, gradf0hat)` it names, and the four constants `G₀`, `C_{f⁰}`, `λ₀` the hypotheses need.

The fields, and where each is quoted from:

* `hf0hat` — the landed naming equation `∀ v, f0hat v = f0 0 0 v`
  (`Limit.bgTrace_integrand_eq`, `Limit.volterra_hprofile_of_solution`). **No `2π`.**
* `hf0vel`, `hf0hom` — `ass:P07-f0`'s naming predicate and spatial homogeneity, verbatim from
  `Limit.RegProfileSolution.hf0vel` / `.hf0hom`.
* `hgrad`, `hG0bd`, `hf0meas` — P13 H8, H9, H10, verbatim from `GlobalData13`.
* `hC_f0`, `hlam0`, `hf0dec` — `ass:P10a-analytic`, verbatim from
  `Volterra.Resolvent.thm_P10a_existence`'s hypotheses.
* `hstar` — `eq:P10a-star`, the smallness threshold, which is why `C_W` is a parameter of the class.

P13 H11 (`hf0bd`, the sup bound, and its constant `Mbd`) is **absent by derivation**: see
`EquilibriumClass.hf0bd`.

Faithfulness: exact. -/
structure EquilibriumClass (P : LDParameters d) (W : LatticeVec d → ℂ) (C_W : ℝ)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) where
  /-- The equilibrium's velocity Fourier transform, on the velocity fibre. -/
  f0hat : EuclideanSpace ℝ (Fin d) → ℂ
  /-- Its Fréchet derivative. -/
  gradf0hat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ
  /-- P13's Gevrey budget constant `G₀`. -/
  G0 : ℝ
  /-- `ass:P10a-analytic`'s amplitude `C_{f⁰}`. -/
  C_f0 : ℝ
  /-- `ass:P10a-analytic`'s rate `λ₀`. -/
  lam0 : ℝ
  /-- **The seam between the two representations**: the velocity fibre *is* the zero mode of the
  zeroth moment. A binder plus this equation, not a substitution, and with no `2π` factor. -/
  hf0hat : ∀ v : EuclideanSpace ℝ (Fin d), f0hat v = f0 0 0 v
  /-- `ass:P07-f0`: the moment family names the velocity moments of `f̂⁰`. -/
  hf0vel : IsVelocityMomentFamily f0
  /-- `f⁰` is spatially homogeneous, hence supported on the zero mode. -/
  hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 →
    ∀ η : EuclideanSpace ℝ (Fin d), f0 α k η = 0
  /-- P13 H8: `gradf0hat` is the Fréchet derivative of `f0hat`. -/
  hgrad : ∀ ζ : EuclideanSpace ℝ (Fin d), HasFDerivAt f0hat (gradf0hat ζ) ζ
  /-- P13 H9: the Gevrey/moment budget of `ass:P07-f0`. -/
  hG0bd : ∀ ζ : EuclideanSpace ℝ (Fin d),
    Real.exp (P.lam1 * jbr ζ ^ P.sstar) * (‖f0hat ζ‖ + jbr ζ * ‖gradf0hat ζ‖) ≤ G0
  /-- P13 H10: measurability. -/
  hf0meas : Measurable f0hat
  /-- `ass:P10a-analytic`'s amplitude is nonnegative. -/
  hC_f0 : 0 ≤ C_f0
  /-- `ass:P10a-analytic`'s rate is positive. -/
  hlam0 : 0 < lam0
  /-- **`ass:P10a-analytic`**: exponential localization of the equilibrium in velocity frequency. -/
  hf0dec : ∀ η : EuclideanSpace ℝ (Fin d),
    ‖f0hat η‖ ≤ C_f0 * Real.exp (-(lam0 * ‖η‖))
  /-- **`eq:P10a-star`**, the smallness threshold coupling the potential to the equilibrium. -/
  hstar : C_W * C_f0 < Real.exp 1 * lam0 ^ 2 / 4

namespace EquilibriumClass

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
  {f0 : (Fin d → ℕ) → MixedCoeffField d d}

/-- **P13 H11, derived** — and the reason `Mbd` is not a field.

P13 carries a free constant `Mbd` with `‖f̂⁰ ζ‖ ≤ Mbd`. That bound is free from
`ass:P10a-analytic` at `Mbd := C_{f⁰}`, because `e^{-λ₀‖η‖} ≤ 1` whenever `λ₀ > 0`. One field and
one hypothesis saved. -/
theorem hf0bd (EC : EquilibriumClass P W C_W f0) (ζ : EuclideanSpace ℝ (Fin d)) :
    ‖EC.f0hat ζ‖ ≤ EC.C_f0 := by
  refine le_trans (EC.hf0dec ζ) ?_
  have hexp : Real.exp (-(EC.lam0 * ‖ζ‖)) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have : 0 ≤ EC.lam0 * ‖ζ‖ := mul_nonneg EC.hlam0.le (norm_nonneg ζ)
    linarith
  exact mul_le_of_le_one_right EC.hC_f0 hexp

/-- **The equilibrium's zeroth velocity moment is bounded on its zero mode, by `C_{f⁰}`.**

`hf0bd` reads the analytic decay `ass:P10a-analytic` on the velocity fibre `f̂⁰`; the naming
equation `hf0hat` says that fibre *is* the zero mode of the zeroth moment family, with no transform
and no `2π`.  Composing the two is the whole proof.

This is the form the `ε → 0` pointwise profile equation consumes: the background multiplier
`(∇_v f̂⁰)₀` there is evaluated at the moving point `η − s·k`, so an `L²` bound on the equilibrium
(which is all `RegClass.hf0boundOne` supplies) cannot bound it, while this sup bound can.  It is not
a new hypothesis — it is `ass:P10a-analytic`, already assumed by the headline.

Faithfulness: exact (a derived consequence of two landed fields; no source label of its own). -/
theorem norm_f0_zeroMode_le (EC : EquilibriumClass P W C_W f0)
    (ξ : EuclideanSpace ℝ (Fin d)) : ‖f0 0 0 ξ‖ ≤ EC.C_f0 := by
  rw [← EC.hf0hat ξ]
  exact EC.hf0bd ξ

/-- The Gevrey factor `exp(λ₁⟨ζ⟩^{s★})` of `hG0bd` is at least `1`, so `hG0bd` bounds its own
bracket without it. A fact about the parameters alone, hence stated at `P`. -/
theorem one_le_gevrey_factor (P : LDParameters d)
    (ζ : EuclideanSpace ℝ (Fin d)) : (1 : ℝ) ≤ Real.exp (P.lam1 * jbr ζ ^ P.sstar) := by
  refine Real.one_le_exp ?_
  have hj : (0 : ℝ) < jbr ζ ^ P.sstar := Real.rpow_pos_of_pos (jbr_pos ζ) _
  have hlam1 : (0 : ℝ) ≤ P.lam1 := by
    have h1 := P.hlam2
    have h2 := P.hlam2inf
    have h3 := P.hlaminf1
    linarith
  exact mul_nonneg hlam1 hj.le

/-- The `⟨ζ⟩‖∇f̂⁰‖` half of `hG0bd`, alone. -/
theorem gradf0hat_apply_le (EC : EquilibriumClass P W C_W f0)
    (ζ : EuclideanSpace ℝ (Fin d)) : jbr ζ * ‖EC.gradf0hat ζ‖ ≤ EC.G0 := by
  have hone := one_le_gevrey_factor P ζ
  have hf : (0 : ℝ) ≤ ‖EC.f0hat ζ‖ := norm_nonneg _
  have hg : (0 : ℝ) ≤ jbr ζ * ‖EC.gradf0hat ζ‖ :=
    mul_nonneg (jbr_pos ζ).le (norm_nonneg _)
  have h := EC.hG0bd ζ
  nlinarith [h, hone, hf, hg]

/-- The `‖f̂⁰‖` half of `hG0bd`, alone. -/
theorem f0hat_le_G0 (EC : EquilibriumClass P W C_W f0)
    (ζ : EuclideanSpace ℝ (Fin d)) : ‖EC.f0hat ζ‖ ≤ EC.G0 := by
  have hone := one_le_gevrey_factor P ζ
  have hf : (0 : ℝ) ≤ ‖EC.f0hat ζ‖ := norm_nonneg _
  have hg : (0 : ℝ) ≤ jbr ζ * ‖EC.gradf0hat ζ‖ :=
    mul_nonneg (jbr_pos ζ).le (norm_nonneg _)
  have h := EC.hG0bd ζ
  nlinarith [h, hone, hf, hg]

/-- `hgrad`'s only downstream use: the velocity fibre is differentiable. -/
theorem differentiable_f0hat (EC : EquilibriumClass P W C_W f0) :
    Differentiable ℝ EC.f0hat :=
  fun ζ => (EC.hgrad ζ).differentiableAt

/-- The seam, read from the moment family towards the fibre. -/
theorem f0_zero_apply (EC : EquilibriumClass P W C_W f0) (η : EuclideanSpace ℝ (Fin d)) :
    f0 0 0 η = EC.f0hat η := (EC.hf0hat η).symm

/-- Spatial homogeneity, in the shape a `simp` set wants. -/
theorem f0_eq_zero_of_ne (EC : EquilibriumClass P W C_W f0) {k : LatticeVec d} (hk : k ≠ 0)
    (α : Fin d → ℕ) (η : EuclideanSpace ℝ (Fin d)) : f0 α k η = 0 :=
  EC.hf0hom α k hk η

end EquilibriumClass

/-! ### The class is an assertion, not a wish -/

/-- **`thm:P10a-existence` at the class.**

For an admissible equilibrium and a potential satisfying `ass:P00-potential`, the Volterra
resolvent of `ass:P10a-resolvent` exists, with the explicit constants `κ₀` and `γ` of
`eq:P10a-CRgamma`.

This is the elaboration probe of `EquilibriumClass`: it consumes `hC_f0`, `hlam0`, `hf0meas`,
`hf0dec` and `hstar` in one application, so a single field of the wrong shape makes this line fail
rather than letting the class diverge silently from the hypothesis list it claims to bundle.

⚠ The conclusion is stated at `Volterra.Resolvent.kernP10 W EC.f0hat`, **not** at
`Density.Kern W EC.f0hat`. The two kernels differ by a cast (`((|k| : ℝ) : ℂ)^2` versus
`((|k|^2 : ℝ) : ℂ)`) and bridging them is register entry
`MATH-P10a-downstream-unconditional`'s, not this file's.

Faithfulness: exact. -/
theorem resolvent_of_equilibriumClass (P : LDParameters d) (W : LatticeVec d → ℂ)
    {C_W gamma : ℝ} (hCW : 0 ≤ C_W) (hgam : 1 ≤ gamma)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    ∃ Res : ℝ → LatticeVec d → ℂ,
      (∀ k : LatticeVec d, Measurable fun t => Res t k)
        ∧ 0 < Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0
        ∧ Volterra.Resolvent.ResDecay Res (Volterra.Resolvent.kappa0 C_W EC.C_f0 EC.lam0)
            (Volterra.Resolvent.gammaRes C_W EC.C_f0 EC.lam0)
        ∧ Volterra.Resolvent.ResIdent (Volterra.Resolvent.kernP10 W EC.f0hat) Res :=
  Volterra.Resolvent.thm_P10a_existence hCW hgam EC.hC_f0 EC.hlam0 EC.hf0meas hW EC.hf0dec
    EC.hstar

/-- **The class's fields are exactly `GlobalData13`'s four equilibrium hypotheses**, at
`Mbd := C_{f⁰}`.

Trivial by construction, and that is the point: it is a typechecked assertion of the field-by-field
correspondence H8/H9/H10/H11, so a later packet quotes one name instead of re-reading a fifty-field
structure, and a mismatch is a build failure rather than a prose claim.

Faithfulness: exact. -/
theorem globalData13_equilibrium_fields {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (EC : EquilibriumClass P W C_W f0) :
    (∀ ζ : EuclideanSpace ℝ (Fin d), HasFDerivAt EC.f0hat (EC.gradf0hat ζ) ζ)
      ∧ (∀ ζ : EuclideanSpace ℝ (Fin d), Real.exp (P.lam1 * jbr ζ ^ P.sstar)
          * (‖EC.f0hat ζ‖ + jbr ζ * ‖EC.gradf0hat ζ‖) ≤ EC.G0)
      ∧ Measurable EC.f0hat
      ∧ (∀ ζ : EuclideanSpace ℝ (Fin d), ‖EC.f0hat ζ‖ ≤ EC.C_f0) :=
  ⟨EC.hgrad, EC.hG0bd, EC.hf0meas, EC.hf0bd⟩

/-! ## P13 H27–H31 — the initial-datum class -/

/-- **The admissible initial data of the headline.**

Four fields, transcribed verbatim from `GlobalData13.hvelin`/`hregin`/`hL2in`/`hbddin` (P13
H27/H28/H29/H31), at the weight `sobolevGevreyWeight (σ + b + 5) λ₁ ·`. That weight is
**not** the solution-side one (`(σ+1, lam P τ, s)`): the initial datum is measured at the fixed
Gevrey radius `λ₁`, which is what makes `InitialClass.hintin` go through.

**Gevrey exponent, 2026-09-04 (`MATH-MAIN-same-exponent`).** All three analytic fields are stated
at the source's own exponent **`P.s`** — `hregin` since Stage A, `hL2in`/`hbddin` since Stage C.
Every move is a **hypothesis weakening**, never a theorem weakening: `W_{·,λ₁,s} ≤ W_{·,λ₁,s★}`
pointwise (`Density.sobolevGevreyWeight_mono_exponent`), so the `s` form asks *less* of the datum
than the `s★` form it replaces, and the headline that consumes this class is correspondingly
stronger.

* `hregin` feeds `thm:P11-initial` (`Density.Nb_Hin_le`) through item 11b's Sobolev sup-embedding,
  which applies the embedding to the *weighted* fibre and therefore needs the hypothesis at the
  conclusion's own weight. Since `SmallData`/`gevreyNormSharp` measure the datum at `P.s`
  (`Gevrey/InitialBounds.lean`), the whole `N_b[H^in]` chain runs at `P.s`. There is no cheap
  transfer in either direction — `S3RegX`'s `Integrable`/`MemLp` conjuncts are conditions on
  iterated coordinate derivatives, so changing the weight inside them costs a Leibniz/Faà-di-Bruno
  development, which is why the exponent is moved at the statement rather than bridged;
* `hL2in`/`hbddin` moved for the same reason and at no cost: `Density.Nb_Hin_le` was already
  weakening them to `P.s` on entry (`Density.integrable_weighted_fibre_sq_s`,
  `Density.bddAbove_weighted_fibre_s`), so retyping the fields deletes a step rather than adding
  one. Their other consumers — `InitialClass.exists_bound_norm`, `Limit.exists_fibreBound`,
  `Limit.gevBound_datum` — only ever use `1 ≤ W`, which holds at every exponent.

⚠ **`Limit.GevData.hingev` is a different object; it moved to `P.s` in the same repair.** It is
the *mode-uniform* datum envelope that this class does not supply (`hbddin` is a `BddAbove` per
mode), it lives in `Limit/Existence/Gevrey/Envelope.lean`, and it seeds the solution carrier's
envelope — so the whole of `Limit/Existence/Gevrey/` moved with it, and `MATH-MAIN-same-exponent`
is closed. The equilibrium's `hG0bd` below stays at `s★`: that exponent is the *source's*
(`ass:P07-f0` measures `f⁰` at `e^{λ₀|∇_v|}`), and `Limit.GevBound.mono_exponent_down` bridges it
down into the `P.s`-typed carrier for free.

P13 H30 (`hintin`) is **not** a field: it is the theorem `InitialClass.hintin`, at every `ε > 0`.
That keeps the class ε-free, which is the right shape for a headline — a datum whose admissibility
depended on the regularization would be the wrong object for the `ε → 0` limit to quantify over.

The equilibrium does **not** appear: no field of P13 H27–H31 mentions it. The datum ↔ equilibrium
link is `GlobalData13.hinit`, a *pinning of the solution at `t = 0`*, and it belongs to the packet
that builds the solution, not to a class of initial data.

## The radius is a parameter, and `P.lam1` is the source's reading (R11 Part A, item A3)

Since 2026-09-11 the three analytic fields are stated at a **parameter** radius `lam'` rather than
at `P.lam1`, and `Limit.InitialClass P f_in` is the abbreviation
`Limit.InitialClassAt P P.lam1 f_in`. Nothing about the landed class changes: at `lam' = P.lam1`
the fields are character-for-character the P13 H27/H28/H29/H31 above, and the two arithmetic
fields `hlamlo`/`hlamhi` are the *theorems* `Limit.lam_zero_lt_lam1` and `le_rfl` there, so
`InitialClass P f_in` asks exactly what it asked before.

Why the parameter exists: the datum is the last object in the tree carrying the polynomial weight
`⟨k,ξ⟩^{σ+b+5}` against the **full** radius `λ₁` with no loss, which is exactly why it could not
be derived from `Limit.GevData.hingev`. At any `lam' < λ₁` the spare radius
`δ = λ₁ − lam'` absorbs the polynomial (`AnalysisBase.Analysis.rpow_mul_exp_neg_rpow_le`), and
`Limit.initialClass_of_momentGev` (`Limit/DatumRadius.lean`) then *constructs* the class from the
`MomentData`/`GevData` the headline already carries. That is what discharges
`DEC-R10-fielddamping-sibling-not-headline`.

The two side conditions are fields rather than hypotheses of each consumer because every consumer
of the analytic fields needs at least one of them: `hlamlo` (with `Limit.lam_le_lam_zero`) gives
`lam P t ≤ lam'` at every `t ≥ 0`, which is what the density estimates spend, and `hlamhi` is what
lets the `λ₁`-typed `SmallData` budget dominate the `lam'`-typed requirement.

Faithfulness: exact. -/
structure InitialClassAt (P : LDParameters d) (lam' : ℝ)
    (f_in : (Fin d → ℕ) → MixedCoeffField d d) where
  /-- The datum radius sits at or above the solution window's initial radius `λ†(0)`, hence
  above `λ†(t)` at every `t ≥ 0` (`Limit.lam_le_lam_zero`). -/
  hlamlo : lam P 0 ≤ lam'
  /-- The datum radius sits at or below the full Gevrey radius `λ₁`, so the `λ₁`-typed datum
  budget dominates the requirement at `lam'`. -/
  hlamhi : lam' ≤ P.lam1
  /-- P13 H27: the initial family is a velocity-moment family. -/
  hvelin : IsVelocityMomentFamily f_in
  /-- P13 H28: `S3` regularity of the weighted initial fibre, at the source's exponent `P.s`
  (`MATH-MAIN-same-exponent`; see the structure docstring for why this field alone moved). -/
  hregin : ∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
    ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k (xToEuclidean ζ) : ℝ) : ℂ)
      * f_in 0 k (xToEuclidean ζ))
  /-- P13 H29: `L²` integrability of the weighted initial moments. -/
  hL2in : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
    (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖f_in α k ξ‖) ^ 2)
  /-- P13 H31: boundedness of the weighted initial fibre. -/
  hbddin : ∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
    sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖f_in 0 k ξ‖))
  /-- P13 H28, smoothness half: the bare initial fibre is `C^∞` on the sup-normed carrier.

  **This is not a new hypothesis.** Until `MATH-R9-limit-class-membership` item (a) it was the
  first conjunct of `hregin` itself, since `FieldTrace.S3RegX` used to open with `ContDiff ℝ ∞`;
  dividing by the smooth strictly positive weight (`FieldTrace.contDiff_coeff_of_weightMul`)
  moved it between the weighted and the bare fibre in either direction, so the class has exactly
  the strength it had before. It is spelled out here because `S3RegX` now records only the
  finitely many derivatives its `L^p` clauses use, while `Limit.MomentData.hinsm` and
  `MomentData.hinsmAll` read the initial fibre's derivatives at **unbounded** order. -/
  hsmin : ∀ k : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => f_in 0 k (xToEuclidean ζ))

/-- **P13 H27–H31 at the source's own radius `λ₁`** — the landed reading of
`Limit.InitialClassAt`, and the name every consumer written before 2026-09-11 uses.

It is a `@[reducible]` abbreviation, so every `(IC : InitialClass P f_in)` binder, every
`IC.hregin` projection and every anonymous-constructor literal that predates the radius
parameter continues to elaborate unchanged, and dot notation finds the `InitialClassAt`
namespace by unfolding. -/
abbrev InitialClass (P : LDParameters d)
    (f_in : (Fin d → ℕ) → MixedCoeffField d d) : Prop :=
  InitialClassAt P P.lam1 f_in

namespace InitialClassAt

variable {P : LDParameters d} {lam' : ℝ} {f_in : (Fin d → ℕ) → MixedCoeffField d d}

/-- The datum radius is nonnegative: it dominates `λ†(0) > 0` (`Limit.lam_pos`). -/
theorem radius_nonneg (IC : InitialClassAt P lam' f_in) : 0 ≤ lam' :=
  le_trans (lam_pos P 0).le IC.hlamlo

/-- `λ†(t) ≤ lam'` at every `t ≥ 0`, the form the density estimates spend. -/
theorem lam_le_radius (IC : InitialClassAt P lam' f_in) {t : ℝ} (ht : 0 ≤ t) :
    lam P t ≤ lam' :=
  le_trans (lam_le_lam_zero P ht) IC.hlamlo

/-- **The weighted sup bound of `hbddin`, transferred to the bare fibre.**

`sobolevGevreyWeight (σ+b+5) λ₁ s ≥ 1` (`CylinderFourier.one_le_sobolevGevreyWeight`, at
`0 ≤ σ+b+5` and `0 ≤ λ₁`), so a bound on the weighted fibre is a bound on the fibre itself. -/
theorem exists_bound_norm (IC : InitialClassAt P lam' f_in) (k : LatticeVec d) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ ξ : EuclideanSpace ℝ (Fin d), ‖f_in 0 k ξ‖ ≤ S := by
  obtain ⟨S, hS⟩ := IC.hbddin k
  refine ⟨S, ?_, ?_⟩
  · refine le_trans ?_ (hS (Set.mem_range_self 0))
    exact mul_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _) (norm_nonneg _)
  · intro ξ
    have hw : (1 : ℝ) ≤ sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ :=
      one_le_sobolevGevreyWeight (zero_le_weight_order P) IC.radius_nonneg P.s k ξ
    have hmem : sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖f_in 0 k ξ‖ ≤ S :=
      hS (Set.mem_range_self ξ)
    nlinarith [norm_nonneg (f_in 0 k ξ), hw, hmem]

/-- **Measurability of the bare initial fibre's modulus**, read off `hL2in` at `α = 0`.

`hL2in` is stated on the velocity fibre `EuclideanSpace ℝ (Fin d)`, so it needs no chart
reconciliation: `(w·‖f_in 0 k ·‖)²` is integrable, hence a.e.-strongly measurable, and dividing by
the measurable, strictly positive weight and taking a square root recovers `‖f_in 0 k ·‖`. This is
cheaper than going through `hregin`'s smoothness of the *weighted* fibre in the `X d` chart, which
would additionally need the `xToEuclidean` reconciliation. -/
theorem aestronglyMeasurable_norm_fibre (IC : InitialClassAt P lam' f_in) (k : LatticeVec d) :
    AEStronglyMeasurable (fun ξ : EuclideanSpace ℝ (Fin d) => ‖f_in 0 k ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have h0 : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    rw [mem_multiIndexLeDeg]
    simp
  have hsq : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ * ‖f_in 0 k ξ‖) ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := (IC.hL2in k 0 h0).aestronglyMeasurable
  have hw : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (measurable_sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k).aestronglyMeasurable
  have hrec : AEMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        Real.sqrt ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ
            * ‖f_in 0 k ξ‖) ^ 2)
          / sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable hsq.aemeasurable).div
      hw.aemeasurable
  have hid : (fun ξ : EuclideanSpace ℝ (Fin d) =>
        Real.sqrt ((sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ
            * ‖f_in 0 k ξ‖) ^ 2)
          / sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ)
      = fun ξ : EuclideanSpace ℝ (Fin d) => ‖f_in 0 k ξ‖ := by
    funext ξ
    have hwpos : (0 : ℝ) < sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ :=
      sobolevGevreyWeight_pos _ _ _ k ξ
    have hprod : (0 : ℝ) ≤ sobolevGevreyWeight (P.sigma + P.b + 5) lam' P.s k ξ
        * ‖f_in 0 k ξ‖ := mul_nonneg hwpos.le (norm_nonneg _)
    rw [Real.sqrt_sq hprod, mul_comm, mul_div_assoc, div_self hwpos.ne', mul_one]
  rw [hid] at hrec
  exact hrec.aestronglyMeasurable

/-- **P13 H30, derived — at every `ε > 0`.**

`Θ_ε(η − ·)·‖f_in 0 k ·‖` is integrable: the fibre is bounded (`exists_bound_norm`, from `hbddin`
and `1 ≤ sobolevGevreyWeight`), the shifted-and-reflected heat kernel is integrable
(`FieldTrace.integrable_thetaepsHeat` composed with `Integrable.comp_sub_left`, legitimate because
`volume` on `EuclideanSpace` is translation- and negation-invariant), and the product is dominated
by `S·Θ_ε(η − ·)`. Measurability of the integrand is continuity of the kernel factor times
`aestronglyMeasurable_norm_fibre`.

`GlobalData13.hintin` is this statement at one `ε`; the ε-uniform form is what the `ε → 0` limit
needs and it costs nothing extra.

Faithfulness: exact, and *stronger* than the P13 field it replaces. -/
theorem hintin (IC : InitialClassAt P lam' f_in) {eps : ℝ} (heps : 0 < eps)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat eps (η - ξ) * ‖f_in 0 k ξ‖)
      volume := by
  obtain ⟨S, hS0, hSbd⟩ := IC.exists_bound_norm k
  -- the shifted, reflected heat kernel is integrable
  have hker : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat eps (η - ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (integrable_thetaepsHeat (n := d) heps).comp_sub_left η
  have hdom : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) => S * thetaepsHeat eps (η - ξ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := hker.const_mul S
  -- measurability of the integrand
  have hcontk : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat eps (η - ξ)) := by
    have hth : Continuous (thetaepsHeat eps : EuclideanSpace ℝ (Fin d) → ℝ) := by
      unfold thetaepsHeat
      fun_prop
    exact hth.comp (continuous_const.sub continuous_id)
  have hmeas : AEStronglyMeasurable
      (fun ξ : EuclideanSpace ℝ (Fin d) => thetaepsHeat eps (η - ξ) * ‖f_in 0 k ξ‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hcontk.aestronglyMeasurable.mul (IC.aestronglyMeasurable_norm_fibre k)
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards with ξ
  have h0 : (0 : ℝ) ≤ thetaepsHeat eps (η - ξ) := thetaepsHeat_nonneg heps _
  have hn : (0 : ℝ) ≤ ‖f_in 0 k ξ‖ := norm_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg h0 hn)]
  calc thetaepsHeat eps (η - ξ) * ‖f_in 0 k ξ‖
      ≤ thetaepsHeat eps (η - ξ) * S := mul_le_mul_of_nonneg_left (hSbd ξ) h0
    _ = S * thetaepsHeat eps (η - ξ) := by ring

end InitialClassAt

/-- **The class's fields are exactly P13's five initial-datum hypotheses**, H27–H31, at any `ε > 0`.

Same role as `globalData13_equilibrium_fields`: a typechecked assertion of the field-by-field
correspondence, with H30 supplied by the derived `InitialClass.hintin` rather than assumed.

Faithfulness: exact. -/
theorem globalData13_initial_fields {P : LDParameters d}
    {f_in : (Fin d → ℕ) → MixedCoeffField d d} (IC : InitialClass P f_in) {eps : ℝ}
    (heps : 0 < eps) :
    IsVelocityMomentFamily f_in
      ∧ (∀ k : LatticeVec d, S3RegX (Nat.floor P.m) (fun ζ : X d =>
          ((sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s k (xToEuclidean ζ) : ℝ) : ℂ)
            * f_in 0 k (xToEuclidean ζ)))
      ∧ (∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), Integrable
          (fun ξ : EuclideanSpace ℝ (Fin d) =>
            (sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s k ξ * ‖f_in α k ξ‖) ^ 2))
      ∧ (∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
          Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
            thetaepsHeat eps (η - ξ) * ‖f_in 0 k ξ‖) volume)
      ∧ (∀ k : LatticeVec d, BddAbove (Set.range (fun ξ : EuclideanSpace ℝ (Fin d) =>
          sobolevGevreyWeight (P.sigma + P.b + 5) P.lam1 P.s k ξ * ‖f_in 0 k ξ‖))) :=
  ⟨IC.hvelin, IC.hregin, IC.hL2in, fun k η => IC.hintin heps k η, IC.hbddin⟩

end Limit

end LandauDamping
