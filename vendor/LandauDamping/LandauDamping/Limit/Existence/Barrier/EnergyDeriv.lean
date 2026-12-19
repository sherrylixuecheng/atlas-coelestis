import LandauDamping.Limit.Existence.Barrier.ClosureLow
import LandauDamping.Limit.Existence.Barrier.Energy
import LandauDamping.Limit.Existence.Continuity
import LandauDamping.Limit.CauchyRepair.Energy

/-!
# P20 barrier, item 8 — the `L²` energy derivative under the Duhamel identity

`_formalization/p20_apriori_barrier.blueprint.md` §6 item 8. This is the step that turns the
**pointwise** time derivative of a coefficient at a frozen frequency `(k, η)` — which is all the
Duhamel identity gives — into the derivative of the **field-level** squared `L²` norm that the
Grönwall of items 9–11 runs on:

    d/ds ‖f_ε(s)‖²_{L²}  |_{s=t}  =  2 Re ⟪ f_ε(t) , R_ε[f⁰](t, f_ε(t)) ⟫ .

## What is already landed, and what this module supplies

The interchange of `∂_s` with `∑'_k ∫ dη` is **not** rebuilt here.
`Limit.sq_sobolevNormQ_hasDerivAt` (`Limit/CauchyRepair/Energy.lean`, P15a Layer H-C item 36) is the
general engine, at an arbitrary real Sobolev order `q`: it routes the squared norm through
`weightedCoeffSq_toReal_eq_integral_sqNorm` into a single Bochner integral against
`coeffMeasure d d = count ⊗ volume` and applies Mathlib's
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` there. Everything below is its specialization to
`q = 0`, where `Limit.sobolevMulCoeff_zero` collapses the Sobolev rescaling to the identity and
`sobolevNormQ 0` **is** `FieldTrace.mixedL2Norm` (`sobolevNormQ_zero_eq_mixedL2Norm`).

That engine has exactly one hypothesis nothing in the repository could discharge: an **integrable
dominating function** `G : CoeffIndex d d → ℝ` for the frequency-wise energy derivative
`Limit.energyDeriv` on a neighbourhood of `t`. **Constructing it is this module's whole content**,
and the envelope class is what makes it constructible: only a `(k, η)`-uniform pointwise majorant
gives a `G` that does not depend on the solution's time.

## ⚠ `MATH-P15a-uniqueness-assembly` residual (b): the function it says nobody constructs

That register entry — filed 2026-08-21 at the P15a Layer H-D landing and restated since — records
three residual hypotheses of the landed `thm:P15a-uniqueness`. Residual **(b)** reads, verbatim:

> **`GATE-H1`'s energy input is a hypothesis of items 44 and 45**, as the blueprint's own item-44
> signature leaves it. It is *proved* by the landed `Limit.sq_sobolevNormQ_hasDerivAt` at the cost
> of one integrable dominating function for the frequency-wise energy derivative, and **the assembly
> does not construct that function**; it discharges the hypothesis only at the stationary family,
> where it is `hasDerivAt_const`.

Residual (c) of the same entry adds that the non-vacuity witness is therefore stationary, and that
*"a non-stationary witness needs the dominating function of `GATE-H1(β)`"*. **The function is
constructed here**, as `Limit.energyDomFun`, with its integrability
(`Limit.integrable_energyDomFun`) and its domination (`Limit.abs_energyDeriv_zero_le`), and it is
consumed at a genuinely time-dependent curve — every solution of the Duhamel identity on the window.

**What that does and does not settle, stated precisely so the entry is narrowed and not over-read.**
The construction here is at the **regularized** vector field `Limit.regProfileRhsZero` at `ε > 0`,
at Sobolev order `q = 0`, and it is the envelope class `Limit.EnvBound q0 S` that supplies the
majorant. `thm:P15a-uniqueness` needs the same input at the **unregularized** profile equation, at
order `q0`, for a family controlled in `X_low` rather than in a pointwise envelope; that instance is
untouched, and `Limit.unreg_cauchy_stability`'s `henergy` slot is still a hypothesis. **So residual
(b) is narrowed in kind, not closed** — exactly as item 7 narrowed residual (a): a construction the
entry records as absent is exhibited, for the regularized field only. The register entry is restated
in the same commit as this module, per the blueprint's §9.5.

## The dominating function, and why `q0 > d` is the right threshold

`Limit.energyDeriv 0 w F s k η = 2·Re(conj(w s k η)·F(k,η))`, so a majorant needs a pointwise bound
on **both** factors. Two landed estimates supply them at the same order:

* `Limit.EnvBound.norm_le_rpow_neg` (item 1) gives `‖w s (k,η)‖ ≤ S·⟨k,η⟩^{-q₀}`;
* `Limit.envBound_regProfileRhsZero_of_mixedL2` (item 4) gives
  `‖R_ε[f⁰](s, w s)(k,η)‖ ≤ C_lin·⟨k,η⟩^{-q₀}` at the **same** order `q₀`, with `C_lin` affine in
  `S` and with the field factor spent in the low norm — and the low-norm budget it needs is item 1's
  own conclusion `‖w s‖_{L²} ≤ √K(d,q₀)·S`, so nothing new is assumed.

The product therefore decays like `⟨k,η⟩^{-2q₀}`, which is **exactly** the integrand of item 1's
convergence machinery (`Limit.integrable_mixedBracket_rpow_neg`,
`Limit.summable_integral_mixedBracket_rpow_neg`), finite precisely for `d < q₀`.

⚠ **The blueprint's `q0 > d` prediction holds here, and the sharpening item 7 needed does not
recur.** Item 7's `habs` was predicted at `q0 > d` and actually needed `q0 > 2d + 1`, because the
streaming symbol of `𝒟ₜ` spends one power of the bracket that the envelope's order has already paid
for; that module had to buy the missing power from the Gaussian regularizer instead
(`Limit.bracket_mul_sepsSymbol_le_rpow_neg`). **No such loss occurs here**: `𝒟ₜ` is inside
`Limit.regQuad`, whose bracket cost is already discharged by `Limit.envBound_dtMul_Seps` inside item
4's constant, so item 4's conclusion is an envelope at the plain order `q₀` and the two factors of
the energy derivative decay symmetrically. The threshold was checked by elaborating the two landed
signatures against each other before the proof was written, not assumed from the blueprint.

## The truncation, and why it is here

`Limit.sq_sobolevNormQ_hasDerivAt` asks for `AEStronglyMeasurable (mixedCoeffUncurry (h s))` at
**every** real `s`, while the barrier's quantified `w` carries GATE C(C-i)'s fibre continuity only
on its window. The gap is closed by applying the engine to the truncation
`h s = if s ∈ (t−r, t+r) then w s else 0` and transporting the conclusion back with
`HasDerivAt.congr_of_eventuallyEq`, the window being open. No hypothesis is added to item 8's
statement by this, and doing it once here is what keeps items 9–11 free of it.

## Interval and regime

A single real time `t` with a radius `r > 0` around it, and every hypothesis is quantified on the
**open** window `Set.Ioo (t − r) (t + r)` — nothing is asked of `w` outside it. Every `d`, every
`0 < ε`, every `q₀` with `(d : ℝ) < q₀`, every `W` with `C_W > 0` and `γ ≥ 1`, every horizon `T`
dominating `|s|` on the window. The time `t` carries **no sign condition**: the window is two-sided,
as `prop:P00-continuation`'s `Set.Icc (-σ) σ` needs. Nonvacuous: at `w ≡ 0` and `f0 ≡ 0` every
hypothesis holds and both sides are `0`.

## Sesquilinearity

`Limit.coeffPairing` conjugates its **first** slot, matching Mathlib's `inner`; the derivative value
`2·Re⟪w(t), R_ε(t)⟫` therefore has the conjugate on the solution, which is the source's convention.
See `run_acceleration.md` §3.2.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, the differentiation step of
`prop:P00-continuation`'s proof feeding `eq:P00-L2-growth`; the source performs it in one sentence
and it carries no label of its own, so this module has no `alignment:` row. Register entries
`MATH-P15a-uniqueness-assembly` (residual (b), narrowed by this module),
`MATH-P09-frozen` (the same analytic fact at the Gevrey weight, untouched),
`MATH-P20-barrier-q0-threshold` (**binds** this module, at the plain `q0 > d`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## Order `0`: the Sobolev norm **is** the `L²` norm

Three one-line collapses, and they are what make the general engine of `Limit/CauchyRepair/
Energy.lean` speak about `FieldTrace.mixedL2Norm` at all. The fourth, `Limit.sobolevMulCoeff_zero`
(the Sobolev rescaling is the identity at order `0`), is already landed in
`Limit/Existence/Barrier/Energy.lean` and is cited rather than repeated. -/

/-- At order `0` the Sobolev weight is `1` at every frequency, by `Real.rpow_zero` —
unconditionally, since `Real.rpow` at exponent `0` is `1` even at base `0`.

Regime: every `d`, every `(k, η)`. -/
theorem sobolevWeight_zero_apply_eq_one (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : (sobolevWeight (0 : ℝ) : MixedWeight d d) k η = 1 := by
  rw [sobolevWeight_apply, Real.rpow_zero]

/-- The same statement as an equality of weights, which is the form `weightedCoeffSq` consumes.

**Named `sobolevWeight_zero_eq_one_weight`, not `sobolevWeight_zero_eq_one`.** That name is already
taken in this namespace by `Limit/Scattering.lean`, which proves the identical fact for the
scattering layer's `L²` reading of `X_scat`; the collision was found by the elaborator. This module
does not import `Scattering.lean` — it sits far below it — so the fact is re-proved in two lines
rather than an unrelated Gevrey-scattering layer being dragged into the barrier's import closure. -/
theorem sobolevWeight_zero_eq_one_weight :
    (sobolevWeight (0 : ℝ) : MixedWeight d d) = 1 := by
  funext k η
  rw [sobolevWeight_apply, Real.rpow_zero]
  rfl

/-- The weighted coefficient square at order `0` **is** `FieldTrace.mixedCoeffSquare`, which is by
definition the same functional at the constant weight `1`. Unconditional, and in particular junk
values agree on the infinite branch. -/
theorem weightedCoeffSq_sobolevWeight_zero (c : MixedCoeffField d d) :
    weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry c) = mixedCoeffSquare c := by
  rw [mixedCoeffSquare, sobolevWeight_zero_eq_one_weight]

/-- **`sobolevNormQ 0` is `mixedL2Norm`.** Both are `Real.sqrt` of the `toReal` of the same
`ENNReal` functional, so the identity is unconditional — it holds on the infinite branch too, where
both sides are the junk value `0`. This is the blueprint §2 table's entry *"equivalently
`Limit.sobolevNormQ 0`"*, discharged rather than asserted. -/
theorem sobolevNormQ_zero_eq_mixedL2Norm (c : MixedCoeffField d d) :
    sobolevNormQ (0 : ℝ) (mixedCoeffUncurry c) = mixedL2Norm c := by
  rw [sobolevNormQ, weightedCoeffSq_sobolevWeight_zero, mixedL2Norm, mixedL2NormSq]

/-! ## The bracket power is `coeffMeasure`-integrable above the threshold

Item 1 proves the two halves separately — each fibre integral is finite, and the fibre integrals are
summable. Mathlib's dominated differentiation wants a single `Integrable` on the product measure, so
the two halves are assembled here, once, through `CylinderFourier.
lintegral_coeffMeasure_eq_tsum_lintegral`. -/

/-- **The majorant profile is integrable on `count ⊗ volume` exactly above `q₀ = d`:**

    ∫_{CoeffIndex} ⟨k,η⟩^{-2q₀} d(count ⊗ volume)  =  K(d,q₀)  <  ∞ ,    for  d < q₀ .

Measurability is `CylinderFourier.measurable_weight_uncurry` at `sobolevWeight (-(2q₀))` — the
integrand *is* that weight, uncurried. Finiteness is Tonelli for `coeffMeasure`, then item 1's
`Limit.integrable_mixedBracket_rpow_neg` fibre by fibre and
`Limit.summable_integral_mixedBracket_rpow_neg` on the mode sum; the value is item 1's own named
constant `Limit.bracketMass`.

Regime: every `d`, every `q₀` with `(d : ℝ) < q₀`. **False at `q0 ≤ d`**, where the fibre integral
already diverges. -/
theorem integrable_mixedBracket_rpow_neg_coeffMeasure {q0 : ℝ} (hd : (d : ℝ) < q0) :
    Integrable (fun p : CoeffIndex d d => mixedBracket p.1 p.2 ^ (-(2 * q0)))
      (coeffMeasure d d) := by
  have hmeasP : Measurable (fun p : CoeffIndex d d => mixedBracket p.1 p.2 ^ (-(2 * q0))) :=
    measurable_weight_uncurry (measurable_sobolevWeight (-(2 * q0)))
  refine ⟨hmeasP.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hnn : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      (0 : ℝ) ≤ mixedBracket k η ^ (-(2 * q0)) :=
    fun k η => Real.rpow_nonneg (mixedBracket_pos k η).le _
  have henorm : ∀ p : CoeffIndex d d,
      ‖mixedBracket p.1 p.2 ^ (-(2 * q0))‖ₑ
        = ENNReal.ofReal (mixedBracket p.1 p.2 ^ (-(2 * q0))) :=
    fun p => Real.enorm_eq_ofReal (hnn p.1 p.2)
  have hfib : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖mixedBracket k η ^ (-(2 * q0))‖ₑ)
        = ENNReal.ofReal
            (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0))) := by
    intro k
    have h1 : (∫⁻ η : EuclideanSpace ℝ (Fin d), ‖mixedBracket k η ^ (-(2 * q0))‖ₑ)
        = ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (mixedBracket k η ^ (-(2 * q0))) :=
      lintegral_congr fun η => henorm (k, η)
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrable_mixedBracket_rpow_neg hd k)
      (Filter.Eventually.of_forall fun η => hnn k η)]
  calc (∫⁻ p : CoeffIndex d d, ‖mixedBracket p.1 p.2 ^ (-(2 * q0))‖ₑ ∂(coeffMeasure d d))
      = ∑' k : LatticeVec d,
          ∫⁻ η : EuclideanSpace ℝ (Fin d), ‖mixedBracket k η ^ (-(2 * q0))‖ₑ :=
        lintegral_coeffMeasure_eq_tsum_lintegral hmeasP.enorm.aemeasurable
    _ = ∑' k : LatticeVec d, ENNReal.ofReal
          (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * q0))) := tsum_congr hfib
    _ = ENNReal.ofReal (bracketMass d q0) := by
        rw [bracketMass, ENNReal.ofReal_tsum_of_nonneg
          (fun k => integral_mixedBracket_rpow_neg_nonneg q0 k)
          (summable_integral_mixedBracket_rpow_neg hd)]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ## The pointwise majorant of the frequency-wise energy derivative -/

/-- **The energy derivative is majorized by the product of the two envelopes:**

    | 2 Re( conj(h(s,k,η)) · F(k,η) ) |  ≤  2·S·C·⟨k,η⟩^{-2q₀} ,

whenever `h s` has envelope `S` and `F` has envelope `C`, both at the **same** order `q₀`.

This is the pointwise inequality the whole module runs on. Three steps and no fourth: the weight
`sobolevWeight 0` is `1`, `|Re z| ≤ ‖z‖` with `‖conj a · b‖ = ‖a‖·‖b‖`, and the two envelopes in
their divided form `Limit.EnvBound.norm_le_rpow_neg` (item 1), whose product splits the exponent by
`Real.rpow_add`.

⚠ **That the two factors carry the same order is the whole reason the plain threshold `q0 > d`
suffices here** — see the module docstring's comparison with item 7's `habs`, where the streaming
symbol costs one extra power of the bracket and the envelope route needs `q0 > 2d + 1`.

Regime: every `d`, every real `q₀` (**no** relation to `d` is used at this level — the threshold
enters only when the majorant is integrated), every `s`, every `(k, η)`. `h` enters only through its
value at `s`. -/
theorem abs_energyDeriv_zero_le {q0 S C : ℝ} (h : ℝ → MixedCoeffField d d)
    (F : MixedCoeffField d d) (s : ℝ) (hS : EnvBound q0 S (h s)) (hC : EnvBound q0 C F)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    |energyDeriv (0 : ℝ) h F s k η| ≤ 2 * S * C * mixedBracket k η ^ (-(2 * q0)) := by
  have hB0 : (0 : ℝ) ≤ mixedBracket k η ^ (-q0) :=
    Real.rpow_nonneg (mixedBracket_pos k η).le _
  have hsplit : mixedBracket k η ^ (-(2 * q0))
      = mixedBracket k η ^ (-q0) * mixedBracket k η ^ (-q0) := by
    rw [← Real.rpow_add (mixedBracket_pos k η)]; ring_nf
  have hA : ‖h s k η‖ ≤ S * mixedBracket k η ^ (-q0) := hS.norm_le_rpow_neg k η
  have hBd : ‖F k η‖ ≤ C * mixedBracket k η ^ (-q0) := hC.norm_le_rpow_neg k η
  have hre : |((starRingEnd ℂ) (h s k η) * F k η).re| ≤ ‖h s k η‖ * ‖F k η‖ := by
    calc |((starRingEnd ℂ) (h s k η) * F k η).re|
        ≤ ‖(starRingEnd ℂ) (h s k η) * F k η‖ := Complex.abs_re_le_norm _
      _ = ‖h s k η‖ * ‖F k η‖ := by rw [norm_mul, Complex.norm_conj]
  have hprod : ‖h s k η‖ * ‖F k η‖
      ≤ (S * mixedBracket k η ^ (-q0)) * (C * mixedBracket k η ^ (-q0)) :=
    mul_le_mul hA hBd (norm_nonneg _) (mul_nonneg hS.nonneg hB0)
  have hval : energyDeriv (0 : ℝ) h F s k η
      = 2 * ((starRingEnd ℂ) (h s k η) * F k η).re := by
    rw [energyDeriv, sobolevWeight_zero_apply_eq_one]; ring
  have habs : |2 * ((starRingEnd ℂ) (h s k η) * F k η).re|
      = 2 * |((starRingEnd ℂ) (h s k η) * F k η).re| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hval, habs, hsplit]
  nlinarith [hre, hprod]

/-! ## The dominating function — `MATH-P15a-uniqueness-assembly` residual (b)

This is the object the register entry says nobody constructs. It is a genuine function of the
frequency alone: **no time, no solution**, only the datum's envelope `S`, the horizon `T` and the
fixed parameters. That is exactly what `hasDerivAt_integral_of_dominated_loc_of_deriv_le` needs and
exactly what an `X_low`-controlled family cannot supply. -/

/-- **The constant of the dominating function**, `2·S·C_lin(S)` with
`C_lin = Limit.rhsEnvConstLin` (item 4) evaluated at the low-norm budget
`N = √K(d,q₀)·S` that item 1 produces from the same envelope `S`.

The two factors are the two slots of the energy derivative: one copy of the solution's envelope, one
copy of the vector field's. `C_lin` being **affine** in `S` (and not quadratic, as the landed
`Limit.rhsEnvConst` is) is `Limit/Existence/Barrier/ClosureLow.lean`'s point; here it only has to be
a number. Never evaluated; only its nonnegativity is read. -/
def energyDomConst (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W gamma Sf0 S : ℝ) : ℝ :=
  2 * S * rhsEnvConstLin d hε q0 T C_W gamma Sf0 (Real.sqrt (bracketMass d q0) * S) S

theorem energyDomConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W gamma Sf0 S : ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hSf0 : 0 ≤ Sf0) (hS : 0 ≤ S) :
    0 ≤ energyDomConst d hε q0 T C_W gamma Sf0 S := by
  have hN : (0 : ℝ) ≤ Real.sqrt (bracketMass d q0) * S := mul_nonneg (Real.sqrt_nonneg _) hS
  have hC := rhsEnvConstLin_nonneg d hε (q0 := q0) (T := T) (gamma := gamma) (Sf0 := Sf0)
    (N := Real.sqrt (bracketMass d q0) * S) (S := S) hT hCW hSf0 hN hS
  rw [energyDomConst]
  exact mul_nonneg (mul_nonneg (by norm_num) hS) hC

/-- **The dominating function of `GATE-H1(β)`, constructed.**

    G(k, η)  =  2·S·C_lin(S) · ⟨k,η⟩^{-2q₀} .

`MATH-P15a-uniqueness-assembly` residual (b) says the P15a assembly *"does not construct that
function"* and discharges `Limit.sq_sobolevNormQ_hasDerivAt`'s domination slot only at the
stationary family, where the derivative is `hasDerivAt_const`. **This is that function**, at the
regularized vector field and at order `q = 0`; it dominates the energy derivative of *every*
solution of the Duhamel identity whose envelope on the window is `S`, stationary or not.

It is constructible here and not at P15a for one structural reason: the envelope class supplies a
`(k, η)`-uniform pointwise majorant, and an `X_low` class supplies only an integrated one. -/
def energyDomFun (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W gamma Sf0 S : ℝ) :
    CoeffIndex d d → ℝ :=
  fun p => energyDomConst d hε q0 T C_W gamma Sf0 S * mixedBracket p.1 p.2 ^ (-(2 * q0))

/-- **The dominating function is integrable**, which is the half of residual (b) that carries the
`q₀` threshold: it is `integrable_mixedBracket_rpow_neg_coeffMeasure` times a constant, so it is
finite exactly for `d < q₀` and for no smaller order. -/
theorem integrable_energyDomFun (d : ℕ) {ε : ℝ} (hε : 0 < ε) (T C_W gamma Sf0 S : ℝ)
    {q0 : ℝ} (hd : (d : ℝ) < q0) :
    Integrable (energyDomFun d hε q0 T C_W gamma Sf0 S) (coeffMeasure d d) :=
  (integrable_mixedBracket_rpow_neg_coeffMeasure hd).const_mul _

/-! ## Item 8 — the field-level energy identity -/

/-- **Blueprint item 8: the squared `L²` norm of a Duhamel solution is differentiable, and its
derivative is twice the real part of the pairing with the vector field.**

    d/ds ‖w(s)‖²_{L²}  |_{s=t}  =  2 Re ⟪ w(t) , R_ε[f⁰](t, w(t)) ⟫ .

Everything analytic is `Limit.sq_sobolevNormQ_hasDerivAt` at `q := 0`; what this theorem adds is the
discharge of every one of its side conditions from the envelope class, and in particular of the
**integrable dominating function** `Limit.energyDomFun`, which is
`MATH-P15a-uniqueness-assembly` residual (b) and which the module docstring restates in full.

Slot by slot, so that nothing is smuggled:
* `hmeas`/`hFmeas` — fibre continuity (`hcont`, and `Limit.continuous_regProfileRhsZero_fibre` for
  the vector field) through `CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`;
* `hfin`/`hFfin` — item 1's bridge `Limit.envBound_mixedCoeffL2` at `d < q₀`, applied to `w t` and,
  through item 4, to `R_ε[f⁰](t, w t)`;
* `hderiv` — the hypothesis `hderiv` below, the pointwise form the Duhamel identity produces
  (`Limit.hasDerivAt_of_duhamel` supplies it at every solution of the barrier's chain);
* `G`/`hdom` — `Limit.energyDomFun`, `Limit.integrable_energyDomFun`,
  `Limit.abs_energyDeriv_zero_le`.

⚠ **The `q₀` threshold is `d < q₀`, the blueprint's prediction, and this was measured rather than
copied.** Item 7 found the analogous prediction wrong by `d + 1` orders; the reason it does not
recur is that item 4's conclusion is an envelope at the plain order `q₀`, `𝒟ₜ`'s bracket having
already been paid inside its constant. See the module docstring.

Regime: a single real `t` with a radius `r > 0`; every hypothesis on `w` is on the **open** window
`Set.Ioo (t − r) (t + r)` and nothing is asked of `w` outside it. Every `d`, every `0 < ε`, every
`q₀` with `(d : ℝ) < q₀`, every `T` dominating `|s|` on the window, **no sign condition on `t`**.

Faithfulness: exact — the source performs this differentiation in one sentence, with no label, and
the Lean statement carries no weakening of it: the added hypotheses are the regularity and envelope
data that make the interchange of `∂_t` with `∑'_k ∫ dη` legitimate on this carrier, all of which
GATE C(C-i)'s barrier slots and item 1 supply. -/
theorem sq_mixedL2Norm_hasDerivAt_of_duhamel {ε q0 Sf0 S C_W gamma T r t : ℝ}
    (hε : 0 < ε) (hd : (d : ℝ) < q0) (hSf0 : 0 ≤ Sf0) (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (W : LatticeVec d → ℂ)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma)))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0 : EnvBound (q0 + 1) Sf0 (f0 0))
    (hf0cont : ∀ m : LatticeVec d, Continuous (f0 0 m))
    {w : ℝ → MixedCoeffField d d} (hr : 0 < r)
    (hwin : ∀ s ∈ Set.Ioo (t - r) (t + r), |s| ≤ T)
    (hcont : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : LatticeVec d, Continuous (w s k))
    (henv : ∀ s ∈ Set.Ioo (t - r) (t + r), EnvBound q0 S (w s))
    (hderiv : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ (k : LatticeVec d)
        (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun σ => w σ k η) (regProfileRhsZero ε W f0 s (w s) k η) s) :
    HasDerivAt (fun s => mixedL2Norm (w s) ^ 2)
      (2 * (coeffPairing (w t) (regProfileRhsZero ε W f0 t (w t))).re) t := by
  classical
  have hq0 : (0 : ℝ) ≤ q0 := le_trans (Nat.cast_nonneg d) hd.le
  have htI : t ∈ Set.Ioo (t - r) (t + r) := ⟨by linarith, by linarith⟩
  -- the truncated field: `sq_sobolevNormQ_hasDerivAt` asks for measurability at **every** real
  -- time, and the barrier's `w` is only controlled on the window
  set h : ℝ → MixedCoeffField d d :=
    fun s => if s ∈ Set.Ioo (t - r) (t + r) then w s else 0 with hhdef
  have hhw : ∀ s ∈ Set.Ioo (t - r) (t + r), h s = w s := by
    intro s hs; rw [hhdef]; exact if_pos hs
  have hh0 : ∀ s : ℝ, s ∉ Set.Ioo (t - r) (t + r) → h s = 0 := by
    intro s hs; rw [hhdef]; exact if_neg hs
  have hfib : ∀ (s : ℝ) (k : LatticeVec d), Continuous (h s k) := by
    intro s k
    by_cases hs : s ∈ Set.Ioo (t - r) (t + r)
    · rw [hhw s hs]; exact hcont s hs k
    · rw [hh0 s hs]; exact continuous_const
  have hmeasAll : ∀ s : ℝ,
      AEStronglyMeasurable (mixedCoeffUncurry (h s)) (coeffMeasure d d) := fun s =>
    CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice
      (fun k => (hfib s k).aestronglyMeasurable)
  -- item 1 at every time of the window: the envelope puts `w s` in `L²` and bounds its norm
  have hL2 : ∀ s ∈ Set.Ioo (t - r) (t + r),
      MixedCoeffL2 (w s) ∧ mixedL2Norm (w s) ≤ Real.sqrt (bracketMass d q0) * S :=
    fun s hs => envBound_mixedCoeffL2 hq0 hd (hcont s hs) (henv s hs)
  -- item 4 at every time of the window, at the low-norm budget item 1 just produced
  have hrhsenv : ∀ s ∈ Set.Ioo (t - r) (t + r),
      EnvBound q0 (rhsEnvConstLin d hε q0 T C_W gamma Sf0
          (Real.sqrt (bracketMass d q0) * S) S) (regProfileRhsZero ε W f0 s (w s)) :=
    fun s hs => envBound_regProfileRhsZero_of_mixedL2 hε hq0 (hwin s hs) hSf0 hCW hgam W hW hf0
      (henv s hs) (fun k => (hcont s hs k).aestronglyMeasurable) (hL2 s hs).1 (hL2 s hs).2
  have hrhscont : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ k : LatticeVec d,
      Continuous (fun η => regProfileRhsZero ε W f0 s (w s) k η) :=
    fun s hs k => continuous_regProfileRhsZero_fibre hε W s hf0cont (w s) (hcont s hs) k
  have hrhsL2 : ∀ s ∈ Set.Ioo (t - r) (t + r),
      MixedCoeffL2 (regProfileRhsZero ε W f0 s (w s)) :=
    fun s hs => (envBound_mixedCoeffL2 hq0 hd (hrhscont s hs) (hrhsenv s hs)).1
  -- the two finiteness slots, at `t`
  have hfin : weightedCoeffSq (sobolevWeight (0 : ℝ)) (mixedCoeffUncurry (h t)) ≠ ⊤ := by
    rw [hhw t htI, weightedCoeffSq_sobolevWeight_zero]
    exact (hL2 t htI).1.ne
  have hFfin : weightedCoeffSq (sobolevWeight (0 : ℝ))
      (mixedCoeffUncurry (regProfileRhsZero ε W f0 t (w t))) ≠ ⊤ := by
    rw [weightedCoeffSq_sobolevWeight_zero]
    exact (hrhsL2 t htI).ne
  have hFmeas : AEStronglyMeasurable
      (mixedCoeffUncurry (regProfileRhsZero ε W f0 t (w t))) (coeffMeasure d d) :=
    CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice
      (fun k => (hrhscont t htI k).aestronglyMeasurable)
  -- the pointwise derivative, transported to the truncated field
  have hderiv' : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ (k : LatticeVec d)
      (η : EuclideanSpace ℝ (Fin d)),
      HasDerivAt (fun σ => h σ k η) (regProfileRhsZero ε W f0 s (w s) k η) s := by
    intro s hs k η
    refine (hderiv s hs k η).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with σ hσ
    rw [hhw σ hσ]
  -- **the item's whole content**: the integrable dominating function
  have hdom : ∀ s ∈ Set.Ioo (t - r) (t + r), ∀ p : CoeffIndex d d,
      |energyDeriv (0 : ℝ) h (regProfileRhsZero ε W f0 s (w s)) s p.1 p.2|
        ≤ energyDomFun d hε q0 T C_W gamma Sf0 S p := by
    intro s hs p
    have hSs : EnvBound q0 S (h s) := by rw [hhw s hs]; exact henv s hs
    exact abs_energyDeriv_zero_le h (regProfileRhsZero ε W f0 s (w s)) s hSs
      (hrhsenv s hs) p.1 p.2
  have hmain := sq_sobolevNormQ_hasDerivAt (0 : ℝ) h (regProfileRhsZero ε W f0 t (w t))
    (fun s => regProfileRhsZero ε W f0 s (w s)) hr rfl hmeasAll hFmeas hfin hFfin hderiv'
    (energyDomFun d hε q0 T C_W gamma Sf0 S)
    (integrable_energyDomFun d hε T C_W gamma Sf0 S hd) hdom
  rw [sobolevMulCoeff_zero, sobolevMulCoeff_zero, hhw t htI] at hmain
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds htI] with s hs
  rw [hhw s hs, sobolevNormQ_zero_eq_mixedL2Norm]

end

end Limit

end LandauDamping
