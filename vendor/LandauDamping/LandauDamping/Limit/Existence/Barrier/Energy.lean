import LandauDamping.Limit.Existence.Barrier.Cancellation
import LandauDamping.Limit.Existence.Barrier.L2Class
import LandauDamping.Limit.CauchyRepair.UniqClass
import LandauDamping.Limit.CauchyRepair.UniqDerived
import LandauDamping.Limit.CauchyRepair.Symbol
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SymbolConstants

/-!
# P20 barrier, item 7 — `eq:P00-L2-identity`'s quadratic half

`_formalization/p20_apriori_barrier.blueprint.md` §6 item 7, the packet's central estimate and the
one its §8 priced at low confidence (risk **R1**).

## The mathematical content: the exact skew-cancellation

`lem:P00-L2` says that the quadratic term of `eq:reg-profile` contributes **exactly nothing** to
`d/dt‖f_ε‖²_{L²}`:

    Re ⟪ f_ε , S_ε(𝓕_ε[f_ε]·𝒟ₜ S_ε f_ε) ⟫ = 0 .

This is the classical skew-cancellation of a quadratic Vlasov-type nonlinearity. The source proves
it by integrating `𝓕_ε[f]·𝒟ₜ|S_ε f|²` by parts against the divergence-free identity
`𝒟ₜ·𝓕_ε[f] = 0` (`eq:P00-divfree`), with no boundary term by periodicity in `z` and decay in `v`.

**On this carrier the identity is already proved, and it was proved for a different packet.**
`Limit.re_inner_sobolev_shear_eq_re_inner_comm` (P15a Layer B, `eq:P15a-exact-cancel`) says

    Re⟪⟨∇⟩^q g , ⟨∇⟩^q(Φ·𝒟ₜ g)⟫ = Re⟪⟨∇⟩^q g , Ĉ[g]⟫ ,

with `Ĉ[g] = Limit.commCoeff q t E g` carrying the factor `⟨k,η⟩^q − ⟨k−ℓ, η−tℓ⟩^q`. **At `q = 0`
that factor is `1 − 1 = 0`**, so `commCoeff 0 = 0` unconditionally (`commCoeff_order_zero`) and the
identity degenerates to `Re⟪g, Φ·𝒟ₜg⟫ = 0`, which is `eq:P00-L2-identity`'s quadratic half verbatim.
**The prediction of blueprint §7.1 — that the cancellation is something to instantiate rather than
something to build — is confirmed: it specializes exactly as printed, at
`E := 𝓕_ε[c](t)`, `g := S_ε c`, `q := 0`.** The only algebra between the two statements is
`Limit.coeffPairing_Seps_symm` (item 5), which moves the outer `S_ε` of `Limit.regQuad` across the
pairing so that the self-pairing is at `S_ε c` on both sides.

Underneath, the cancellation is *not* the source's integration by parts — this carrier has none
(`Limit/CauchyRepair/Cancellation.lean:13–18`) — but the equivalent Fourier-side symmetrization
along the involution `Θ(k,ℓ) = (k−ℓ, −ℓ)`, whose three ingredients are the shear invariance of the
streaming symbol (`Nonlinear.dtSymbol_shift`, which **is** `eq:P00-divfree` in Fourier variables),
the anti-selfadjointness `conj(p_j) = −p_j` (`Limit.conj_dtSymbol`), and the realness of the field
`E(−ℓ) = conj(E(ℓ))` (`Limit.fieldCoeff_conj`, item 6).

## The eight analytic licences, and what each one actually cost

A Fourier-side symmetrization has to rearrange a `tsum` of Bochner integrals, and Mathlib's `tsum`
is `0` on the divergent branch, so each rearrangement needs an explicit licence. Those licences are
`Limit.CancelLicense`'s fields (`Limit/CauchyRepair/UniqClass.lean:185–229`), and the sibling
register entry `MATH-P15a-uniqueness-assembly` residual (a) prices deriving them from
*unregularized* size data at **400–600 lines and refuses to do it there**. **They are discharged
here** (`cancelLicense_reg`), from `0 < ε` plus a pointwise bound on the datum plus fibre
continuity, in well under a hundred lines. Field by field, against the blueprint's prediction:

* `h1`, the top-order `tsum` split — `Π_ε`'s finite mode support: the family vanishes off
  `Limit.regModes`. *Predicted, and correct.*
* `h2`, the commutator `tsum` split — **free at `q = 0`**: every term carries the factor
  `⟨k,η⟩⁰ − ⟨k−ℓ, η−tℓ⟩⁰ = 0`. *Not predicted; cheaper than predicted.*
* `hmeas` — fibre continuity of `c` and of `σ_ε` (`continuous_Seps_fibre`), plus the landed
  `Limit.measurable_dtSymbol_fibre`. *Not predicted.*
* `hint`, the `ℓ`-summed row in `L¹` — finite support in `ℓ`, then the Gaussian majorant per
  fibre. *Predicted, and correct.*
* `habs`, absolute convergence over the product lattice — finite support in `ℓ` **and** the
  Gaussian's decay in `k`. *Predicted from item 1's bridge at `q0 > d`; the actual route is
  different — see below.*
* `hIA` — finite support in `ℓ`, then integrability per fibre. *Not predicted.*
* `hIC` and `hSC` — **free at `q = 0`**, since `commCoeff 0 = 0`. *Not predicted; free.*
* `hcommmeas`, a ninth field that the cancellation does not consume — **free at `q = 0`**.

**The one prediction that did not hold, and what replaced it.** The blueprint expected the
`k`-summability and `η`-integrability to come from item 1's envelope⇒`L²` bridge
(`Limit.envBound_mixedCoeffL2`) at `q0 > d`. That route does not close: the streaming symbol
contributes a factor `‖η − t·k‖`, so the integrand carries **one power of the bracket more** than
the envelope pays for, and spending the envelope on it would need `q0 > 2d + 1` rather than
`q0 > d`. What closes instead is the **Gaussian regularizer itself**. `S_ε`'s symbol is
`σ_ε(k,η) = e^{−ε²⟨k,η⟩²}`, and the landed `Limit.bracket_mul_sepsSymbol_le` already knows it pays
for **one** power of the bracket at the price `ε⁻¹`; `bracket_pow_mul_sepsSymbol_le` below extends
that to *every even* power, so

    ⟨k,η⟩·σ_ε(k,η) ≤ C(d,ε)·⟨k,η⟩^{−2(d+1)} ,

which is `bracket_mul_sepsSymbol_le_rpow_neg`. The bracket that `𝒟ₜ` spends is paid, and `2(d+1)`
orders of decay are left over — exactly what `Limit.integrable_mixedBracket_rpow_neg` and
`Limit.summable_integral_mixedBracket_rpow_neg` (blueprint item 1's own convergence machinery, at
the *fixed* order `d + 1 > d`) consume. **Consequence: item 7 carries no `q0` threshold at all.**
It needs only that the datum be pointwise bounded, so `MATH-P20-barrier-q0-threshold`'s `q0 > d`
is a hypothesis of items 1 and 8 and **not** of this one.

## Two theorems, and why both

* `re_coeffPairing_regQuad_eq_zero_of_license` is the blueprint's item 7 as approved: the identity
  under `Limit.CancelLicense` — i.e. with the eight licences taken as hypotheses — plus the two
  conjugate symmetries. It is the statement whose faithfulness the blueprint records.
* `re_coeffPairing_regQuad_eq_zero` is the same identity with the licences **discharged**. It is
  strictly stronger, and it is the form items 8–11 can actually use, since a barrier argument has
  no independent handle on a `tsum`'s convergence. Its hypotheses are exactly `0 < ε`, the
  pointwise bound, fibre continuity, and the two conjugate symmetries — nothing else.

The pointwise bound is deliberately `∀ k η, ‖c k η‖ ≤ S` rather than `Limit.EnvBound q0 S c`: it is
what the proof uses, it is strictly weaker, and `Limit.EnvBound.norm_le` supplies it in one step at
every envelope-carrying call site. Fibre continuity is what GATE C(C-i) already put on the
barrier's quantified `w`, so it is free downstream.

## Interval and regime

Every `d` (including `d = 0`), every `0 < ε`, every real `t` **with no sign condition and no
horizon restriction** — the identity is exact, not an estimate, so nothing degenerates at large
`|t|`; the `t`-dependence enters only the majorant constant `quadPairConst`, through the factor
`1 + |t|` that `Limit.norm_dtSymbol_le` carries. Every kernel symbol `W` (no decay hypothesis: the
regularizer's `Π_ε` cut-off, not `Ŵ`'s decay, is what makes the mode sum finite) and every
coefficient field with the two conjugate symmetries, a pointwise bound and continuous fibres.
Nonvacuous: at `c = 0` every hypothesis holds and both sides are `0`, and at any real even datum
with `Ŵ` real and even the hypotheses hold with a nonzero field.

## Sesquilinearity

`Limit.coeffPairing` conjugates its **first** slot, matching Mathlib's `inner`; the source writes
`⟪f, S_ε(…)⟫` with the conjugate on `f`, which is the same convention. See
`run_acceleration.md` §3.2.

## Source

`IntakeTex/P00_regularized_profile_vp_gwp_pedantic.tex`, `lem:P00-L2` and `eq:P00-L2-identity`
(the quadratic half; the background half is item 9's business). `lem:P04-S-basic` enters through
`Limit.coeffPairing_Seps_symm`. Register entries `MATH-P08-Wreal` (third live consumer),
`MATH-P15a-uniqueness-assembly` (residual (a): the eight licences, refused there, discharged here
for the regularized field only — the unregularized side of that entry is untouched),
`MATH-P18-shearsummable-reg`, `MATH-P20-barrier-q0-threshold` (**not** triggered by this module).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace GaussianSymbol Geometry MeasureTheory PeriodicBox

open scoped ComplexConjugate ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The Gaussian gain at an arbitrary even order

`Limit.bracket_mul_sepsSymbol_le` (`Existence/Envelope.lean`) pays for **one** power of the bracket
with the constant `ε⁻¹`. The barrier's pairing needs one power for `𝒟ₜ` *and* enough decay left
over to make a lattice-times-fibre integral converge, so the same mechanism is run at an arbitrary
even order here. -/

/-- **The constant of the Gaussian gain at order `2n`**, `μ(n)/ε^{2n}` with `μ(n) = nⁿe^{−n}` the
maximum of `w ↦ wⁿe^{−w}` (`GaussianSymbol.pow_mul_exp_neg_le`). Never evaluated; only its
nonnegativity is read. -/
def sepsGain (ε : ℝ) (n : ℕ) : ℝ := ((n : ℝ) ^ n * Real.exp (-(n : ℝ))) / ε ^ (2 * n)

theorem sepsGain_nonneg {ε : ℝ} (hε : 0 < ε) (n : ℕ) : 0 ≤ sepsGain ε n :=
  div_nonneg (by positivity) (pow_pos hε (2 * n)).le

/-- **The Gaussian symbol beats every even power of the mixed bracket:**

    ⟨k,η⟩^{2n} · σ_ε(k,η) ≤ μ(n)/ε^{2n} .

`GaussianSymbol.pow_mul_exp_neg_le` at `w := ε²⟨k,η⟩²`, which is exactly `σ_ε`'s exponent — no
square root and no `√2` bookkeeping, because the substitution is at the *squared* variable. The
odd orders are not needed and are not stated.

Regime: every `d`, every `0 < ε`, every `n`, every `(k, η)`. No hypothesis on the datum. -/
theorem bracket_pow_mul_sepsSymbol_le {ε : ℝ} (hε : 0 < ε) (n : ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η ^ (2 * n) * sepsSymbol ε k η ≤ sepsGain ε n := by
  have hB : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have hw : (0 : ℝ) ≤ ε ^ 2 * mixedBracket k η ^ 2 := by positivity
  have hkey := pow_mul_exp_neg_le n hw
  have hlhs : (ε ^ 2 * mixedBracket k η ^ 2) ^ n
      = ε ^ (2 * n) * mixedBracket k η ^ (2 * n) := by
    rw [mul_pow, ← pow_mul, ← pow_mul]
  have hexp : Real.exp (-(ε ^ 2 * mixedBracket k η ^ 2)) = sepsSymbol ε k η := by
    rw [sepsSymbol_def, neg_mul]
  rw [hlhs, hexp] at hkey
  have hden : (0 : ℝ) < ε ^ (2 * n) := by positivity
  rw [sepsGain, le_div_iff₀ hden]
  calc mixedBracket k η ^ (2 * n) * sepsSymbol ε k η * ε ^ (2 * n)
      = ε ^ (2 * n) * mixedBracket k η ^ (2 * n) * sepsSymbol ε k η := by ring
    _ ≤ (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := hkey

/-- **The Gaussian pays for the streaming bracket and still leaves `2(d+1)` orders of decay:**

    ⟨k,η⟩ · σ_ε(k,η) ≤ C(d,ε) · ⟨k,η⟩^{−2(d+1)} .

This single inequality is what makes every analytic licence of item 7 unconditional at `ε > 0`, and
it is the module docstring's "one prediction that did not hold": the blueprint expected the
envelope at `q0 > d` to supply the decay, and the envelope cannot, because `𝒟ₜ`'s symbol costs a
power of the bracket that the envelope's order has already been spent on. The exponent `−2(d+1)` is
chosen so that `Limit.integrable_mixedBracket_rpow_neg` and
`Limit.summable_integral_mixedBracket_rpow_neg` apply at the fixed order `q0 := d + 1`, which
clears their threshold `d < q0` with no hypothesis at all.

Route: `bracket_pow_mul_sepsSymbol_le` at `n := d + 2`, i.e. at the even order `2d + 4`, then one
power spent on `𝒟ₜ` and one thrown away by `⟨k,η⟩ ≥ 1` — the slack is deliberate, since the
constant is never evaluated.

Regime: every `d`, every `0 < ε`, every `(k, η)`. All powers on the right are `Real.rpow`. -/
theorem bracket_mul_sepsSymbol_le_rpow_neg {ε : ℝ} (hε : 0 < ε) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    mixedBracket k η * sepsSymbol ε k η
      ≤ sepsGain ε (d + 2) * mixedBracket k η ^ (-(2 * ((d : ℝ) + 1))) := by
  have hBpos : (0 : ℝ) < mixedBracket k η := mixedBracket_pos k η
  have hB1 : (1 : ℝ) ≤ mixedBracket k η := one_le_mixedBracket k η
  have hσ0 : (0 : ℝ) ≤ sepsSymbol ε k η := sepsSymbol_nonneg ε k η
  have hP : (0 : ℝ) < mixedBracket k η ^ (2 * d + 2) := pow_pos hBpos _
  have hrpow : mixedBracket k η ^ (-(2 * ((d : ℝ) + 1)))
      = (mixedBracket k η ^ (2 * d + 2))⁻¹ := by
    rw [← Real.rpow_natCast (mixedBracket k η) (2 * d + 2), ← Real.rpow_neg hBpos.le]
    congr 1
    push_cast
    ring
  have hsucc : mixedBracket k η ^ (2 * d + 3)
      = mixedBracket k η ^ (2 * d + 2) * mixedBracket k η := by
    rw [show 2 * d + 3 = (2 * d + 2) + 1 from rfl, pow_succ]
  have hkey := bracket_pow_mul_sepsSymbol_le hε (d + 2) k η
  rw [hrpow, ← div_eq_mul_inv, le_div_iff₀ hP]
  calc mixedBracket k η * sepsSymbol ε k η * mixedBracket k η ^ (2 * d + 2)
      = mixedBracket k η ^ (2 * d + 3) * sepsSymbol ε k η := by rw [hsucc]; ring
    _ ≤ mixedBracket k η ^ (2 * (d + 2)) * sepsSymbol ε k η :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB1 (by omega)) hσ0
    _ ≤ sepsGain ε (d + 2) := hkey

/-! ## The two degeneracies at order `q = 0`

These are the reason the P15a cancellation specializes to `lem:P00-L2` rather than merely bounding
it: at order `0` the weight is `1` and the commutator is `0`, both *identically* and with no
hypothesis. -/

/-- **At order `0` the Sobolev rescaling is the identity**, `⟨k,η⟩⁰ = 1` by `Real.rpow_zero` —
unconditionally, since `Real.rpow` at exponent `0` is `1` even at base `0`.

Regime: every `d`, every coefficient field. -/
theorem sobolevMulCoeff_zero (g : MixedCoeffField d d) : sobolevMulCoeff (0 : ℝ) g = g := by
  funext k η
  rw [sobolevMulCoeff_apply, Real.rpow_zero, Complex.ofReal_one, one_mul]

/-- **At order `0` the commutator field vanishes identically.**

`Limit.commCoeff q t E g` carries the factor `⟨k,η⟩^q − ⟨k−ℓ, η−tℓ⟩^q` in every term; at `q = 0`
both powers are `1` by `Real.rpow_zero` and the factor is `0`, so every term of the lattice sum is
`0` and the `tsum` is `0` on the nose — no summability licence is needed, because a `tsum` of the
zero family is `0` whether or not anything converges.

**This is the whole reason `eq:P15a-exact-cancel` degenerates to `eq:P00-L2-identity`**, and it is
what makes three of `Limit.CancelLicense`'s fields (`h2`, `hIC`, `hSC` — and the unconsumed
`hcommmeas`) free rather than cheap.

Regime: every `d`, every real `t` (no sign condition), every field `E` and every datum `g`. -/
theorem commCoeff_order_zero (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d) :
    commCoeff (0 : ℝ) t E g = fun _ _ => (0 : ℂ) := by
  funext k η
  rw [commCoeff_apply]
  have hterm : ∀ l : LatticeVec d, (∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ (0 : ℝ)
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (0 : ℝ) : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)) = 0 := by
    intro l
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Real.rpow_zero, Real.rpow_zero, sub_self, Complex.ofReal_zero, mul_zero, zero_mul]
  rw [tsum_congr hterm, tsum_zero]

/-! ## Continuity of the regularized fibres

`hmeas` is the one licence that is genuinely about the datum rather than about the regularizer, and
fibre continuity — GATE C(C-i)'s first added slot on the barrier's quantified `w` — is exactly what
supplies it. -/

/-- The Gaussian symbol is continuous in the velocity frequency at a frozen mode: the exponent is a
polynomial in `CylinderFourier.mixedBracket`, which is continuous.

Regime: every `ε` (no sign condition), every `d`, every `k`. -/
theorem continuous_sepsSymbol_fibre (ε : ℝ) (k : LatticeVec d) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k η := by
  have h : Continuous fun η : EuclideanSpace ℝ (Fin d) =>
      -(ε ^ 2) * mixedBracket k η ^ 2 := ((continuous_mixedBracket k).pow 2).const_mul _
  exact Real.continuous_exp.comp h

/-- `S_ε` preserves fibre continuity — its symbol is a continuous real multiplier.

Regime: every `ε` (no sign condition), every `d`, every mode `k` whose fibre is continuous. -/
theorem continuous_Seps_fibre (ε : ℝ) {c : MixedCoeffField d d} {k : LatticeVec d}
    (hc : Continuous (c k)) : Continuous (Seps ε c k) :=
  (Complex.continuous_ofReal.comp (continuous_sepsSymbol_fibre ε k)).mul hc

/-! ## The row mass of the regularized field -/

/-- **The `ℓ`-row mass of the regularized field**, `Σ_j ‖𝓕_ε[c](t,ℓ)_j‖`.

Named because it is the `ℓ`-profile of every majorant below, and because it is **summable with no
hypothesis on the datum, on the potential or on the time**: it vanishes off `Limit.regModes`, the
finite support of `Π_ε` (`Limit.fieldCoeff_eq_zero_of_not_mem_regModes`). This is the structural
advantage of the regularized setting over the unregularized one that
`MATH-P15a-uniqueness-assembly` refused, and it is what makes the `ℓ`-side of every licence free.

Faithfulness: exact (a definition; no source label). -/
def fieldRowMass (ε : ℝ) (W : LatticeVec d → ℂ) (c : MixedCoeffField d d) (t : ℝ)
    (l : LatticeVec d) : ℝ :=
  ∑ j : Fin d, ‖fieldCoeff ε W c t l j‖

theorem fieldRowMass_nonneg (ε : ℝ) (W : LatticeVec d → ℂ) (c : MixedCoeffField d d) (t : ℝ)
    (l : LatticeVec d) : 0 ≤ fieldRowMass ε W c t l :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem fieldRowMass_eq_zero_of_not_mem_regModes {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (c : MixedCoeffField d d) (t : ℝ) {l : LatticeVec d} (hl : l ∉ regModes (d := d) hε) :
    fieldRowMass ε W c t l = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j, norm_zero]

/-- The row mass is summable at every `0 < ε`, with no hypothesis of any other kind: it is
supported on the finite set `Limit.regModes`. -/
theorem summable_fieldRowMass {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    (c : MixedCoeffField d d) (t : ℝ) : Summable (fieldRowMass ε W c t) := by
  classical
  exact summable_of_ne_finset_zero (s := regModes (d := d) hε) fun l hl =>
    fieldRowMass_eq_zero_of_not_mem_regModes hε W c t hl

/-! ## The pointwise majorant of the pairing integrand

Everything analytic in this module is read off one pointwise bound, and that bound is where the
Gaussian is spent. -/

/-- **The constant of item 7's pairing majorant**, `S²·(1+|t|)·C_Gauss(d,ε)`.

The three factors are the three things the integrand costs: `S²` for the two copies of the datum,
`1 + |t|` for `Limit.norm_dtSymbol_le`'s `t`-dependence of the streaming symbol, and
`sepsGain ε (d+2)` for the Gaussian that pays the bracket. Never evaluated. -/
def quadPairConst (d : ℕ) (ε t S : ℝ) : ℝ :=
  S ^ 2 * ((1 + |t|) * sepsGain ε (d + 2))

theorem quadPairConst_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) (t S : ℝ) :
    0 ≤ quadPairConst d ε t S :=
  mul_nonneg (sq_nonneg S)
    (mul_nonneg (by positivity) (sepsGain_nonneg hε (d + 2)))

/-- **The pointwise majorant of the shear-pairing integrand at the regularized field:**

    ‖ conj(S_ε c(k,η)) · Σ_j 𝓕_ε[c](t,ℓ)_j p_j(k,η) S_ε c(k−ℓ, η−tℓ) ‖
      ≤ Λ(ℓ) · C(d,ε,t,S) · ⟨k,η⟩^{−2(d+1)} ,

with `Λ` the row mass and `C` `quadPairConst`. **This is the estimate the whole module runs on**;
`hint`, `habs` and `hIA` are each one integration or summation of it.

Where each factor goes, and why the bound is uniform in `ℓ` and in `k`:

* the shifted copy `S_ε c(k−ℓ, η−tℓ)` is bounded by `S` outright, using `σ_ε ≤ 1`
  (`FieldTrace.sepsSymbol_le_one`) — no decay is asked of it, which is what keeps the estimate free
  of any relation between `k` and `ℓ`;
* the streaming symbol costs `(1+|t|)·⟨k,η⟩` (`Limit.norm_dtSymbol_le`) — the `t`-factor is that
  lemma's disclosed departure from the source, and it is harmless here because item 7 is an
  identity, not a bound;
* the outer copy `conj(S_ε c(k,η))` supplies `σ_ε(k,η)·S`, and `⟨k,η⟩·σ_ε(k,η)` is then
  `bracket_mul_sepsSymbol_le_rpow_neg`. **This is the only place the Gaussian is spent, and it is
  spent once.**

Regime: every `d`, every `0 < ε`, every real `t` (no sign condition), every `(k, ℓ, η)`, every `W`,
every pointwise-bounded datum. No measurability, no continuity, no summability. -/
theorem norm_shearPairingIntegrand_le {ε S : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {c : MixedCoeffField d d} (hbdd : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖c k η‖ ≤ S) (t : ℝ) (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l η‖
      ≤ fieldRowMass ε W c t l * quadPairConst d ε t S
          * mixedBracket k η ^ (-(2 * ((d : ℝ) + 1))) := by
  classical
  have hS0 : (0 : ℝ) ≤ S := le_trans (norm_nonneg _) (hbdd 0 0)
  have hσ0 : (0 : ℝ) ≤ sepsSymbol ε k η := sepsSymbol_nonneg ε k η
  have hB0 : (0 : ℝ) ≤ mixedBracket k η := mixedBracket_nonneg k η
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  -- the shifted copy of the datum: bounded outright, no decay asked of it
  have hshift : ‖Seps ε c (k - l) (η - t • latticeToEuclidean l)‖ ≤ S := by
    rw [Seps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sepsSymbol_nonneg ε (k - l) (η - t • latticeToEuclidean l))]
    calc sepsSymbol ε (k - l) (η - t • latticeToEuclidean l)
            * ‖c (k - l) (η - t • latticeToEuclidean l)‖
        ≤ 1 * S :=
          mul_le_mul (sepsSymbol_le_one _ _ _) (hbdd _ _) (norm_nonneg _) zero_le_one
      _ = S := one_mul S
  -- the outer copy: this is the factor the Gaussian will be spent on
  have houter : ‖(starRingEnd ℂ) (Seps ε c k η)‖ ≤ sepsSymbol ε k η * S := by
    rw [Complex.norm_conj, Seps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hσ0]
    exact mul_le_mul_of_nonneg_left (hbdd k η) hσ0
  -- the shear sum, with the streaming symbol's bracket kept explicit
  have hsum : ‖∑ j : Fin d, fieldCoeff ε W c t l j * Nonlinear.dtSymbol t k η j
        * Seps ε c (k - l) (η - t • latticeToEuclidean l)‖
      ≤ fieldRowMass ε W c t l * ((1 + |t|) * mixedBracket k η) * S := by
    calc ‖∑ j : Fin d, fieldCoeff ε W c t l j * Nonlinear.dtSymbol t k η j
            * Seps ε c (k - l) (η - t • latticeToEuclidean l)‖
        ≤ ∑ j : Fin d, ‖fieldCoeff ε W c t l j * Nonlinear.dtSymbol t k η j
            * Seps ε c (k - l) (η - t • latticeToEuclidean l)‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖fieldCoeff ε W c t l j‖ * ((1 + |t|) * mixedBracket k η) * S := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left (norm_dtSymbol_le t k η j) (norm_nonneg _))
            hshift (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_nonneg ht0 hB0))
      _ = fieldRowMass ε W c t l * ((1 + |t|) * mixedBracket k η) * S := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, fieldRowMass]
  -- assemble, and spend the Gaussian on `⟨k,η⟩·σ_ε(k,η)`
  have hgain := bracket_mul_sepsSymbol_le_rpow_neg (d := d) hε k η
  have hrow0 : (0 : ℝ) ≤ fieldRowMass ε W c t l := fieldRowMass_nonneg ε W c t l
  calc ‖shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l η‖
      = ‖(starRingEnd ℂ) (Seps ε c k η)‖
          * ‖∑ j : Fin d, fieldCoeff ε W c t l j * Nonlinear.dtSymbol t k η j
              * Seps ε c (k - l) (η - t • latticeToEuclidean l)‖ := by
        rw [shearPairingIntegrand_apply, norm_mul]
    _ ≤ (sepsSymbol ε k η * S)
          * (fieldRowMass ε W c t l * ((1 + |t|) * mixedBracket k η) * S) :=
        mul_le_mul houter hsum (norm_nonneg _) (mul_nonneg hσ0 hS0)
    _ = (fieldRowMass ε W c t l * (S ^ 2 * (1 + |t|)))
          * (mixedBracket k η * sepsSymbol ε k η) := by ring
    _ ≤ (fieldRowMass ε W c t l * (S ^ 2 * (1 + |t|)))
          * (sepsGain ε (d + 2) * mixedBracket k η ^ (-(2 * ((d : ℝ) + 1)))) := by
        refine mul_le_mul_of_nonneg_left hgain ?_
        exact mul_nonneg hrow0 (mul_nonneg (sq_nonneg S) ht0)
    _ = fieldRowMass ε W c t l * quadPairConst d ε t S
          * mixedBracket k η ^ (-(2 * ((d : ℝ) + 1))) := by
        rw [quadPairConst]; ring

/-! ## The eight analytic licences, discharged -/

/-- Off `Π_ε`'s support the pairing integrand vanishes identically — the `ℓ`-side of every licence,
in the form the `tsum`-to-`Finset.sum` reductions consume.

Regime: every `d`, every `0 < ε`, every real `t`, every `W`, every datum, every second field `g`
(the shifted slot is arbitrary here: the vanishing comes from the field, not from the datum). -/
theorem shearPairingIntegrand_eq_zero_of_not_mem_regModes {ε : ℝ} (hε : 0 < ε)
    (W : LatticeVec d → ℂ) (c : MixedCoeffField d d) (t : ℝ) (g : MixedCoeffField d d)
    {l : LatticeVec d} (hl : l ∉ regModes (d := d) hε) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    shearPairingIntegrand t (fieldCoeff ε W c t) g k l η = 0 := by
  rw [shearPairingIntegrand_apply]
  have hz : (∑ j : Fin d, fieldCoeff ε W c t l j * Nonlinear.dtSymbol t k η j
      * g (k - l) (η - t • latticeToEuclidean l)) = 0 :=
    Finset.sum_eq_zero fun j _ => by
      rw [fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j, zero_mul, zero_mul]
  rw [hz, mul_zero]

/-- **`hmeas`, in `Measurable` form.** The integrand is a finite product-and-sum of three
measurable fibres: the datum's own (from continuity), the shifted datum's (the same, composed with
the translation `η ↦ η − t·ℓ`), and the landed `Limit.measurable_dtSymbol_fibre`. The Gaussian
symbol contributes `continuous_Seps_fibre`.

Regime: every `d`, every `ε` (no sign condition — measurability does not see `Π_ε`), every real
`t`, every `(k, ℓ)`, every datum with continuous fibres. -/
theorem measurable_shearPairingIntegrand_reg {ε : ℝ} (W : LatticeVec d → ℂ)
    {c : MixedCoeffField d d} (hcont : ∀ k : LatticeVec d, Continuous (c k)) (t : ℝ)
    (k l : LatticeVec d) :
    Measurable (shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l) := by
  have hSeps : ∀ m : LatticeVec d, Measurable (Seps ε c m) := fun m =>
    (continuous_Seps_fibre ε (hcont m)).measurable
  have hshift : Measurable fun η : EuclideanSpace ℝ (Fin d) =>
      Seps ε c (k - l) (η - t • latticeToEuclidean l) :=
    (hSeps (k - l)).comp (measurable_id.sub_const _)
  have hsum : Measurable fun η : EuclideanSpace ℝ (Fin d) =>
      ∑ j : Fin d, fieldCoeff ε W c t l j * Nonlinear.dtSymbol t k η j
        * Seps ε c (k - l) (η - t • latticeToEuclidean l) :=
    Finset.measurable_sum _ fun j _ =>
      (measurable_const.mul (measurable_dtSymbol_fibre t k j)).mul hshift
  exact (Complex.continuous_conj.measurable.comp (hSeps k)).mul hsum

/-- **Fibre integrability of one `(k, ℓ)`-integrand**, from the pointwise majorant and
`Limit.integrable_mixedBracket_rpow_neg` at the fixed order `q0 := d + 1`. `hint` and `hIA` are
both this statement, summed over the finite `ℓ`-support in two different senses.

Regime: every `d`, every `0 < ε`, every real `t`, every `(k, ℓ)`, every `W`, every pointwise
bounded datum with continuous fibres. -/
theorem integrable_shearPairingIntegrand_reg {ε S : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {c : MixedCoeffField d d} (hcont : ∀ k : LatticeVec d, Continuous (c k))
    (hbdd : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖c k η‖ ≤ S) (t : ℝ)
    (k l : LatticeVec d) :
    Integrable (shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  exact Integrable.mono'
    ((integrable_mixedBracket_rpow_neg (q0 := (d : ℝ) + 1) hd1 k).const_mul
      (fieldRowMass ε W c t l * quadPairConst d ε t S))
    (measurable_shearPairingIntegrand_reg W hcont t k l).aestronglyMeasurable
    (Filter.Eventually.of_forall fun η =>
      norm_shearPairingIntegrand_le hε W hbdd t k l η)

/-- **The `(k, ℓ)`-term of the pairing, majorized in a product-separated form.** The `k`-profile is
the fibre mass `∫⟨k,η⟩^{−2(d+1)}dη`, summable by `Limit.summable_integral_mixedBracket_rpow_neg`;
the `ℓ`-profile is the row mass, summable by finite support. That separation is exactly what
`habs`'s product lattice needs.

**No measurability is consumed**: the bound is `MeasureTheory.norm_integral_le_of_norm_le` against
an integrable majorant, which holds even where the Bochner integral takes its junk value.

Regime: every `d`, every `0 < ε`, every real `t`, every `(k, ℓ)`, every `W`, every pointwise
bounded datum. -/
theorem norm_shearPairing_reg_le {ε S : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {c : MixedCoeffField d d} (hbdd : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖c k η‖ ≤ S) (t : ℝ) (k l : LatticeVec d) :
    ‖shearPairing t (fieldCoeff ε W c t) (Seps ε c) k l‖
      ≤ (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * ((d : ℝ) + 1))))
          * (fieldRowMass ε W c t l * quadPairConst d ε t S) := by
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  rw [shearPairing_apply]
  calc ‖∫ η : EuclideanSpace ℝ (Fin d),
        shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l η‖
      ≤ ∫ η : EuclideanSpace ℝ (Fin d),
          fieldRowMass ε W c t l * quadPairConst d ε t S
            * mixedBracket k η ^ (-(2 * ((d : ℝ) + 1))) :=
        norm_integral_le_of_norm_le
          ((integrable_mixedBracket_rpow_neg (q0 := (d : ℝ) + 1) hd1 k).const_mul
            (fieldRowMass ε W c t l * quadPairConst d ε t S))
          (Filter.Eventually.of_forall fun η =>
            norm_shearPairingIntegrand_le hε W hbdd t k l η)
    _ = (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket k η ^ (-(2 * ((d : ℝ) + 1))))
          * (fieldRowMass ε W c t l * quadPairConst d ε t S) := by
        rw [integral_const_mul]; ring

/-- **The eight analytic licences of the exact cancellation, discharged at the regularized field.**

`Limit.CancelLicense 0 t 𝓕_ε[c](t) (S_ε c)` holds for every `0 < ε`, every real `t`, and every
datum that is pointwise bounded with continuous fibres. **This is the module's main technical
output** and the thing `MATH-P15a-uniqueness-assembly` residual (a) priced at 400–600 lines and
declined for the unregularized field; see the module docstring's table for which field costs what.

Nothing here is an estimate on the solution: `S` may be any bound whatsoever and `t` any real, so
the licence is available at every point of a barrier argument's interval, which is what makes it
usable by items 9–11.

Regime: every `d`, every `0 < ε` (the sign is essential — `Π_ε`'s support and the Gaussian gain
both die at `ε = 0`), every real `t` with no sign condition and no horizon, every `W` with no decay
hypothesis. -/
theorem cancelLicense_reg {ε S : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {c : MixedCoeffField d d} (hcont : ∀ k : LatticeVec d, Continuous (c k))
    (hbdd : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖c k η‖ ≤ S) (t : ℝ) :
    CancelLicense (0 : ℝ) t (fieldCoeff ε W c t) (Seps ε c) := by
  classical
  have hd1 : (d : ℝ) < (d : ℝ) + 1 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `h1`: the top-order half — a finite sum, by `Π_ε`'s support
    intro k η
    refine summable_of_ne_finset_zero (s := regModes (d := d) hε) fun l hl => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [fieldCoeff_eq_zero_of_not_mem_regModes hε W c t hl j, zero_mul, zero_mul, zero_mul]
  · -- `h2`: free at order `0` — every term carries the factor `⟨k,η⟩⁰ − ⟨k−ℓ,η−tℓ⟩⁰ = 0`
    intro k η
    have hz : (fun l : LatticeVec d => ∑ j : Fin d,
        fieldCoeff ε W c t l j * Nonlinear.dtSymbol t k η j
          * ((mixedBracket k η ^ (0 : ℝ)
              - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ (0 : ℝ) : ℝ) : ℂ)
          * Seps ε c (k - l) (η - t • latticeToEuclidean l))
        = fun _ => 0 := by
      funext l
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Real.rpow_zero, Real.rpow_zero, sub_self, Complex.ofReal_zero, mul_zero, zero_mul]
    rw [hz]
    exact summable_zero
  · -- `hmeas`: fibre continuity of the datum
    intro k l
    rw [sobolevMulCoeff_zero]
    exact (measurable_shearPairingIntegrand_reg W hcont t k l).aestronglyMeasurable
  · -- `hint`: finite `ℓ`-support, then fibre integrability
    intro k
    rw [sobolevMulCoeff_zero]
    have hzero : ∀ l ∉ regModes (d := d) hε,
        (∫⁻ η : EuclideanSpace ℝ (Fin d),
          ‖shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l η‖ₑ) = 0 := by
      intro l hl
      have hfun : (fun η : EuclideanSpace ℝ (Fin d) =>
          ‖shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l η‖ₑ)
          = fun _ : EuclideanSpace ℝ (Fin d) => (0 : ℝ≥0∞) := by
        funext η
        rw [shearPairingIntegrand_eq_zero_of_not_mem_regModes hε W c t (Seps ε c) hl k η,
          enorm_zero]
      rw [hfun, lintegral_zero]
    rw [tsum_eq_sum hzero]
    refine ENNReal.sum_ne_top.mpr fun l _ => ?_
    exact (integrable_shearPairingIntegrand_reg hε W hcont hbdd t k l).hasFiniteIntegral.ne
  · -- `habs`: the product-separated majorant, summable in each slot separately
    rw [sobolevMulCoeff_zero]
    have hmaj : Summable fun p : LatticeVec d × LatticeVec d =>
        (∫ η : EuclideanSpace ℝ (Fin d), mixedBracket p.1 η ^ (-(2 * ((d : ℝ) + 1))))
          * (fieldRowMass ε W c t p.2 * quadPairConst d ε t S) :=
      Summable.mul_of_nonneg (summable_integral_mixedBracket_rpow_neg hd1)
        ((summable_fieldRowMass hε W c t).mul_right (quadPairConst d ε t S))
        (fun k => integral_mixedBracket_rpow_neg_nonneg ((d : ℝ) + 1) k)
        (fun l => mul_nonneg (fieldRowMass_nonneg ε W c t l) (quadPairConst_nonneg d hε t S))
    exact Summable.of_nonneg_of_le (fun p => norm_nonneg _)
      (fun p => norm_shearPairing_reg_le hε W hbdd t p.1 p.2) hmaj
  · -- `hIA`: the `ℓ`-sum is a `Finset` sum of integrable terms
    intro k
    rw [sobolevMulCoeff_zero]
    have hfin : (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
          shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l η)
        = fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ regModes (d := d) hε,
            shearPairingIntegrand t (fieldCoeff ε W c t) (Seps ε c) k l η := by
      funext η
      exact tsum_eq_sum fun l hl =>
        shearPairingIntegrand_eq_zero_of_not_mem_regModes hε W c t (Seps ε c) hl k η
    rw [hfin]
    exact integrable_finsetSum _ fun l _ =>
      integrable_shearPairingIntegrand_reg hε W hcont hbdd t k l
  · -- `hIC`: free at order `0` — the commutator half is the zero function
    intro k
    rw [commCoeff_order_zero]
    simp
  · -- `hSC`: free at order `0`
    rw [commCoeff_order_zero]
    simp
  · -- `hcommmeas`: free at order `0` (and not consumed by the cancellation)
    rw [commCoeff_order_zero]
    exact aestronglyMeasurable_const

/-! ## Item 7 — `lem:P00-L2`, the quadratic half of `eq:P00-L2-identity` -/

/-- **Blueprint item 7 / `lem:P00-L2`, in the shape the blueprint approved:** the exact
skew-cancellation, under `Limit.CancelLicense`'s eight analytic licences.

    Re ⟪ c , S_ε(𝓕_ε[c]·𝒟ₜ S_ε c) ⟫ = 0 .

Two steps and no third.

1. `Limit.coeffPairing_Seps_symm` (item 5) moves the **outer** `S_ε` of `Limit.regQuad` across the
   pairing, turning `⟪c, S_ε X⟫` into `⟪S_ε c, X⟫` — so that the object being paired with its own
   streaming shear is `g := S_ε c` on both sides, which is what the cancellation needs.
2. `Limit.re_coeffPairing_shearDot_dtMul_eq_comm` (P15a's `eq:P15a-exact-cancel`) at `q := 0`,
   `E := 𝓕_ε[c](t)`, `g := S_ε c`. Its right-hand side is `Re⟪g, Ĉ[g]⟫` with
   `Ĉ = Limit.commCoeff 0 t E g`, which is **identically zero** (`commCoeff_order_zero`), so the
   right-hand side is `Re 0 = 0`.

The field's conjugate symmetry — the realness the source asserts in passing — is supplied by
`Limit.fieldCoeff_conj` (item 6) from the two source-level symmetries `hWconj` and `hcconj`.

Regime: every `d`, every `ε` (**no sign condition here** — the licences are hypotheses, and the
algebra never inspects `ε`), every real `t`, every `W` and every datum with the two symmetries.

Faithfulness: **weaker: the source's `lem:P00-L2` assumes only `f_ε(t) ∈ X_*`, whereas the Lean
form additionally assumes that `Ŵ` is conjugate-symmetric (`W (-k) = conj (W k)`), that the datum
is conjugate-symmetric, and eight analytic licences (summability and integrability of the shear
pairing and of the commutator) that the source discharges by an integration by parts this carrier
does not have.** `re_coeffPairing_regQuad_eq_zero` removes the licence clause. -/
theorem re_coeffPairing_regQuad_eq_zero_of_license (ε : ℝ) (W : LatticeVec d → ℂ)
    (c : MixedCoeffField d d) (t : ℝ)
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (hcconj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c (-k) (-η) = (starRingEnd ℂ) (c k η))
    (L : CancelLicense (0 : ℝ) t (fieldCoeff ε W c t) (Seps ε c)) :
    (coeffPairing c (regQuad ε W t c)).re = 0 := by
  have hconj := fieldCoeff_conj ε W c hWconj hcconj t
  have hmain := re_coeffPairing_shearDot_dtMul_eq_comm (0 : ℝ) (fieldCoeff ε W c t)
    (Seps ε c) hconj L
  rw [sobolevMulCoeff_zero, sobolevMulCoeff_zero, commCoeff_order_zero] at hmain
  have hzero : coeffPairing (Seps ε c) (fun _ _ => (0 : ℂ)) = 0 := by
    rw [coeffPairing_apply]
    simp
  rw [hzero] at hmain
  rw [regQuad, coeffPairing_Seps_symm]
  simpa using hmain

/-- **Blueprint item 7 / `lem:P00-L2`: the quadratic term of `eq:reg-profile` contributes exactly
nothing to the `L²` energy.**

    Re ⟪ c , S_ε(𝓕_ε[c]·𝒟ₜ S_ε c) ⟫ = 0 ,

for every regularization parameter `ε > 0`, every real time `t`, and every coefficient field that
is conjugate-symmetric, pointwise bounded and fibrewise continuous.

This is the identity that makes the barrier argument close: it says the nonlinear term of
`eq:reg-profile` is *exactly* skew for the `L²` pairing, so `d/dt‖f_ε‖²_{L²}` sees only the
background term. Nothing is estimated and nothing is lost.

**The eight analytic licences of the approved item 7 are discharged, not assumed**
(`cancelLicense_reg`), which is why this statement — and not
`re_coeffPairing_regQuad_eq_zero_of_license` — is the one items 8–11 consume. See the module
docstring for which licence cost what; the short version is that `Π_ε`'s finite mode support kills
the `ℓ`-side, order `0` kills the commutator side outright, and the Gaussian symbol `σ_ε` supplies
both the bracket that `𝒟ₜ` spends and the decay that the remaining lattice-times-fibre integral
needs.

`hbdd` is the weakest form of the datum bound the proof uses; at an envelope-carrying call site it
is `Limit.EnvBound.norm_le` at any `0 ≤ q0`, and **no relation between `q0` and `d` is required** —
in particular `MATH-P20-barrier-q0-threshold`'s `q0 > d` is *not* a hypothesis of this identity.
`hcont` is GATE C(C-i)'s first added slot on the barrier's quantified `w`, so it too is free
downstream.

Regime: every `d` (including `d = 0`), every `0 < ε` (the sign is essential: at `ε = 0` neither
`Π_ε`'s finite support nor the Gaussian gain exists, and the licences are genuinely open —
`MATH-P15a-uniqueness-assembly`), every real `t` with **no sign condition and no horizon
restriction**, every `W` with **no decay hypothesis**. Nonvacuous: at `c = 0` both sides are `0`,
and the hypotheses are jointly satisfiable at nonzero data (any real, even datum with `Ŵ` real and
even).

Faithfulness: **weaker: the source's `lem:P00-L2` assumes only `f_ε(t) ∈ X_*`, whereas the Lean
form additionally assumes that `Ŵ` is conjugate-symmetric (`W (-k) = conj (W k)`) and that the
datum is conjugate-symmetric** — the realness of the field, which the source asserts in passing and
which `ass:P00-potential` as landed does not supply (`MATH-P08-Wreal`). The blueprint's printed
divergence also listed eight analytic licences; those are discharged here from `0 < ε`, the
pointwise bound and fibre continuity, and are therefore **not** part of this statement's
divergence. -/
theorem re_coeffPairing_regQuad_eq_zero {ε S : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ)
    {c : MixedCoeffField d d} (t : ℝ)
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (hcconj : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c (-k) (-η) = (starRingEnd ℂ) (c k η))
    (hcont : ∀ k : LatticeVec d, Continuous (c k))
    (hbdd : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)), ‖c k η‖ ≤ S) :
    (coeffPairing c (regQuad ε W t c)).re = 0 :=
  re_coeffPairing_regQuad_eq_zero_of_license ε W c t hWconj hcconj
    (cancelLicense_reg hε W hcont hbdd t)

end

end Limit

end LandauDamping
