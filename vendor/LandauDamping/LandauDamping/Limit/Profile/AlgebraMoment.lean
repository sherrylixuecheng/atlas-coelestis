import LandauDamping.Limit.Profile.Unreg

/-!
# P15a Layer H-E items 47–48 — the five-term bilinear difference at **every** multi-index

`Limit/Profile/Algebra.lean` derives `eq:P15-diff-eqn` at the top moment `α = 0` only, and says so:
its `regQuad_sub_regQuad` was written at `α = 0` because `regQuadMoment_zero` collapses the
`Finset.Iic` double sum there, and P10's item 14 left the general-`α` extension explicitly out of
scope ("extending it is bookkeeping, not new mathematics"). This module carries out that
bookkeeping.

## What changes, and what does not

The telescope is **the same five terms**, with `Seps`/`dtMul` replaced by `sepsMoment`/`dtMoment`
throughout. Writing `A_i` for the five intermediate lattice sums of `Algebra.lean`'s docstring, now
as *families* indexed by the multi-index `β`,

    A₁ β = 𝓕_ε[b₀]  · 𝒟ₜ-moment of S_ε b        A₄ β = 𝓕_ε[b'₀] · 𝒟ₜ-moment of S_{ε'} b'
    A₂ β = 𝓕_ε[b₀]  · 𝒟ₜ-moment of S_ε b'       A₅ β = 𝓕_{ε'}[b'₀] · 𝒟ₜ-moment of S_{ε'} b'
    A₃ β = 𝓕_ε[b'₀] · 𝒟ₜ-moment of S_ε b'

the five terms are `σ_ε`-moments of `A₁−A₂`, `A₂−A₃`, `A₄−A₅`, `A₃−A₄` and the outer symbol
difference on `A₅`, and they telescope to `sepsMoment ε A₁ α − sepsMoment ε' A₅ α`, which **is**
`regQuadMoment ε W t b α − regQuadMoment ε' W t b' α` by definition. The `α = 0` proof got the
linearity of the two inner operators from `Seps`'s `mul_sub`; here it comes from `sepsMoment_sub`
(item 47) and the landed `dtMoment_sub`.

`regQuadMoment_zero` is **not** used anywhere below. That single rewrite is the whole reason the
landed `diff_hasDerivAt` is an `α = 0` statement.

## The background half needs no new declaration

`regBg_sub_regBg` (`Algebra.lean:268`) is already general in its data slot `g`, so the `∇_v f⁰`
term is handled by instantiating it at `g := gradVCoeff D.f0 α`. Nothing about it is `α`-specific.

## Summability is needed to make the statements *true*, not merely provable

Inherited verbatim from `Algebra.lean`: `shearDot` is a `tsum`, hence total, so a non-summable
family makes both sides Mathlib's junk `0` and the regrouping vacuous. The five hypotheses are now
`β`-indexed, one family per intermediate lattice sum, because `sepsMoment`'s `Finset.Iic α` sum
reads its argument family at every `α − γ`. They are stated for **all** `β` rather than for
`β ≤ α`: the weaker guarded form is what a consumer holds anyway (every consumer's majorant is
`β`-uniform), and the guarded form would have to be re-threaded through `Finset.Iic`'s membership
proof at every use.

Everything is stated **pointwise in `(k, η)`**, where summability lives — the same disclosed
divergence `Algebra.lean`'s items 11, 12 and 14 carry, for the same reason.

## Interval and regime

Every real `t` for the algebra; `0 ≤ t` for `diff_hasDerivAt_moment`, matching
`eq:reg-profile`'s own forward-time regime through `RegProfileSolution.heqn`. Every `d`, every
`k`, `η`, every multi-index `α`; `0 < ε` wherever `FieldTrace.fieldCoeff_sub` is used, and no sign
condition on `ε'`. Nothing here is an inequality — every statement is an identity or a
`HasDerivAt`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: the five-term bilinear-difference
display of `prop:P15-cauchy`'s proof (`:820–828`) and `eq:P15-diff-eqn` (`:830`), now at every
velocity moment.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 47 — `sepsMoment` is subtractive in the moment family -/

/-- **`sepsMoment` splits a termwise difference of families**, at a fixed frequency.

`sepsMoment ε F α k η` reads `F` only at the indices `α − γ` for `γ ≤ α` and only at the frequency
`(k, η)` — there is no shift — so a pointwise difference of families at that frequency suffices.
This is the `Finset.Iic`-sum analogue of `Algebra.lean`'s `shearDot_sub_of_shearTerm`, and unlike
that one it needs no summability: the sum is finite.

Faithfulness: exact (helper). -/
theorem sepsMoment_sub_of_pointwise (ε : ℝ) (F G H : (Fin d → ℕ) → MixedCoeffField d d)
    (α : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (h : ∀ β : Fin d → ℕ, F β k η = G β k η - H β k η) :
    sepsMoment ε F α k η = sepsMoment ε G α k η - sepsMoment ε H α k η := by
  classical
  rw [sepsMoment, sepsMoment, sepsMoment, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [h (α - γ)]
  ring

/-- **Item 47 — `sepsMoment` is subtractive in the moment family.**

    sepsMoment ε (c − c') α = sepsMoment ε c α − sepsMoment ε c' α .

Every summand of the `Finset.Iic α` sum carries the family linearly, so this is
`sepsMoment_sub_of_pointwise` at a difference that holds by `rfl` — the exact analogue of the landed
`dtMoment_sub` (`Limit/Profile/Unreg.lean:88`), whose naming this follows.

Faithfulness: exact (helper). -/
theorem sepsMoment_sub (ε : ℝ) (c c' : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    sepsMoment ε (c - c') α = sepsMoment ε c α - sepsMoment ε c' α := by
  funext k η
  exact sepsMoment_sub_of_pointwise ε (c - c') c c' α k η fun _ => rfl

/-- **Item 47, as an identity of families.** The shape `dtMoment_sub` consumes: the argument of
`dtMoment` is a whole family, not one member of it. -/
theorem sepsMoment_sub_fun (ε : ℝ) (c c' : (Fin d → ℕ) → MixedCoeffField d d) :
    sepsMoment ε (c - c') = sepsMoment ε c - sepsMoment ε c' :=
  funext fun α => sepsMoment_sub ε c c' α

/-- **The streaming bracket of a difference of two regularizations of one field, unfolded.**

The `α = 0` slice of `diffRemMoment`'s inner symbol difference, in the spelling the landed
`diffRem` inlines. Pure `simp` normalization; named so that `diffRemMoment_zero` is a single
rewrite rather than a `congr` chain.

Faithfulness: exact (helper). -/
theorem dtMul_sub_fun (t : ℝ) (c c' : MixedCoeffField d d) :
    dtMul t (c - c')
      = fun (j : Fin d) (m : LatticeVec d) (ξ : EuclideanSpace ℝ (Fin d)) =>
          Nonlinear.dtSymbol t m ξ j * (c m ξ - c' m ξ) := by
  funext j m ξ
  simp only [dtMul_apply, Pi.sub_apply]

/-- **`fieldCoeff` is subtractive in the datum, as an identity of field families.**

The landed `FieldTrace.fieldCoeff_sub` states this at a fixed mode `k`; this is the same fact
packaged as a function identity, which is the shape `shearDot_sub_field` consumes. The
unregularized twin is `bareFieldCoeff_sub_fun` (`Limit/Profile/Unreg.lean:79`), which needs no
hypotheses because `bareTrace` is evaluation rather than a convolution.

Faithfulness: exact (helper). -/
theorem fieldCoeff_sub_fun {ε : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    {b b' : MixedCoeffField d d}
    (hmb : ∀ m : LatticeVec d, AEStronglyMeasurable (b m) volume) (hb : MixedCoeffL2 b)
    (hmb' : ∀ m : LatticeVec d, AEStronglyMeasurable (b' m) volume) (hb' : MixedCoeffL2 b') :
    fieldCoeff ε W (b - b') t = fieldCoeff ε W b t - fieldCoeff ε W b' t :=
  funext fun l => fieldCoeff_sub hε W hmb hb hmb' hb' t l

/-! ## Item 48a — the five-term bilinear difference at every multi-index -/

/-- **Item 48a — the five-term bilinear-difference display at every velocity moment.**

    regQuadMoment ε W t b α − regQuadMoment ε' W t b' α
      = sepsMoment ε (𝓕_ε[b₀] · 𝒟ₜ-moment of S_ε(b−b')) α
        + sepsMoment ε (𝓕_ε[b₀−b'₀] · 𝒟ₜ-moment of S_ε b') α
        + sepsMoment ε ((𝓕_ε[b'₀] − 𝓕_{ε'}[b'₀]) · 𝒟ₜ-moment of S_{ε'}b') α
        + (sepsMoment ε − sepsMoment ε')(𝓕_{ε'}[b'₀] · 𝒟ₜ-moment of S_{ε'}b') α
        + sepsMoment ε (𝓕_ε[b'₀] · 𝒟ₜ-moment of (S_ε b' − S_{ε'}b')) α ,

pointwise in `(k, η)`. This is the landed `regQuad_sub_regQuad` with `Seps`/`dtMul` replaced by
`sepsMoment`/`dtMoment` throughout and **`regQuadMoment_zero` removed** — that collapse is the only
thing that restricted the landed statement to `α = 0`.

`sepsMoment_sub` (item 47) and `dtMoment_sub` supply the linearity of the two inner operators that
the `α = 0` proof got from `Seps`'s `mul_sub`; `sepsMoment_sub_of_pointwise` moves each
difference out through the outer `Finset.Iic α` sum.

**Unconditional in `GATE-E`**, exactly as the landed `α = 0` form is: nothing here asks
`regQuadMoment` to *be* a velocity moment, only to be the definition it is.

Faithfulness: weaker: stated pointwise in the frequency `(k, η)` rather than as an identity of
coefficient fields, because `shearDot` is a `tsum` and the five summability hypotheses that make
the regrouping non-vacuous are statements at a fixed frequency. Otherwise exact, at every
multi-index — this is what P10's item 14 declined as "bookkeeping … deliberately left out of
scope", carried out. -/
theorem regQuadMoment_sub_regQuadMoment {ε ε' : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    {b b' : (Fin d → ℕ) → MixedCoeffField d d}
    (hmb : ∀ m : LatticeVec d, AEStronglyMeasurable (b 0 m) volume) (hb : MixedCoeffL2 (b 0))
    (hmb' : ∀ m : LatticeVec d, AEStronglyMeasurable (b' 0 m) volume)
    (hb' : MixedCoeffL2 (b' 0))
    (α : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (s₁ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b) β) k η))
    (s₂ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b') β) k η))
    (s₃ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε W (b' 0) t)
      (dtMoment t (sepsMoment ε b') β) k η))
    (s₄ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε W (b' 0) t)
      (dtMoment t (sepsMoment ε' b') β) k η))
    (s₅ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε' W (b' 0) t)
      (dtMoment t (sepsMoment ε' b') β) k η)) :
    regQuadMoment ε W t b α k η - regQuadMoment ε' W t b' α k η
      = sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0) t)
            (dtMoment t (sepsMoment ε (b - b')) β)) α k η
        + sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0 - b' 0) t)
            (dtMoment t (sepsMoment ε b') β)) α k η
        + sepsMoment ε (fun β => shearDot t
            (fieldCoeff ε W (b' 0) t - fieldCoeff ε' W (b' 0) t)
            (dtMoment t (sepsMoment ε' b') β)) α k η
        + (sepsMoment ε (fun β => shearDot t (fieldCoeff ε' W (b' 0) t)
              (dtMoment t (sepsMoment ε' b') β)) α k η
            - sepsMoment ε' (fun β => shearDot t (fieldCoeff ε' W (b' 0) t)
              (dtMoment t (sepsMoment ε' b') β)) α k η)
        + sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b' 0) t)
            (dtMoment t (sepsMoment ε b' - sepsMoment ε' b') β)) α k η := by
  classical
  -- `T₁`: the argument difference, inside the inner regularizer
  have e₁ : sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0) t)
        (dtMoment t (sepsMoment ε (b - b')) β)) α k η
      = sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0) t)
            (dtMoment t (sepsMoment ε b) β)) α k η
        - sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0) t)
            (dtMoment t (sepsMoment ε b') β)) α k η := by
    refine sepsMoment_sub_of_pointwise ε _ _ _ α k η fun β => ?_
    show shearDot t (fieldCoeff ε W (b 0) t)
        (dtMoment t (sepsMoment ε (b - b')) β) k η = _
    rw [sepsMoment_sub_fun, dtMoment_sub]
    exact shearDot_sub_data t (fieldCoeff ε W (b 0) t)
      (dtMoment t (sepsMoment ε b) β) (dtMoment t (sepsMoment ε b') β) k η (s₁ β) (s₂ β)
  -- `T₂`: the argument difference, inside the field — this is where `fieldCoeff_sub` enters
  have hfc : fieldCoeff ε W (b 0 - b' 0) t
      = fieldCoeff ε W (b 0) t - fieldCoeff ε W (b' 0) t :=
    fieldCoeff_sub_fun hε W t hmb hb hmb' hb'
  have e₂ : sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0 - b' 0) t)
        (dtMoment t (sepsMoment ε b') β)) α k η
      = sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0) t)
            (dtMoment t (sepsMoment ε b') β)) α k η
        - sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b' 0) t)
            (dtMoment t (sepsMoment ε b') β)) α k η := by
    refine sepsMoment_sub_of_pointwise ε _ _ _ α k η fun β => ?_
    show shearDot t (fieldCoeff ε W (b 0 - b' 0) t)
        (dtMoment t (sepsMoment ε b') β) k η = _
    rw [hfc]
    exact shearDot_sub_field t (fieldCoeff ε W (b 0) t) (fieldCoeff ε W (b' 0) t)
      (dtMoment t (sepsMoment ε b') β) k η (s₂ β) (s₃ β)
  -- `T₃`: the regularizer-index difference, inside the field
  have e₃ : sepsMoment ε (fun β => shearDot t
        (fieldCoeff ε W (b' 0) t - fieldCoeff ε' W (b' 0) t)
        (dtMoment t (sepsMoment ε' b') β)) α k η
      = sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b' 0) t)
            (dtMoment t (sepsMoment ε' b') β)) α k η
        - sepsMoment ε (fun β => shearDot t (fieldCoeff ε' W (b' 0) t)
            (dtMoment t (sepsMoment ε' b') β)) α k η := by
    refine sepsMoment_sub_of_pointwise ε _ _ _ α k η fun β => ?_
    exact shearDot_sub_field t (fieldCoeff ε W (b' 0) t) (fieldCoeff ε' W (b' 0) t)
      (dtMoment t (sepsMoment ε' b') β) k η (s₄ β) (s₅ β)
  -- `T₅`: the regularizer-index difference, inside the inner regularizer
  have e₅ : sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b' 0) t)
        (dtMoment t (sepsMoment ε b' - sepsMoment ε' b') β)) α k η
      = sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b' 0) t)
            (dtMoment t (sepsMoment ε b') β)) α k η
        - sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b' 0) t)
            (dtMoment t (sepsMoment ε' b') β)) α k η := by
    refine sepsMoment_sub_of_pointwise ε _ _ _ α k η fun β => ?_
    show shearDot t (fieldCoeff ε W (b' 0) t)
        (dtMoment t (sepsMoment ε b' - sepsMoment ε' b') β) k η = _
    rw [dtMoment_sub]
    exact shearDot_sub_data t (fieldCoeff ε W (b' 0) t)
      (dtMoment t (sepsMoment ε b') β) (dtMoment t (sepsMoment ε' b') β) k η (s₃ β) (s₄ β)
  simp only [regQuadMoment]
  rw [e₁, e₂, e₃, e₅]
  ring

/-! ## Item 48b — the source's own `Lin`/`Rem` split, at every multi-index -/

/-- **Item 48b — `Lin(t)[h]_α`, the part of the difference equation linear in `h = b − b'`.**

The landed `diffLin` (`Algebra.lean:312`) at every velocity moment: the source's own list, term for
term, with `Seps`/`dtMul` replaced by `sepsMoment`/`dtMoment`. Every summand carries the factor
`b − b'`, which is what makes the Grönwall's `C_T‖h‖ + ‖Rem‖` shape available.

As in the landed `diffLin`, no term mentions `ε'`, so no `ε'` parameter is carried.

Faithfulness: exact — the grouping is quoted from the source, at every multi-index. -/
def diffLinMoment (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b b' : (Fin d → ℕ) → MixedCoeffField d d) (g : Fin d → MixedCoeffField d d)
    (α : Fin d → ℕ) : MixedCoeffField d d :=
  fun k η => -(shearDot t (fieldCoeff ε W (b 0 - b' 0) t) g k η)
    - sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0) t)
        (dtMoment t (sepsMoment ε (b - b')) β)) α k η
    - sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b 0 - b' 0) t)
        (dtMoment t (sepsMoment ε b') β)) α k η

/-- **Item 48b — `Rem(t)_α`, the regularizer-difference remainder.**

The landed `diffRem` (`Algebra.lean:325`) at every velocity moment. Built purely from `b'`: the two
field-index differences, the outer symbol difference `sepsMoment ε − sepsMoment ε'`, and the inner
symbol difference `sepsMoment ε b' − sepsMoment ε' b'`. Nothing here is linear in `h`, which is the
point of the split.

Faithfulness: exact — the grouping is quoted from the source, at every multi-index. -/
def diffRemMoment (ε ε' : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b' : (Fin d → ℕ) → MixedCoeffField d d) (g : Fin d → MixedCoeffField d d)
    (α : Fin d → ℕ) : MixedCoeffField d d :=
  fun k η => -(shearDot t (fieldCoeff ε W (b' 0) t - fieldCoeff ε' W (b' 0) t) g k η)
    - sepsMoment ε (fun β => shearDot t
        (fieldCoeff ε W (b' 0) t - fieldCoeff ε' W (b' 0) t)
        (dtMoment t (sepsMoment ε' b') β)) α k η
    - (sepsMoment ε (fun β => shearDot t (fieldCoeff ε' W (b' 0) t)
          (dtMoment t (sepsMoment ε' b') β)) α k η
        - sepsMoment ε' (fun β => shearDot t (fieldCoeff ε' W (b' 0) t)
          (dtMoment t (sepsMoment ε' b') β)) α k η)
    - sepsMoment ε (fun β => shearDot t (fieldCoeff ε W (b' 0) t)
        (dtMoment t (sepsMoment ε b' - sepsMoment ε' b') β)) α k η

/-- **The `α = 0` collapse of item 48b's linear part is the landed `diffLin`.**

Three `simp` lemmas and no analysis (`sepsMoment_zero`, `dtMoment_zero`, `sepsMoment_zero`), the
same collapse `regQuadMoment_zero` performs. Stated so that the generalization is *checked* against
what it generalizes rather than asserted to agree with it. -/
theorem diffLinMoment_zero (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b b' : (Fin d → ℕ) → MixedCoeffField d d) (g : Fin d → MixedCoeffField d d) :
    diffLinMoment ε W t b b' g 0 = diffLin ε W t (b 0) (b' 0) g := by
  funext k η
  rw [diffLinMoment, diffLin]
  simp only [sepsMoment_zero, dtMoment_zero, Pi.sub_apply]

/-- **The `α = 0` collapse of item 48b's remainder is the landed `diffRem`.** Same three `simp`
lemmas as `diffLinMoment_zero`; the inner symbol difference collapses to
`dtMul t (Seps ε b'₀ − Seps ε' b'₀)`, which is `diffRem`'s inlined fourth term. -/
theorem diffRemMoment_zero (ε ε' : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b' : (Fin d → ℕ) → MixedCoeffField d d) (g : Fin d → MixedCoeffField d d) :
    diffRemMoment ε ε' W t b' g 0 = diffRem ε ε' W t (b' 0) g := by
  funext k η
  rw [diffRemMoment, diffRem]
  simp only [sepsMoment_zero, dtMoment_zero, Pi.sub_apply, dtMul_sub_fun]

/-! ## Item 48c — `eq:P15-diff-eqn` at every multi-index, derived -/

/-- **Item 48c — `eq:P15-diff-eqn` at every velocity moment, derived rather than assumed.**

For two solutions of `eq:reg-profile` at regularizer indices `ε` and `ε'` sharing the same
equilibrium, at **every** multi-index `α`,

    ∂_t (â_α − â'_α)(t, k, η) = Lin(t)[h]_α(k, η) + Rem(t)_α(k, η) ,

with `Lin` and `Rem` the source's own grouping (item 48b). `HasDerivAt.sub` of the two `heqn`s at
`α`, then item 48a for the quadratic half and the landed `regBg_sub_regBg` at
`g := gradVCoeff D.f0 α` for the background half.

This is the general-`α` form of the landed `Limit.diff_hasDerivAt`, and it is what an `X_low`
Grönwall on the regularized side consumes. Like its `α = 0` predecessor it is a theorem about any
two solutions, with no hypothesis bundle carrying the equation anywhere, and it is
**unconditional in `GATE-E`**.

Faithfulness: weaker: stated pointwise in the frequency `(k, η)` rather than as an identity of
coefficient fields, for the reason `regQuadMoment_sub_regQuadMoment` records. Otherwise exact, at
every multi-index. -/
theorem diff_hasDerivAt_moment {P : LDParameters d} {ε ε' : ℝ} {W : LatticeVec d → ℂ}
    (D : RegProfileSolution P ε W) (D' : RegProfileSolution P ε' W)
    (hf0 : D.f0 = D'.f0) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) {α : Fin d → ℕ}
    (hα : α ∈ multiIndexLeDeg d (Nat.floor P.m))
    (hmb : ∀ m : LatticeVec d, AEStronglyMeasurable (D.a t 0 m) volume)
    (hb : MixedCoeffL2 (D.a t 0))
    (hmb' : ∀ m : LatticeVec d, AEStronglyMeasurable (D'.a t 0 m) volume)
    (hb' : MixedCoeffL2 (D'.a t 0))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (s₁ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε W (D.a t 0) t)
      (dtMoment t (sepsMoment ε (D.a t)) β) k η))
    (s₂ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε W (D.a t 0) t)
      (dtMoment t (sepsMoment ε (D'.a t)) β) k η))
    (s₃ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε W (D'.a t 0) t)
      (dtMoment t (sepsMoment ε (D'.a t)) β) k η))
    (s₄ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε W (D'.a t 0) t)
      (dtMoment t (sepsMoment ε' (D'.a t)) β) k η))
    (s₅ : ∀ β : Fin d → ℕ, Summable (shearTerm t (fieldCoeff ε' W (D'.a t 0) t)
      (dtMoment t (sepsMoment ε' (D'.a t)) β) k η))
    (r₁ : Summable (shearTerm t (fieldCoeff ε W (D.a t 0) t) (gradVCoeff D.f0 α) k η))
    (r₂ : Summable (shearTerm t (fieldCoeff ε W (D'.a t 0) t) (gradVCoeff D.f0 α) k η))
    (r₃ : Summable (shearTerm t (fieldCoeff ε' W (D'.a t 0) t) (gradVCoeff D.f0 α) k η)) :
    HasDerivAt (fun s => D.a s α k η - D'.a s α k η)
      (diffLinMoment ε W t (D.a t) (D'.a t) (gradVCoeff D.f0 α) α k η
        + diffRemMoment ε ε' W t (D'.a t) (gradVCoeff D.f0 α) α k η) t := by
  classical
  have hD := D.heqn t ht α hα k η
  have hD' := D'.heqn t ht α hα k η
  rw [← hf0] at hD'
  have hsub := hD.sub hD'
  have hquad := regQuadMoment_sub_regQuadMoment hε W t hmb hb hmb' hb' α k η s₁ s₂ s₃ s₄ s₅
  have hbg := regBg_sub_regBg hε W t hmb hb hmb' hb' (gradVCoeff D.f0 α) k η r₁ r₂ r₃
  have hval : (-(regBg ε W t (D.a t 0) (gradVCoeff D.f0 α)) k η
        - regQuadMoment ε W t (D.a t) α k η)
      - (-(regBg ε' W t (D'.a t 0) (gradVCoeff D.f0 α)) k η
        - regQuadMoment ε' W t (D'.a t) α k η)
      = diffLinMoment ε W t (D.a t) (D'.a t) (gradVCoeff D.f0 α) α k η
        + diffRemMoment ε ε' W t (D'.a t) (gradVCoeff D.f0 α) α k η := by
    simp only [diffLinMoment, diffRemMoment]
    linear_combination -hbg - hquad
  rw [← hval]
  exact hsub

end

end Limit

end LandauDamping
