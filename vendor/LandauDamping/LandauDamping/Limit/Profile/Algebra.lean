import LandauDamping.Limit.Profile.Solution

/-!
# P10 Layer B — linearity, the five-term bilinear difference, and `eq:P15-diff-eqn`

`prop:P15-cauchy`'s proof subtracts two regularized profile equations, at two different
regularizer indices, and regroups the difference into a part **linear in `h = f_ε − f_{ε'}`**
and a **remainder built purely from `f_{ε'}`**. The source writes that regrouping out in full
(`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex:820–828`) and calls it "exactly P00 Prop
`prop:P00-local`'s bilinear-difference computation … applied twice … and regrouped". This module is
that computation, as a theorem.

## The telescope, and why there are exactly five terms

Write `A(ε, E, c) = S_ε(E · 𝒟ₜ S_ε c)`. With `E_ε[c] = 𝓕_ε[c]` the field of `c`, the five terms of
`regQuad_sub_regQuad` telescope:

    T₁ = S_ε(E_ε[b] · 𝒟ₜS_ε(b−b'))              = σ_ε(A₁ − A₂)
    T₂ = S_ε(E_ε[b−b'] · 𝒟ₜS_ε b')              = σ_ε(A₂ − A₃)
    T₃ = S_ε((E_ε[b'] − E_{ε'}[b']) · 𝒟ₜS_{ε'}b') = σ_ε(A₄ − A₅)
    T₄ = S_ε(E_{ε'}[b'] · 𝒟ₜS_{ε'}b') − S_{ε'}(…) = (σ_ε − σ_{ε'})A₅
    T₅ = S_ε(E_ε[b'] · 𝒟ₜ(S_ε b' − S_{ε'}b'))    = σ_ε(A₃ − A₄)

and `T₁+T₂+T₃+T₄+T₅ = σ_ε A₁ − σ_{ε'} A₅`, which is the difference. Five intermediate lattice sums
`A₁ … A₅` appear, so **five summability hypotheses** are carried, one per sum.

## Summability is needed to make the statements *true*, not merely provable

`shearDot` is a `tsum`, hence total: a non-summable family makes it Mathlib's junk value `0`. A
subtraction identity for a `tsum` therefore needs absolute convergence of both halves *to hold*,
not just to be proved — a non-summable family would make both sides `0` and the identity vacuously
true in a way that silently breaks the five-term regrouping. `shearTerm` names the `l`-th summand
so that each hypothesis is legible and none of them is hiding a vacuous case.

Consequence: items 11, 12 and 14 are stated **pointwise in `(k, η)`**, where summability lives,
rather than as identities of coefficient fields. That is a disclosed divergence from the
blueprint's display, and it is the only form in which the hypotheses can be attached.

## Item 9 is already landed and is cited, not restated

The blueprint's item 9 (`fieldCoeff_sub`) exists: `FieldTrace.fieldCoeff_sub`
(`Base/FieldTrace/FieldBound/Assembly.lean`, milestone `M013`), through
`FieldTrace.densityTrace_sub` and `FieldTrace.Jeps_sub`. Its hypothesis shape is
`0 < ε` + fibre measurability + `MixedCoeffL2` at both arguments rather than the blueprint's
integrability binders — a **stronger, already-standard** package, and the one every consumer in
this development already carries. It is threaded through items 11, 12 and 14 unchanged; the
blueprint's own reuse note asked for exactly this check.

## Interval and regime

Every real `t` (no sign condition), every `d`, every `k`, `η`; `0 < ε` and `0 < ε'` wherever
`fieldCoeff_sub` is used. Nothing here is an inequality — every statement is an identity or a
`HasDerivAt`.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: the five-term bilinear-difference
display of `prop:P15-cauchy`'s proof (`:820–828`) and `eq:P15-diff-eqn` (`:830`);
`cor:P15-field-appl`(b) for the linearity step.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The `l`-th summand of a shear product, named -/

/-- **The `l`-th summand of `shearDot t E u` at the frequency `(k, η)`.**

Named so that every summability hypothesis below is a statement about one explicit family rather
than an unfolded `tsum` body. `shearDot t E u k η = ∑' l, shearTerm t E u k η l` by `rfl`.

Faithfulness: exact (naming). -/
def shearTerm (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (u : Fin d → MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) : ℂ :=
  ∑ j : Fin d, E l j * u j (k - l) (η - t • latticeToEuclidean l)

theorem shearDot_eq_tsum_shearTerm (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearDot t E u k η = ∑' l : LatticeVec d, shearTerm t E u k η l := rfl

/-- **The one splitting lemma items 11 and 12 run on.** If the summand of one shear product is the
termwise difference of the summands of two others, and those two are summable, then the same holds
for the `tsum`s.

The summability hypotheses are on the **two summands being separated**, which is where the junk
value would otherwise hide.

Faithfulness: exact (helper). -/
theorem shearDot_sub_of_shearTerm (t : ℝ) (E₁ E₂ E₃ : LatticeVec d → Fin d → ℂ)
    (u₁ u₂ u₃ : Fin d → MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d))
    (hterm : ∀ l : LatticeVec d, shearTerm t E₁ u₁ k η l
      = shearTerm t E₂ u₂ k η l - shearTerm t E₃ u₃ k η l)
    (h₂ : Summable (shearTerm t E₂ u₂ k η)) (h₃ : Summable (shearTerm t E₃ u₃ k η)) :
    shearDot t E₁ u₁ k η = shearDot t E₂ u₂ k η - shearDot t E₃ u₃ k η := by
  calc shearDot t E₁ u₁ k η = ∑' l : LatticeVec d, shearTerm t E₁ u₁ k η l := rfl
    _ = ∑' l : LatticeVec d, (shearTerm t E₂ u₂ k η l - shearTerm t E₃ u₃ k η l) :=
        tsum_congr hterm
    _ = (∑' l : LatticeVec d, shearTerm t E₂ u₂ k η l)
          - ∑' l : LatticeVec d, shearTerm t E₃ u₃ k η l := h₂.tsum_sub h₃
    _ = shearDot t E₂ u₂ k η - shearDot t E₃ u₃ k η := rfl

/-! ## Item 10 — bilinearity of the shear pairing -/

/-- **Item 10a — the shear pairing is subtractive in the field.**

    (E − E') · u = E · u − E' · u ,

at a fixed frequency. The summability hypotheses are **required to write the identity**, not
merely to prove it: a `tsum` of a non-summable family is `0`.

Faithfulness: exact (helper; bilinearity of the shear pairing). -/
theorem shearDot_sub_field (t : ℝ) (E E' : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (h : Summable (shearTerm t E u k η)) (h' : Summable (shearTerm t E' u k η)) :
    shearDot t (E - E') u k η = shearDot t E u k η - shearDot t E' u k η := by
  refine shearDot_sub_of_shearTerm t (E - E') E E' u u u k η ?_ h h'
  intro l
  rw [shearTerm, shearTerm, shearTerm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

/-- **Item 10b — the shear pairing is subtractive in the data.**

    E · (u − u') = E · u − E · u' ,

at a fixed frequency, with the same summability discipline as `shearDot_sub_field`.

Faithfulness: exact (helper). -/
theorem shearDot_sub_data (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u u' : Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (h : Summable (shearTerm t E u k η)) (h' : Summable (shearTerm t E u' k η)) :
    shearDot t E (u - u') k η = shearDot t E u k η - shearDot t E u' k η := by
  refine shearDot_sub_of_shearTerm t E E E (u - u') u u' k η ?_ h h'
  intro l
  rw [shearTerm, shearTerm, shearTerm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.sub_apply]
  ring

/-! ## Item 11 — the five-term bilinear difference -/

/-- **Item 11 — the five-term bilinear-difference display of `prop:P15-cauchy`'s proof.**

    S_ε(𝓕_ε[b]·𝒟ₜS_ε b) − S_{ε'}(𝓕_{ε'}[b']·𝒟ₜS_{ε'}b')
      = S_ε(𝓕_ε[b]·𝒟ₜS_ε(b−b'))
        + S_ε(𝓕_ε[b−b']·𝒟ₜS_ε b')
        + S_ε((𝓕_ε[b'] − 𝓕_{ε'}[b'])·𝒟ₜS_{ε'}b')
        + (S_ε − S_{ε'})(𝓕_{ε'}[b']·𝒟ₜS_{ε'}b')
        + S_ε(𝓕_ε[b']·𝒟ₜ(S_ε b' − S_{ε'}b')) .

`Q(f,f) − Q(g,g) = Q(f−g,f) + Q(g,f−g)` applied twice — once for the argument difference, once for
the regularizer-index difference — then regrouped exactly as the source regroups. Every step is
`shearDot_sub_of_shearTerm` plus `Seps`' pointwise multiplicativity; the telescope is spelled out in
the module docstring.

**This is the packet's headline for Layer B: `eq:P15-diff-eqn`'s `Lin`/`Rem` split becomes a
theorem** (`diffLin`/`diffRem` below).

⚠ **Divergence from the blueprint's display, disclosed.** The blueprint writes this as an identity
of coefficient fields; it is stated here **pointwise in `(k, η)`**, because the five summability
hypotheses live at a point and, per the module docstring, they are needed for the identity to be
true rather than merely provable. The blueprint's own risk note asks for exactly this check.

Faithfulness: weaker: stated pointwise in the frequency `(k, η)` rather than as an identity of
coefficient fields, because `shearDot` is a `tsum` and the five summability hypotheses that make
the regrouping non-vacuous are statements at a fixed frequency. -/
theorem regQuad_sub_regQuad {ε ε' : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    {b b' : MixedCoeffField d d}
    (hmb : ∀ m : LatticeVec d, AEStronglyMeasurable (b m) volume) (hb : MixedCoeffL2 b)
    (hmb' : ∀ m : LatticeVec d, AEStronglyMeasurable (b' m) volume) (hb' : MixedCoeffL2 b')
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (s₁ : Summable (shearTerm t (fieldCoeff ε W b t) (dtMul t (Seps ε b)) k η))
    (s₂ : Summable (shearTerm t (fieldCoeff ε W b t) (dtMul t (Seps ε b')) k η))
    (s₃ : Summable (shearTerm t (fieldCoeff ε W b' t) (dtMul t (Seps ε b')) k η))
    (s₄ : Summable (shearTerm t (fieldCoeff ε W b' t) (dtMul t (Seps ε' b')) k η))
    (s₅ : Summable (shearTerm t (fieldCoeff ε' W b' t) (dtMul t (Seps ε' b')) k η)) :
    regQuad ε W t b k η - regQuad ε' W t b' k η
      = Seps ε (shearDot t (fieldCoeff ε W b t) (dtMul t (Seps ε (b - b')))) k η
        + Seps ε (shearDot t (fieldCoeff ε W (b - b') t) (dtMul t (Seps ε b'))) k η
        + Seps ε (shearDot t (fieldCoeff ε W b' t - fieldCoeff ε' W b' t)
            (dtMul t (Seps ε' b'))) k η
        + (Seps ε (shearDot t (fieldCoeff ε' W b' t) (dtMul t (Seps ε' b'))) k η
            - Seps ε' (shearDot t (fieldCoeff ε' W b' t) (dtMul t (Seps ε' b'))) k η)
        + Seps ε (shearDot t (fieldCoeff ε W b' t)
            (fun j m ξ => Nonlinear.dtSymbol t m ξ j
              * (Seps ε b' m ξ - Seps ε' b' m ξ))) k η := by
  classical
  -- `T₁`: the argument difference, inside the inner regularizer
  have e₁ : shearDot t (fieldCoeff ε W b t) (dtMul t (Seps ε (b - b'))) k η
      = shearDot t (fieldCoeff ε W b t) (dtMul t (Seps ε b)) k η
        - shearDot t (fieldCoeff ε W b t) (dtMul t (Seps ε b')) k η := by
    refine shearDot_sub_of_shearTerm t (fieldCoeff ε W b t) (fieldCoeff ε W b t)
      (fieldCoeff ε W b t) (dtMul t (Seps ε (b - b'))) (dtMul t (Seps ε b))
      (dtMul t (Seps ε b')) k η ?_ s₁ s₂
    intro l
    rw [shearTerm, shearTerm, shearTerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dtMul_apply, Seps_apply, Pi.sub_apply]
    ring
  -- `T₂`: the argument difference, inside the field — this is where `fieldCoeff_sub` enters
  have e₂ : shearDot t (fieldCoeff ε W (b - b') t) (dtMul t (Seps ε b')) k η
      = shearDot t (fieldCoeff ε W b t) (dtMul t (Seps ε b')) k η
        - shearDot t (fieldCoeff ε W b' t) (dtMul t (Seps ε b')) k η := by
    refine shearDot_sub_of_shearTerm t (fieldCoeff ε W (b - b') t) (fieldCoeff ε W b t)
      (fieldCoeff ε W b' t) (dtMul t (Seps ε b')) (dtMul t (Seps ε b'))
      (dtMul t (Seps ε b')) k η ?_ s₂ s₃
    intro l
    rw [shearTerm, shearTerm, shearTerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfc := congrFun (fieldCoeff_sub hε W hmb hb hmb' hb' t l) j
    rw [hfc, Pi.sub_apply]
    ring
  -- `T₃`: the regularizer-index difference, inside the field
  have e₃ : shearDot t (fieldCoeff ε W b' t - fieldCoeff ε' W b' t)
        (dtMul t (Seps ε' b')) k η
      = shearDot t (fieldCoeff ε W b' t) (dtMul t (Seps ε' b')) k η
        - shearDot t (fieldCoeff ε' W b' t) (dtMul t (Seps ε' b')) k η :=
    shearDot_sub_field t (fieldCoeff ε W b' t) (fieldCoeff ε' W b' t)
      (dtMul t (Seps ε' b')) k η s₄ s₅
  -- `T₅`: the regularizer-index difference, inside the inner regularizer
  -- stated with the outer regularizer symbols already unfolded, so that the `Seps_apply`
  -- normalization below leaves the left-hand side syntactically intact
  have e₅ : shearDot t (fieldCoeff ε W b' t)
        (fun j m ξ => Nonlinear.dtSymbol t m ξ j
          * ((sepsSymbol ε m ξ : ℂ) * b' m ξ - (sepsSymbol ε' m ξ : ℂ) * b' m ξ)) k η
      = shearDot t (fieldCoeff ε W b' t) (dtMul t (Seps ε b')) k η
        - shearDot t (fieldCoeff ε W b' t) (dtMul t (Seps ε' b')) k η := by
    refine shearDot_sub_of_shearTerm t (fieldCoeff ε W b' t) (fieldCoeff ε W b' t)
      (fieldCoeff ε W b' t)
      (fun j m ξ => Nonlinear.dtSymbol t m ξ j
        * ((sepsSymbol ε m ξ : ℂ) * b' m ξ - (sepsSymbol ε' m ξ : ℂ) * b' m ξ))
      (dtMul t (Seps ε b')) (dtMul t (Seps ε' b')) k η ?_ s₃ s₄
    intro l
    rw [shearTerm, shearTerm, shearTerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [dtMul_apply, Seps_apply]
    ring
  simp only [regQuad, Seps_apply]
  rw [e₁, e₂, e₃, e₅]
  ring

/-! ## Item 12 — the background term's difference -/

/-- **Item 12 — the two-term difference of the background terms.**

    𝓕_ε[b]·g − 𝓕_{ε'}[b']·g = 𝓕_ε[b−b']·g + (𝓕_ε[b'] − 𝓕_{ε'}[b'])·g ,

the same telescope as item 11 with one intermediate sum instead of four: `A₁ − A₃ =
(A₁ − A₂) + (A₂ − A₃)`. Two applications of item 10 and one of the landed
`FieldTrace.fieldCoeff_sub`.

⚠ Same disclosed divergence as item 11: stated pointwise in `(k, η)`, where the three summability
hypotheses live.

Faithfulness: weaker: stated pointwise in the frequency `(k, η)` rather than as an identity of
coefficient fields, because `shearDot` is a `tsum` and the summability hypotheses that make the
splitting non-vacuous are statements at a fixed frequency. -/
theorem regBg_sub_regBg {ε ε' : ℝ} (hε : 0 < ε) (W : LatticeVec d → ℂ) (t : ℝ)
    {b b' : MixedCoeffField d d}
    (hmb : ∀ m : LatticeVec d, AEStronglyMeasurable (b m) volume) (hb : MixedCoeffL2 b)
    (hmb' : ∀ m : LatticeVec d, AEStronglyMeasurable (b' m) volume) (hb' : MixedCoeffL2 b')
    (g : Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (r₁ : Summable (shearTerm t (fieldCoeff ε W b t) g k η))
    (r₂ : Summable (shearTerm t (fieldCoeff ε W b' t) g k η))
    (r₃ : Summable (shearTerm t (fieldCoeff ε' W b' t) g k η)) :
    regBg ε W t b g k η - regBg ε' W t b' g k η
      = shearDot t (fieldCoeff ε W (b - b') t) g k η
        + shearDot t (fieldCoeff ε W b' t - fieldCoeff ε' W b' t) g k η := by
  classical
  have e₁ : shearDot t (fieldCoeff ε W (b - b') t) g k η
      = shearDot t (fieldCoeff ε W b t) g k η - shearDot t (fieldCoeff ε W b' t) g k η := by
    refine shearDot_sub_of_shearTerm t (fieldCoeff ε W (b - b') t) (fieldCoeff ε W b t)
      (fieldCoeff ε W b' t) g g g k η ?_ r₁ r₂
    intro l
    rw [shearTerm, shearTerm, shearTerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfc := congrFun (fieldCoeff_sub hε W hmb hb hmb' hb' t l) j
    rw [hfc, Pi.sub_apply]
    ring
  have e₂ : shearDot t (fieldCoeff ε W b' t - fieldCoeff ε' W b' t) g k η
      = shearDot t (fieldCoeff ε W b' t) g k η - shearDot t (fieldCoeff ε' W b' t) g k η :=
    shearDot_sub_field t (fieldCoeff ε W b' t) (fieldCoeff ε' W b' t) g k η r₂ r₃
  rw [regBg, regBg, e₁, e₂]
  ring

/-! ## Item 13 — the source's own `Lin`/`Rem` split -/

/-- **Item 13a — `Lin(t)[h]`, the part of the difference equation linear in `h = b − b'`.**

The source's own list, term for term: `𝓕_ε[h]·∇_vf⁰`, `𝓕_ε[f_ε]·𝒟ₜS_εh` and
`𝓕_ε[h]·𝒟ₜS_εf_{ε'}`, "each composed with `S_ε` where present", and each carrying the minus sign of
`eq:reg-profile`'s right-hand side.

Every summand carries the factor `b − b'`, which is what makes the Grönwall's `C_T‖h‖ + ‖Rem‖`
shape available: "what is linear in `h`" is visible in the type rather than asserted in prose.

⚠ **Divergence from the blueprint's signature, disclosed:** the blueprint gives `diffLin` an `ε'`
parameter. No term of `Lin(t)[h]` mentions `ε'` — the regularizer index on every `S_ε` here is `ε`
— so the parameter is dropped rather than carried unused.

Faithfulness: exact — the grouping is quoted from the source. -/
def diffLin (ε : ℝ) (W : LatticeVec d → ℂ) (t : ℝ) (b b' : MixedCoeffField d d)
    (g : Fin d → MixedCoeffField d d) : MixedCoeffField d d :=
  fun k η => -(shearDot t (fieldCoeff ε W (b - b') t) g k η)
    - Seps ε (shearDot t (fieldCoeff ε W b t) (dtMul t (Seps ε (b - b')))) k η
    - Seps ε (shearDot t (fieldCoeff ε W (b - b') t) (dtMul t (Seps ε b'))) k η

/-- **Item 13b — `Rem(t)`, the regularizer-difference remainder.**

Built purely from `b'`: the two field-index differences `𝓕_ε[b'] − 𝓕_{ε'}[b']`, the outer symbol
difference `S_ε − S_{ε'}`, and the inner symbol difference `S_ε b' − S_{ε'}b'`. Nothing here is
linear in `h`, which is the point of the split.

Faithfulness: exact — the grouping is quoted from the source. -/
def diffRem (ε ε' : ℝ) (W : LatticeVec d → ℂ) (t : ℝ) (b' : MixedCoeffField d d)
    (g : Fin d → MixedCoeffField d d) : MixedCoeffField d d :=
  fun k η => -(shearDot t (fieldCoeff ε W b' t - fieldCoeff ε' W b' t) g k η)
    - Seps ε (shearDot t (fieldCoeff ε W b' t - fieldCoeff ε' W b' t)
        (dtMul t (Seps ε' b'))) k η
    - (Seps ε (shearDot t (fieldCoeff ε' W b' t) (dtMul t (Seps ε' b'))) k η
        - Seps ε' (shearDot t (fieldCoeff ε' W b' t) (dtMul t (Seps ε' b'))) k η)
    - Seps ε (shearDot t (fieldCoeff ε W b' t)
        (fun j m ξ => Nonlinear.dtSymbol t m ξ j
          * (Seps ε b' m ξ - Seps ε' b' m ξ))) k η

/-! ## Item 14 — `eq:P15-diff-eqn`, derived -/

/-- **Item 14 — `eq:P15-diff-eqn` at the top moment, derived rather than assumed.**

For two solutions of `eq:reg-profile` at regularizer indices `ε` and `ε'` sharing the same
equilibrium,

    ∂_t (â_0 − â'_0)(t, k, η) = Lin(t)[h](k, η) + Rem(t)(k, η) ,

with `Lin` and `Rem` the source's own grouping (item 13). `HasDerivAt.sub` of the two `heqn`s,
`regQuadMoment_zero` to bring the `α = 0` slice into `regQuad` spelling — **unconditional in
`GATE-E`**, which is why `M5` states that collapse separately — then items 11 and 12.

This is a theorem about any two solutions, with no hypothesis bundle carrying the equation
anywhere.

faithfulness: weaker: the difference equation is derived at the top moment `α = 0` only. The
general-`α` form is *available* — Layers S/M make every moment explicit — and what stops this item
from stating it is only that items 11–13's five-term regrouping was written at `α = 0`; extending it
is bookkeeping, not new mathematics, and is deliberately left out of scope to keep the
bilinear-difference algebra at one multi-index. Nothing about the `α = 0` statement is conditional,
not even on `GATE-E`. -/
theorem diff_hasDerivAt {P : LDParameters d} {ε ε' : ℝ} {W : LatticeVec d → ℂ}
    (D : RegProfileSolution P ε W) (D' : RegProfileSolution P ε' W)
    (hf0 : D.f0 = D'.f0) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t)
    (hmb : ∀ m : LatticeVec d, AEStronglyMeasurable (D.a t 0 m) volume)
    (hb : MixedCoeffL2 (D.a t 0))
    (hmb' : ∀ m : LatticeVec d, AEStronglyMeasurable (D'.a t 0 m) volume)
    (hb' : MixedCoeffL2 (D'.a t 0))
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (s₁ : Summable (shearTerm t (fieldCoeff ε W (D.a t 0) t)
      (dtMul t (Seps ε (D.a t 0))) k η))
    (s₂ : Summable (shearTerm t (fieldCoeff ε W (D.a t 0) t)
      (dtMul t (Seps ε (D'.a t 0))) k η))
    (s₃ : Summable (shearTerm t (fieldCoeff ε W (D'.a t 0) t)
      (dtMul t (Seps ε (D'.a t 0))) k η))
    (s₄ : Summable (shearTerm t (fieldCoeff ε W (D'.a t 0) t)
      (dtMul t (Seps ε' (D'.a t 0))) k η))
    (s₅ : Summable (shearTerm t (fieldCoeff ε' W (D'.a t 0) t)
      (dtMul t (Seps ε' (D'.a t 0))) k η))
    (r₁ : Summable (shearTerm t (fieldCoeff ε W (D.a t 0) t) (gradVCoeff D.f0 0) k η))
    (r₂ : Summable (shearTerm t (fieldCoeff ε W (D'.a t 0) t) (gradVCoeff D.f0 0) k η))
    (r₃ : Summable (shearTerm t (fieldCoeff ε' W (D'.a t 0) t) (gradVCoeff D.f0 0) k η)) :
    HasDerivAt (fun s => D.a s 0 k η - D'.a s 0 k η)
      (diffLin ε W t (D.a t 0) (D'.a t 0) (gradVCoeff D.f0 0) k η
        + diffRem ε ε' W t (D'.a t 0) (gradVCoeff D.f0 0) k η) t := by
  classical
  have hD := D.heqn t ht 0 (zero_mem_multiIndexLeDeg d (Nat.floor P.m)) k η
  have hD' := D'.heqn t ht 0 (zero_mem_multiIndexLeDeg d (Nat.floor P.m)) k η
  rw [regQuadMoment_zero] at hD hD'
  rw [← hf0] at hD'
  have hsub := hD.sub hD'
  have hquad := regQuad_sub_regQuad hε W t hmb hb hmb' hb' k η s₁ s₂ s₃ s₄ s₅
  have hbg := regBg_sub_regBg hε W t hmb hb hmb' hb' (gradVCoeff D.f0 0) k η r₁ r₂ r₃
  have hval : (-(regBg ε W t (D.a t 0) (gradVCoeff D.f0 0)) k η
        - regQuad ε W t (D.a t 0) k η)
      - (-(regBg ε' W t (D'.a t 0) (gradVCoeff D.f0 0)) k η
        - regQuad ε' W t (D'.a t 0) k η)
      = diffLin ε W t (D.a t 0) (D'.a t 0) (gradVCoeff D.f0 0) k η
        + diffRem ε ε' W t (D'.a t 0) (gradVCoeff D.f0 0) k η := by
    simp only [diffLin, diffRem]
    linear_combination -hbg - hquad
  rw [← hval]
  exact hsub

end

end Limit

end LandauDamping
