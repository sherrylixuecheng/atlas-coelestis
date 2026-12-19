import LandauDamping.Limit.Profile.Algebra
import LandauDamping.Limit.FieldApplications

/-!
# P10 Layer D — `eq:unreg-profile`, exact at every velocity moment

The unregularized profile equation

    ∂_t f = -(𝓕[f] · ∇_v f⁰) - 𝓕[f] · 𝒟ₜ f

is `eq:reg-profile` with **no Gaussian symbol anywhere**. That is what makes this the packet's
cleanest deliverable: `S_ε` is the only operation of the closure table that does not commute with
`∂_η^α`, so with it gone the moment expansion is the single affine remainder of item 2 — no
`Finset.Iic` sum at all — and `unregQuad` is the honest `α`-th velocity moment of `𝓕[f]·𝒟ₜf`
rather than a binder.

## What is a theorem here and what is a hypothesis

* **The equation, at every `α`**: `UnregProfileSolution.heqn`, with no binder for the quadratic
  term and no naming equation. Items 2, 3, `M4` and `isVelocityMomentFamily_shearDot_dtMoment` make
  every moment explicit.
* **The difference equation, at every `α`**: `unreg_diff_hasDerivAt`. This is P15a item 28's
  `hlin`/`hdiff` pair **derived instead of assumed** — the whole of `thm:P15a-uniqueness` then
  reduces to a Grönwall plus P15a items 12/24/26, with no equation carried as a hypothesis
  anywhere. Note the difference is three-term rather than five-term: there is no regularizer index
  to difference.
* **`GATE-E`'s license** is inherited, and only for the *interpretation*: `unregQuad W t a α` is
  the `α`-th velocity moment of the `α = 0` term by `isVelocityMomentFamily_unregQuad`, whose
  `hcomm` hypothesis is the term-by-term differentiation of the shear's lattice sum
  (`MATH-P10-shear-momentderiv`). The structure itself is well-formed either way: `heqn` is a field
  and `unregQuad` a definition, so nothing in it is false.

## Two linearities that cost nothing here

`bareFieldCoeff` is linear in the datum with **no integrability hypothesis** — `bareTrace` is
evaluation at `η = t·k`, not a convolution, and the pointwise identity is the landed
`Limit.bareFieldCoeff_sub` (`Limit/FieldApplications.lean`), cited rather than restated — and
`dtMoment` is linear in its family by `ring`. Both
are why the unregularized difference equation needs only the summability of the shear sums, and none
of the `MixedCoeffL2` package that `Profile/Algebra.lean`'s regularized twin threads through
`FieldTrace.fieldCoeff_sub`.

## Interval and regime

`heqn` on `0 ≤ t`; everything else at every real `t`. Every `d`, every kernel symbol `W`. Nothing
here is an inequality.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `eq:unreg-profile` (`:932`).
`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `thm:P15a-uniqueness` and
`eq:P15a-uniqueness-class` for the difference equation.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Two linearities of the unregularized data -/

/-- **`bareFieldCoeff` is subtractive in the datum, as an identity of field families.**

The landed `Limit.bareFieldCoeff_sub` (`Limit/FieldApplications.lean`, `cor:P15-field-appl`(b)'s
first step) states this pointwise in `(k, j)` and with **no** hypotheses; this is the same fact
packaged as a function identity, which is the shape `shearDot_sub_field` consumes.

The regularized twin `FieldTrace.fieldCoeff_sub` needs `0 < ε`, fibre measurability and
`MixedCoeffL2` at both arguments, because `densityTrace` is a convolution and a Bochner integral
must be split. Here `bareTrace` is *evaluation* at `η = t·k`, so nothing is needed.

Faithfulness: exact (helper). -/
theorem bareFieldCoeff_sub_fun (W : LatticeVec d → ℂ) (b b' : MixedCoeffField d d) (t : ℝ) :
    bareFieldCoeff W (b - b') t = bareFieldCoeff W b t - bareFieldCoeff W b' t := by
  funext k j
  exact bareFieldCoeff_sub W b b' t k j

/-- **`dtMoment` is subtractive in the moment family.** Both summands of the bracket are linear in
the family, so this is `ring` coordinatewise.

Faithfulness: exact (helper). -/
theorem dtMoment_sub (t : ℝ) (c c' : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    dtMoment t (c - c') α = dtMoment t c α - dtMoment t c' α := by
  funext j k η
  simp only [dtMoment_apply, Pi.sub_apply]
  ring

/-! ## Item 19 — the unregularized quadratic term at every moment -/

/-- **Item 19 — the quadratic term of `eq:unreg-profile` at the `α`-th velocity moment.**

    unregQuad W t a α = 𝓕[a_0] · dtMoment t a α ,

the shear product of the *bare* field coefficient against `M4`'s streaming bracket. With no
regularizer there is no Gaussian symbol, so this is the whole expansion: the bracket **is** item 2's
right-hand side, and the shear passes `∂_η^α` with no remainder because `bareFieldCoeff` is
`η`-independent and the shift is an `η`-translation.

The bracket is `dtMoment` — the same name `Profile/QuadMoment.lean`'s regularized side uses. Two
spellings of one bracket in one tree is the failure `run_acceleration.md` §1.3 records.

Faithfulness: exact — the honest `α`-th moment of `𝓕[f]·𝒟ₜf`, not a binder. -/
def unregQuad (W : LatticeVec d → ℂ) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) : MixedCoeffField d d :=
  shearDot t (bareFieldCoeff W (a 0) t) (dtMoment t a α)

/-- **Item 20 — the `α = 0` collapse**, a one-line corollary of `M4`'s `dtMoment_zero` under the
shear rather than a separate computation. This is where convention (iii)'s truncated `ℕ`
subtraction dies for the `α − e_j` bracket on the unregularized side. -/
@[simp]
theorem unregQuad_zero (W : LatticeVec d → ℂ) (t : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d) :
    unregQuad W t a 0 = shearDot t (bareFieldCoeff W (a 0) t) (dtMul t (a 0)) := by
  simp only [unregQuad, dtMoment_zero]

/-- **Item 20's naming equation** — `unregQuad W t a` names the velocity moments of the `α = 0`
term.

This is `isVelocityMomentFamily_shearDot_dtMoment` at `E = 𝓕[a_0]`, so the whole content is
already proved: item 2 (`iteratedCoordDerivX_dtMul`) for the bracket and the landed
`FieldTrace.iteratedCoordDerivX_translation` for the shift, with `hcomm` the one remaining license.

**Faithfulness: exact, conditional on the term-by-term differentiation license `hcomm`** — blueprint
finding F5, `GATE-E(γ)`, register entry `MATH-P10-shear-momentderiv`. That sentence is the
`divergence:` of this declaration's `alignment:` row. -/
theorem isVelocityMomentFamily_unregQuad (W : LatticeVec d → ℂ) (t : ℝ)
    {a : (Fin d → ℕ) → MixedCoeffField d d} (ha : IsVelocityMomentFamily a)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    (hcomm : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      CoordSobolev.iteratedCoordDerivX α
          (fun ζ : X d => shearDot t (bareFieldCoeff W (a 0) t)
            (dtMul t (a 0)) k (xToEuclidean ζ))
        = fun ζ : X d => ∑' l : LatticeVec d, ∑ j : Fin d,
            bareFieldCoeff W (a 0) t l j * CoordSobolev.iteratedCoordDerivX α
              (fun ζ' : X d => dtMul t (a 0) j (k - l)
                (xToEuclidean ζ' - t • latticeToEuclidean l)) ζ) :
    IsVelocityMomentFamily (unregQuad W t a) :=
  isVelocityMomentFamily_shearDot_dtMoment t (bareFieldCoeff W (a 0) t) ha hareg hcomm

/-! ## Item 21 — the unregularized solution concept -/

/-- **Item 21 — `eq:unreg-profile` on the coefficient carrier: the solution concept.**

    ∂_t â_α(t,k,η) = −(𝓕[â_0(t)]·(∇_v f̂⁰)_α)(k,η) − unregQuad W t â α (k,η) ,

pointwise in `(k, η)`, for `0 ≤ t` and every multi-index. Same six data fields as
`RegProfileSolution`, and **no** binder for the quadratic term and no naming equation.

faithfulness: **exact**, with the same recorded conditionality as `RegProfileSolution` and for the
same reason. Every term of `eq:unreg-profile` at every multi-index is a named function of the
family, and the equation is the source's own display in mixed Fourier coefficients. The claim that
`unregQuad W t a α` *is* the `α`-th velocity moment of the `α = 0` term rests on the shear passing
`∂_η^α`, i.e. on the license `hcomm` of `isVelocityMomentFamily_unregQuad` (`GATE-E`). The
structure is well-formed and nothing in it is false either way: `heqn` is a field and `unregQuad` a
definition; it is the interpretation that is conditional. -/
structure UnregProfileSolution (P : LDParameters d) (W : LatticeVec d → ℂ) where
  /-- The velocity-moment family: `a t α` is the mixed Fourier coefficient field of `v^α f(t)`. -/
  a : ℝ → (Fin d → ℕ) → MixedCoeffField d d
  /-- The equilibrium's velocity-moment family, `f̂⁰_α`. -/
  f0 : (Fin d → ℕ) → MixedCoeffField d d
  /-- `ass:P07-f0`: `f̂⁰_α` names the velocity moments of `f̂⁰`. -/
  hf0vel : IsVelocityMomentFamily f0
  /-- `f⁰` is spatially homogeneous, hence supported on the zero mode. -/
  hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η, f0 α k η = 0
  /-- `run_acceleration.md` §1.1's naming predicate, at every time. -/
  hvel : ∀ t : ℝ, IsVelocityMomentFamily (a t)
  /-- Measurability of every moment fibre. -/
  hmeas : ∀ (t : ℝ) (α : Fin d → ℕ),
    AEStronglyMeasurable (mixedCoeffUncurry (a t α)) (coeffMeasure d d)
  /-- **`eq:unreg-profile`**, pointwise in `(k, η)`, at every multi-index, for `0 ≤ t`. -/
  heqn : ∀ t : ℝ, 0 ≤ t → ∀ (α : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    HasDerivAt (fun s => a s α k η)
      (-(shearDot t (bareFieldCoeff W (a t 0) t) (gradVCoeff f0 α)) k η
        - unregQuad W t (a t) α k η) t

/-! ## Item 22 — the difference equation, at every moment -/

/-- **The bilinear splitting of item 22, with the two equations supplied pointwise.**

The whole algebraic content of `unreg_diff_hasDerivAt`, stated for two *raw* coefficient families
`b`, `b'` sharing an equilibrium `f0`, at one time, one multi-index and one frequency, with each
family's own instance of `eq:unreg-profile` handed in rather than projected off a structure.

Factored out on 2026-09-06 so that the horizon-indexed sibling
`Limit.UnregProfileSolutionOn` (`Limit/Profile/UnregOn.lean`) reuses it verbatim instead of
duplicating the proof: `UnregProfileSolution.heqn` is asserted at every `0 ≤ t` and at every
multi-index, the `_On` sibling only on the open horizon `(0,T)` and on the retained range, and
nothing in this argument sees the difference — it reads the equation at a **single** `(t, α, k, η)`.

Faithfulness: exact (the algebra of item 22; the pointwise-in-`(k,η)` divergence is recorded on
`unreg_diff_hasDerivAt`). -/
theorem unreg_diff_hasDerivAt_of_heqn (W : LatticeVec d → ℂ)
    (b b' : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (f0 : (Fin d → ℕ) → MixedCoeffField d d) {t : ℝ}
    (α : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hU : HasDerivAt (fun s => b s α k η)
      (-(shearDot t (bareFieldCoeff W (b t 0) t) (gradVCoeff f0 α)) k η
        - unregQuad W t (b t) α k η) t)
    (hU' : HasDerivAt (fun s => b' s α k η)
      (-(shearDot t (bareFieldCoeff W (b' t 0) t) (gradVCoeff f0 α)) k η
        - unregQuad W t (b' t) α k η) t)
    (r₁ : Summable (shearTerm t (bareFieldCoeff W (b t 0) t) (gradVCoeff f0 α) k η))
    (r₂ : Summable (shearTerm t (bareFieldCoeff W (b' t 0) t) (gradVCoeff f0 α) k η))
    (q₁ : Summable (shearTerm t (bareFieldCoeff W (b t 0) t) (dtMoment t (b t) α) k η))
    (q₂ : Summable (shearTerm t (bareFieldCoeff W (b' t 0) t) (dtMoment t (b t) α) k η))
    (q₃ : Summable (shearTerm t (bareFieldCoeff W (b' t 0) t) (dtMoment t (b' t) α) k η)) :
    HasDerivAt (fun s => b s α k η - b' s α k η)
      (-(shearDot t (bareFieldCoeff W (b t 0 - b' t 0) t) (gradVCoeff f0 α)) k η
        - shearDot t (bareFieldCoeff W (b t 0 - b' t 0) t) (dtMoment t (b t) α) k η
        - shearDot t (bareFieldCoeff W (b' t 0) t) (dtMoment t (b t - b' t) α) k η) t := by
  classical
  have hsub := hU.sub hU'
  have hEsub : bareFieldCoeff W (b t 0 - b' t 0) t
      = bareFieldCoeff W (b t 0) t - bareFieldCoeff W (b' t 0) t :=
    bareFieldCoeff_sub_fun W (b t 0) (b' t 0) t
  have hbg : shearDot t (bareFieldCoeff W (b t 0 - b' t 0) t) (gradVCoeff f0 α) k η
      = shearDot t (bareFieldCoeff W (b t 0) t) (gradVCoeff f0 α) k η
        - shearDot t (bareFieldCoeff W (b' t 0) t) (gradVCoeff f0 α) k η := by
    rw [hEsub]
    exact shearDot_sub_field t (bareFieldCoeff W (b t 0) t)
      (bareFieldCoeff W (b' t 0) t) (gradVCoeff f0 α) k η r₁ r₂
  have hq₁ : shearDot t (bareFieldCoeff W (b t 0 - b' t 0) t) (dtMoment t (b t) α) k η
      = shearDot t (bareFieldCoeff W (b t 0) t) (dtMoment t (b t) α) k η
        - shearDot t (bareFieldCoeff W (b' t 0) t) (dtMoment t (b t) α) k η := by
    rw [hEsub]
    exact shearDot_sub_field t (bareFieldCoeff W (b t 0) t)
      (bareFieldCoeff W (b' t 0) t) (dtMoment t (b t) α) k η q₁ q₂
  have hq₂ : shearDot t (bareFieldCoeff W (b' t 0) t) (dtMoment t (b t - b' t) α) k η
      = shearDot t (bareFieldCoeff W (b' t 0) t) (dtMoment t (b t) α) k η
        - shearDot t (bareFieldCoeff W (b' t 0) t) (dtMoment t (b' t) α) k η := by
    rw [dtMoment_sub]
    exact shearDot_sub_data t (bareFieldCoeff W (b' t 0) t)
      (dtMoment t (b t) α) (dtMoment t (b' t) α) k η q₂ q₃
  have hval : ((-(shearDot t (bareFieldCoeff W (b t 0) t) (gradVCoeff f0 α)) k η
        - unregQuad W t (b t) α k η)
      - (-(shearDot t (bareFieldCoeff W (b' t 0) t) (gradVCoeff f0 α)) k η
        - unregQuad W t (b' t) α k η))
      = -(shearDot t (bareFieldCoeff W (b t 0 - b' t 0) t) (gradVCoeff f0 α)) k η
        - shearDot t (bareFieldCoeff W (b t 0 - b' t 0) t) (dtMoment t (b t) α) k η
        - shearDot t (bareFieldCoeff W (b' t 0) t) (dtMoment t (b t - b' t) α) k η := by
    simp only [unregQuad]
    linear_combination hbg + hq₁ + hq₂
  rw [← hval]
  exact hsub

/-- **Item 22 — `thm:P15a-uniqueness`'s difference equation, derived at every multi-index.**

For two solutions of `eq:unreg-profile` sharing the same equilibrium,

    ∂_t(â_α − â'_α) = −𝓕[â_0 − â'_0]·(∇_vf̂⁰)_α
                        − 𝓕[â_0 − â'_0]·dtMoment t â α
                        − 𝓕[â'_0]·dtMoment t (â − â') α .

`HasDerivAt.sub` of the two `heqn`s, then the **three**-term bilinear difference
`Q(f,f) − Q(g,g) = Q(f−g,f) + Q(g,f−g)` — once only, there being no regularizer index to
difference — plus `bareFieldCoeff_sub_fun` and `dtMoment_sub`, neither of which needs integrability.

This is precisely P15a item 28's `hlin`/`hdiff` pair for the unregularized equation, **derived
instead of assumed**.

⚠ **Divergence from the blueprint's display, disclosed.** The blueprint writes the three-term
right-hand side as an identity of coefficient fields with the two `Fin d`-indexed brackets inline;
they are written here with `M4`'s name `dtMoment` (which the blueprint's own amendment asks for),
and the statement is **pointwise in `(k, η)`**, because `shearDot` is a `tsum` and the five
summability hypotheses that make the three splittings non-vacuous are statements at a fixed
frequency — the same disclosure as `Profile/Algebra.lean`'s items 11 and 12.

faithfulness: weaker: stated pointwise in the frequency `(k, η)` rather than as an identity of
coefficient fields, because `shearDot` is a `tsum` and the summability hypotheses that make the
bilinear splitting non-vacuous are statements at a fixed frequency. Otherwise exact, at every
multi-index. -/
theorem unreg_diff_hasDerivAt {P : LDParameters d} {W : LatticeVec d → ℂ}
    (U U' : UnregProfileSolution P W) (hf0 : U.f0 = U'.f0) {t : ℝ} (ht : 0 ≤ t)
    (α : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (r₁ : Summable (shearTerm t (bareFieldCoeff W (U.a t 0) t) (gradVCoeff U.f0 α) k η))
    (r₂ : Summable (shearTerm t (bareFieldCoeff W (U'.a t 0) t) (gradVCoeff U.f0 α) k η))
    (q₁ : Summable (shearTerm t (bareFieldCoeff W (U.a t 0) t)
      (dtMoment t (U.a t) α) k η))
    (q₂ : Summable (shearTerm t (bareFieldCoeff W (U'.a t 0) t)
      (dtMoment t (U.a t) α) k η))
    (q₃ : Summable (shearTerm t (bareFieldCoeff W (U'.a t 0) t)
      (dtMoment t (U'.a t) α) k η)) :
    HasDerivAt (fun s => U.a s α k η - U'.a s α k η)
      (-(shearDot t (bareFieldCoeff W (U.a t 0 - U'.a t 0) t) (gradVCoeff U.f0 α)) k η
        - shearDot t (bareFieldCoeff W (U.a t 0 - U'.a t 0) t)
            (dtMoment t (U.a t) α) k η
        - shearDot t (bareFieldCoeff W (U'.a t 0) t)
            (dtMoment t (U.a t - U'.a t) α) k η) t := by
  refine unreg_diff_hasDerivAt_of_heqn W U.a U'.a U.f0 α k η ?_ ?_ r₁ r₂ q₁ q₂ q₃
  · exact U.heqn t ht α k η
  · have hU' := U'.heqn t ht α k η
    rwa [← hf0] at hU'

/-! ## Item 23 — the two witnesses (`GATE-D(b)`) -/

/-- **A spatially homogeneous profile generates no bare field.**

Easier than the regularized twin `fieldCoeff_eq_zero_of_homogeneous`: `bareTrace` is evaluation at
`η = t·k`, so at `k ≠ 0` the hypothesis applies directly and at `k = 0` the `k_j` prefactor
vanishes.

Faithfulness: exact (helper). -/
theorem bareFieldCoeff_eq_zero_of_homogeneous (W : LatticeVec d → ℂ)
    (b : MixedCoeffField d d) (hb : ∀ k : LatticeVec d, k ≠ 0 → ∀ η, b k η = 0) (t : ℝ) :
    bareFieldCoeff W b t = fun _ _ => (0 : ℂ) := by
  funext k j
  by_cases hk : k = 0
  · subst hk
    simp [bareFieldCoeff]
  · rw [bareFieldCoeff, bareTrace, hb k hk (t • latticeToEuclidean k)]
    ring

/-- **Item 23, `GATE-D(b)` — the stationary homogeneous family solves `eq:unreg-profile`.**

As `regProfileSolution_of_zeroMode`, at `bareFieldCoeff` instead of `fieldCoeff`. Parametrized by an
arbitrary zero-mode-supported velocity-moment family, so it costs no construction, and it denies the
degeneracy that `heqn` might force `a ≡ 0`.

Faithfulness: exact (inhabitation; no source label). -/
theorem unregProfileSolution_of_zeroMode (P : LDParameters d) (W : LatticeVec d → ℂ)
    (b f0 : (Fin d → ℕ) → MixedCoeffField d d)
    (hbvel : IsVelocityMomentFamily b)
    (hbmeas : ∀ α : Fin d → ℕ,
      AEStronglyMeasurable (mixedCoeffUncurry (b α)) (coeffMeasure d d))
    (hbhom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η, b α k η = 0)
    (hf0vel : IsVelocityMomentFamily f0)
    (hf0hom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η, f0 α k η = 0) :
    ∃ U : UnregProfileSolution P W, U.a = (fun _ => b) ∧ U.f0 = f0 := by
  classical
  refine ⟨{ a := fun _ => b, f0 := f0, hf0vel := hf0vel, hf0hom := hf0hom,
            hvel := fun _ => hbvel, hmeas := fun _ α => hbmeas α, heqn := ?_ }, rfl, rfl⟩
  intro t _ht α k η
  have hE : bareFieldCoeff W (b 0) t = fun _ _ => (0 : ℂ) :=
    bareFieldCoeff_eq_zero_of_homogeneous W (b 0) (hbhom 0) t
  have hbg : shearDot t (bareFieldCoeff W (b 0) t) (gradVCoeff f0 α) k η = 0 := by
    rw [hE, shearDot_zero_field]
  have hquad : unregQuad W t b α k η = 0 := by
    rw [unregQuad, hE, shearDot_zero_field]
  have hval : (-(shearDot t (bareFieldCoeff W (b 0) t) (gradVCoeff f0 α)) k η
      - unregQuad W t b α k η) = 0 := by
    simp only [hbg, hquad, neg_zero, sub_zero]
  rw [hval]
  exact hasDerivAt_const t (b α k η)

/-- **Item 23 — the zero datum inhabits the bundle.** Necessary, and by itself insufficient; see
`unregProfileSolution_of_zeroMode`.

Faithfulness: exact (inhabitation; no source label). -/
theorem unregProfileSolution_zero (P : LDParameters d) (W : LatticeVec d → ℂ) :
    Nonempty (UnregProfileSolution P W) := by
  classical
  have hvel : IsVelocityMomentFamily
      (fun _ : Fin d → ℕ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) := by
    intro α k
    simpa using iteratedCoordDerivX_zero_fun α
  have hmeas : ∀ α : Fin d → ℕ, AEStronglyMeasurable
      (mixedCoeffUncurry (fun _ _ => (0 : ℂ) : MixedCoeffField d d)) (coeffMeasure d d) :=
    fun _ => aestronglyMeasurable_const
  have hhom : ∀ (α : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ η,
      (fun _ _ => (0 : ℂ) : MixedCoeffField d d) k η = 0 := fun _ _ _ _ => rfl
  obtain ⟨U, _, _⟩ := unregProfileSolution_of_zeroMode P W
    (fun _ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d))
    (fun _ => (fun _ _ => (0 : ℂ) : MixedCoeffField d d))
    hvel hmeas (fun α => hhom α) hvel (fun α => hhom α)
  exact ⟨U⟩

end

end Limit

end LandauDamping
