import LandauDamping.Limit.CauchyRepair.PairingAlgebra
import LandauDamping.Limit.CauchyRepair.Finiteness
import LandauDamping.Limit.CauchyRepair.Order
import LandauDamping.Limit.CauchyRepair.DiffFamily
import LandauDamping.Limit.CauchyRepair.Streaming
import LandauDamping.Limit.CauchyRepair.FieldXlow

/-!
# `thm:P15a-uniqueness`' class `𝒰`, and the analytic licences its assembly threads

`thm:P15a-uniqueness` is stated *in a class*: the source's `𝒰` is "continuous into `X_low` with
`sup_{t ≤ T} 𝓔_t(u(t)) < ∞` on every finite horizon", and `rem:P15a-uniq-easy` says in as many
words that `X_low`-membership alone does not suffice. So a size/regularity hypothesis on each
solution is **faithful, not a weakening**. What must never come back is a field carrying the
*equation*.

## `UnregClass` — GATE-H4(β), and its invariant

**Invariant, checked: no field of `UnregClass` mentions `HasDerivAt`, `unregQuad`, `gradVCoeff`, or
any right-hand side.** The class is indexed by a `Limit.UnregProfileSolution`, so it cannot stand in
for one: every field is a statement of *size*, *regularity*, *integrability* or *symmetry* about
that solution's own data `U.a` and `U.f0`.

Keeping `gradVCoeff` out is not cosmetic and it cost one lemma: the assembly needs
`‖(∇_v f̂⁰)_α^j‖_{H^{q_0}}` finite and bounded, and the class supplies instead the same data for
`f̂⁰` itself, one Sobolev order higher. `Limit.sobolevNormQ_gradVCoeff_le`
(`CauchyRepair/Streaming.lean`) is what closes the gap — the price of the bracket `∇_v` is exactly
one order, with no `t`-factor.

Likewise the class carries its size and finiteness data **only** at its internal order threshold
`σ_𝒰 = 2q_0 + 2d + 3` (`Limit.uniqSigma`); every lower order the assembly reads — `p_mid`,
`q_0 + 1`, `q_0` — is derived by `CauchyRepair/Order.lean`. That is what makes "Sobolev regularity
above `q_0`" a single hypothesis rather than four.

## `UnregDiffLicense` — the pair-level analytic licences, and why they are hypotheses

Every shear in this development is a `tsum` and every pairing is a `tsum` of Bochner integrals, so
the identities the assembly performs — the bilinear splitting of the difference equation
(`Limit.unreg_diff_hasDerivAt`), the moment split (`Limit.shearDot_dtMoment_split`), the exact
cancellation (`Limit.re_inner_sobolev_shear_eq_re_inner_comm`) — are **false**, not merely
unprovable, without pointwise summability: Mathlib's `tsum` is `0` on the divergent branch, so both
sides would take junk values independently.

Those licences are genuinely pair-level: each mentions the field coefficients of one solution
against the data of the other, e.g. `Ê[â'_0]·(â_α − â'_α)`, so **none of them can be a field of a
single-solution class**. They are collected here, in the shape their consumers need, with two
properties that make the resulting theorem non-vacuous rather than vacuous-in-spirit:

* they are all of the species this repository already carries on landed statements — the five
  `Summable (shearTerm …)` slots of `Limit.unreg_diff_hasDerivAt`, the two of
  `Limit.shearDot_dtMoment_split`, the eight analytic slots of
  `Limit.re_inner_sobolev_shear_eq_re_inner_comm`, and the `hFubini`/`hint` slots of
  `Limit/Profile/Mild.lean` — and **not one of them is the conclusion of anything**; and
* they are jointly satisfiable and are discharged in this packet, at the stationary homogeneous
  family, where the bare field vanishes identically and every shear is `0`
  (`Limit.unreg_uniqueness_nonvacuous`).

⚠ **Disclosure, and its 2026-09-06 resolution.** The blueprint's item 41 threads these "from
`CU`/`CU'`". Read literally as "a field of a single-solution class" that is not possible for the
cross terms, and `UnregDiffLicense` is therefore a separate, pair-indexed bundle. But the bundle is
now a **theorem** about any two class members: `Limit.unregDiffLicense_of_classes`
(`Limit/EpsilonLimit/HkmClass/PairCancel.lean`) constructs all twelve licences from two
`UnregClass` memberships alone, symmetrically, with no Gevrey, no regularization and no `ε`-limit
fact anywhere in the derivation. What paid for it is the class's enlarged internal order
`σ_𝒰` (see `Limit.uniqSigma`), not a new estimate.

## Interval and regime

`t` ranges over the horizon `Set.Icc 0 T` wherever a size bound is asserted, and over all of `ℝ`
where only regularity is (`U.a` is defined for every time and `UnregProfileSolution.heqn` holds for
`0 ≤ t`). Constants are bound outside every quantifier over `t`, `α`, `k`, `η`, as
`AGENTS.md` requires.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`, `thm:P15a-uniqueness` and its class
(`eq:P15a-uniqueness-class`); `_formalization/p15a_cauchy_repair.blueprint.md`, Layer H-D item 41
(`GATE-H4(β)`). Register entries `MATH-P15a-uniqueness-assembly`, `MATH-P08-Wreal`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The class's internal order threshold -/

/-- **The Sobolev order at which the class's three order-dependent fields are asserted**,

    σ_𝒰(q₀, d)  =  2q₀ + 2d + 3  =  2q₀ + 1 + 2ρ    at    ρ = d + 1 .

`Limit.cancelLicense_of_envBound` derives all nine slots of `Limit.CancelLicense` at the *bare*
field from a decaying pointwise envelope `⟨k,η⟩^{2q₀+1+2ρ}‖ĝ(k,η)‖ ≤ S` with `ρ > d`
(`Limit/BareCancel/`), and the Sobolev sup trace spends `d + 1` orders of the class's `L²` datum.
So the class must carry `hL2`, `hfin` and `hbound` — **and only those three of its seventeen
fields; the other fourteen are order-free** — at `σ_𝒰` rather than at `p_mid = q₀ + d + 1`, i.e.
its `L²` datum at `pmidOf σ_𝒰 d = 2q₀ + 3d + 4`.

`ρ = d + 1` is the smallest admissible choice at which `d < ρ` is a *theorem* rather than a
hypothesis, which is why the threshold is a closed form in `(q₀, d)` and never a binder.

**This parameter appears in no public statement.** It is internal to `UnregClass`'s own definition,
exactly as `Limit.pmidOf` is, and `thm:MV`'s binders never see it — the precedent is locked
decision 13. Register entry `DEBT-R9-class-order-enlargement`. -/
noncomputable def uniqSigma (q0 : ℝ) (d : ℕ) : ℝ := 2 * q0 + 2 * (d : ℝ) + 3

/-- `σ_𝒰 = 2q₀ + 1 + 2(d+1)`: the threshold written in the shape
`Limit.cancelLicense_of_envBound` reads, at `ρ = d + 1`. -/
theorem uniqSigma_eq_rho (q0 : ℝ) (d : ℕ) :
    uniqSigma q0 d = 2 * q0 + 1 + 2 * ((d : ℝ) + 1) := by
  rw [uniqSigma]; ring

/-- The enlarged data order `pmidOf σ_𝒰 d = 2q₀ + 3d + 4`, in closed form. -/
theorem pmidOf_uniqSigma (q0 : ℝ) (d : ℕ) :
    pmidOf (uniqSigma q0 d) d = 2 * q0 + 3 * (d : ℝ) + 4 := by
  rw [pmidOf, uniqSigma]; ring

/-- Every order the assembly reads — `q₀`, `q₀ + 1`, `p_mid` and `σ_𝒰` itself — sits below the
enlarged data order, so each of the class's three enlarged fields descends to it by one
monotonicity step. This is the single arithmetic fact the whole sweep runs on. -/
theorem pmidOf_le_pmidOf_uniqSigma {q0 : ℝ} (hq0 : 0 ≤ q0) (d : ℕ) :
    pmidOf q0 d ≤ pmidOf (uniqSigma q0 d) d := by
  have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [pmidOf, pmidOf, uniqSigma]
  linarith

/-- `σ_𝒰 ≤ pmidOf σ_𝒰 d`: the size and finiteness data descend from the data order to the
envelope order. -/
theorem uniqSigma_le_pmidOf_uniqSigma (q0 : ℝ) (d : ℕ) :
    uniqSigma q0 d ≤ pmidOf (uniqSigma q0 d) d := (q0_lt_pmidOf _ d).le

/-! ## The right-hand side of the difference equation, named -/

/-- **`Limit.unreg_diff_hasDerivAt`'s right-hand side as a coefficient field.**

    F_α = −Ê[b₀ − b'₀]·(∇_v f̂⁰)_α − Ê[b₀ − b'₀]·(𝒟ₜb)_α − Ê[b'₀]·(𝒟ₜ(b − b'))_α ,

the three-term bilinear difference at the multi-index `α`. Named because the energy identity
(`Limit.sq_xlowNorm_hasDerivAt`) pairs against it as a *field*, while
`Limit.unreg_diff_hasDerivAt` produces it pointwise; `unregDiffRhs_apply` is the `rfl` that
identifies the two.

Faithfulness: exact (naming; no source label). -/
def unregDiffRhs (W : LatticeVec d → ℂ) (t : ℝ)
    (b b' f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) : MixedCoeffField d d :=
  -(shearDot t (bareFieldCoeff W ((b - b') 0) t) (gradVCoeff f0 α))
    - shearDot t (bareFieldCoeff W ((b - b') 0) t) (dtMoment t b α)
    - shearDot t (bareFieldCoeff W (b' 0) t) (dtMoment t (b - b') α)

theorem unregDiffRhs_apply (W : LatticeVec d → ℂ) (t : ℝ)
    (b b' f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    unregDiffRhs W t b b' f0 α k η
      = -(shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (gradVCoeff f0 α)) k η
        - shearDot t (bareFieldCoeff W (b 0 - b' 0) t) (dtMoment t b α) k η
        - shearDot t (bareFieldCoeff W (b' 0) t) (dtMoment t (b - b') α) k η := rfl

/-! ## The two licence shapes -/

/-- **Fibrewise lattice summability of one shear product.** Exactly the `hsum` slot of
`Limit.shearDot_vector_sobolevNormQ_le`, named so that a licence bundle is a list of instances of
one predicate rather than a list of unfolded `Summable`s.

It is what makes a shear product *equal to* what it is written as: `shearDot` is a `tsum`, and a
non-summable family sends it to Mathlib's junk value `0`. -/
def ShearSummable (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) : Prop :=
  ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d),
    Summable fun l : LatticeVec d => E l j * u j (k - l) (η - t • latticeToEuclidean l)

/-- The `j`-summed form, which is what `Limit.shearTerm`-shaped hypotheses ask for. -/
theorem ShearSummable.summable_shearTerm {t : ℝ} {E : LatticeVec d → Fin d → ℂ}
    {u : Fin d → MixedCoeffField d d} (h : ShearSummable t E u) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : Summable (shearTerm t E u k η) := by
  classical
  refine (summable_sum (s := (Finset.univ : Finset (Fin d)))
    (f := fun (j : Fin d) (l : LatticeVec d) =>
      E l j * u j (k - l) (η - t • latticeToEuclidean l)) fun j _ => h k η j).congr ?_
  intro l
  rfl

/-- The three-term right-hand side, decomposed into the **four** terms the pairing estimate treats
separately: the moment split (`Limit.shearDot_dtMoment_split`) isolates the top-order transport
shear `Ê[â'_0]·𝒟ₜh_α`, to which `eq:P15a-exact-cancel` applies, from a lower-moment remainder with
no derivative on the data.

The two summability hypotheses are the split's, and they are needed for **truth**: `shearDot` is a
`tsum`, so a non-summable family would send both sides to Mathlib's junk value independently.

Faithfulness: exact (helper; the blueprint's item 42 applied once). -/
theorem unregDiffRhs_eq_four (W : LatticeVec d → ℂ) (t : ℝ)
    (b b' f0 : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (h1 : ShearSummable t (bareFieldCoeff W (b' 0) t) (dtMul t ((b - b') α)))
    (h2 : ShearSummable t (bareFieldCoeff W (b' 0) t)
      (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ((α j : ℕ) : ℂ) * (b - b') (α - Pi.single j 1) k η)) :
    unregDiffRhs W t b b' f0 α
      = -(shearDot t (bareFieldCoeff W ((b - b') 0) t) (gradVCoeff f0 α))
        - shearDot t (bareFieldCoeff W ((b - b') 0) t) (dtMoment t b α)
        - shearDot t (bareFieldCoeff W (b' 0) t) (dtMul t ((b - b') α))
        - shearDot t (bareFieldCoeff W (b' 0) t)
            (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
              ((α j : ℕ) : ℂ) * (b - b') (α - Pi.single j 1) k η) := by
  have hC : shearDot t (bareFieldCoeff W (b' 0) t) (dtMoment t (b - b') α)
      = shearDot t (bareFieldCoeff W (b' 0) t) (dtMul t ((b - b') α))
        + shearDot t (bareFieldCoeff W (b' 0) t)
            (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
              ((α j : ℕ) : ℂ) * (b - b') (α - Pi.single j 1) k η) := by
    funext k η
    exact shearDot_dtMoment_split t (bareFieldCoeff W (b' 0) t) (b - b') α k η
      (h1.summable_shearTerm k η) (h2.summable_shearTerm k η)
  rw [unregDiffRhs, hC]
  abel

/-- **The eight analytic licences of `eq:P15a-exact-cancel`**, bundled at one order, one time, one
field and one datum.

These are `Limit.re_inner_sobolev_shear_eq_re_inner_comm`'s hypotheses verbatim, minus its `hconj`
— which is *not* a licence but a consequence of the potential's and the datum's conjugate symmetry
(`Limit.bareFieldCoeff_conj`, `MATH-P08-Wreal`) and is therefore derived from `UnregClass` rather
than assumed here.

`h1`, `h2` license splitting one `tsum` into two; `hmeas`, `hint`, `habs` are item 11's licences at
the Sobolev-rescaled field; `hIA`, `hIC`, `hSC` license splitting the velocity integral and the
lattice sum into their two halves. All eight hold at `E = 0`, where every family is identically
zero. -/
structure CancelLicense (q t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d) where
  /-- Splitting the weighted shear `tsum`: the top-order half. -/
  h1 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)
  /-- Splitting the weighted shear `tsum`: the commutator half. -/
  h2 : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * g (k - l) (η - t • latticeToEuclidean l)
  /-- Measurability of the shear pairing integrand at the rescaled field. -/
  hmeas : ∀ k l : LatticeVec d,
    AEStronglyMeasurable (shearPairingIntegrand t E (sobolevMulCoeff q g) k l)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Absolute integrability of the shear pairing rows. -/
  hint : ∀ k : LatticeVec d,
    (∑' l : LatticeVec d, ∫⁻ η : EuclideanSpace ℝ (Fin d),
        ‖shearPairingIntegrand t E (sobolevMulCoeff q g) k l η‖ₑ) ≠ ⊤
  /-- Absolute summability of the shear pairing over the orbit. -/
  habs : Summable fun p : LatticeVec d × LatticeVec d =>
    ‖shearPairing t E (sobolevMulCoeff q g) p.1 p.2‖
  /-- Integrability of the top-order half of the velocity integral. -/
  hIA : ∀ k : LatticeVec d,
    Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
        ∑' l : LatticeVec d, shearPairingIntegrand t E (sobolevMulCoeff q g) k l η)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Integrability of the commutator half of the velocity integral. -/
  hIC : ∀ k : LatticeVec d,
    Integrable (fun η : EuclideanSpace ℝ (Fin d) =>
        (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η) * commCoeff q t E g k η)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
  /-- Summability of the commutator half over the lattice. -/
  hSC : Summable fun k : LatticeVec d => ∫ η : EuclideanSpace ℝ (Fin d),
    (starRingEnd ℂ) (((mixedBracket k η ^ q : ℝ) : ℂ) * g k η) * commCoeff q t E g k η
  /-- Product-measure measurability of the commutator coefficient field. `commCoeff` is a `tsum`,
  and a Banach-valued `tsum` is not measurable unconditionally at this Mathlib version (the
  disclosure `Limit.aestronglyMeasurable_shearDot` already records for the shear), so this is a
  licence of the same species as `hmeas` rather than a consequence of it. It holds identically at
  `E = 0`, where `commCoeff` vanishes. -/
  hcommmeas : AEStronglyMeasurable (mixedCoeffUncurry (commCoeff q t E g)) (coeffMeasure d d)

/-- **`eq:P15a-exact-cancel` in the pairing notation of `CauchyRepair/Pairing.lean`.**

    Re⟪⟨∇⟩^{q}g, ⟨∇⟩^{q}(Φ·𝒟ₜg)⟫ = Re⟪⟨∇⟩^{q}g, Ĉ[g]⟫ .

`Limit.re_inner_sobolev_shear_eq_re_inner_comm` restated, nothing more: the left-hand side of that
theorem *is* `coeffPairing (sobolevMulCoeff q g) (sobolevMulCoeff q (shearDot t E (dtMul t g)))`
and its right-hand side is `coeffPairing (sobolevMulCoeff q g) (commCoeff q t E g)`. Named because
the assembly rewrites with it inside a sum over multi-indices, where the unfolded `tsum`/`∫` form
is unreadable.

Faithfulness: exact (naming; the divergences are recorded on
`re_inner_sobolev_shear_eq_re_inner_comm`). -/
theorem re_coeffPairing_shearDot_dtMul_eq_comm (q : ℝ) {t : ℝ}
    (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (hconj : ∀ (l : LatticeVec d) (j : Fin d), E (-l) j = (starRingEnd ℂ) (E l j))
    (L : CancelLicense q t E g) :
    (coeffPairing (sobolevMulCoeff q g)
        (sobolevMulCoeff q (shearDot t E (dtMul t g)))).re
      = (coeffPairing (sobolevMulCoeff q g) (commCoeff q t E g)).re := by
  have hdt : (dtMul t g)
      = fun (j : Fin d) (k' : LatticeVec d) (η' : EuclideanSpace ℝ (Fin d)) =>
          Nonlinear.dtSymbol t k' η' j * g k' η' := by
    funext j k' η'
    rw [dtMul_apply]
  rw [coeffPairing, coeffPairing, hdt]
  exact re_inner_sobolev_shear_eq_re_inner_comm q E g hconj L.h1 L.h2 L.hmeas L.hint L.habs
    L.hIA L.hIC L.hSC

/-! ## Item 41 — the uniqueness class -/

/-- **Item 41, `GATE-H4(β)` — the class `𝒰` of `thm:P15a-uniqueness`.**

A bundle of *size*, *regularity*, *integrability* and *symmetry* statements about one
`Limit.UnregProfileSolution`, indexed by that solution.

⚠ **Invariant, asserted and checkable: no field mentions `HasDerivAt`, `unregQuad`, `gradVCoeff`,
or any right-hand side of `eq:unreg-profile`.** This is the whole difference from the superseded
`CauchyDifferenceData`: the class cannot stand in for a solution, only describe one.

## The fields, and what each is for

* `hq`, `hq0`, `hCW`, `hgam` — the standing parameter admissibility (`ass:P01-params` at the
  integer order `⌊m⌋`, `q_0` admissible, a positive potential constant, `γ_W ≥ 1`).
* `hN` — the *one* exponent condition `lem:P15a-commutator`'s applied form carries:
  `(N : ℝ) = q_0 + 1` makes the weighted mode sum's integer exponent *equal* the real one rather
  than cast, so this lands at integer `q_0`.
  **There is no `hside` field.** `bareFieldCoeff_mode_sum_le`'s finiteness side condition
  `d/2 < P_w + γ_W − N` is read at the intermediate data order `P_w := p_mid = q_0 + d + 1`
  (`eq:P15-pmid`), where it is `d/2 < d + γ_W` and hence a **theorem** — `Limit.hside_pmidOf`,
  with no hypothesis beyond `hN` and `hgam`. At the superseded `P_w := q_0` it read
  `γ_W > d/2 + 1`, which is false at the three-dimensional Coulomb exponent `d = 3`, `γ_W = 1`;
  `Limit.unreg_uniqueness_coulomb` is the instantiation certificate that the restriction is gone.
* `hW` — `ass:P00-potential`'s decay, the landed `ScatteringData` idiom verbatim.
* `hWconj`, `hbconj` — `GATE-B(β)`: conjugate symmetry of `Ŵ` and of the solution's zero-th moment,
  which `ass:P00-potential` does not supply (`MATH-P08-Wreal`) and which the exact cancellation
  needs.
* `hareg` is **finite-order** (`C^{⌊m⌋+2}`, since 2026-09-06), not `C^∞`. It matches
  `FieldTrace.S3RegX ⌊m⌋`'s own regularity clause exactly, and it is what makes the class
  satisfiable at the `ε` limit, whose zeroth fibre is differentiable only as far as the retained
  moment range reaches (`MATH-R9-limit-class-membership` item (b1); the `S3RegX` half of the same
  fix is item (a)). Everything downstream reads the naming equations on
  `multiIndexLeDeg d ⌊m⌋` only, so the truncated conclusions are what the estimates consume —
  `Limit.diff_isVelocityMomentFamilyOn` in place of the old full-range form.
* `hareg`, `hS3`, `hS3mid`, `hL2` — the fibre regularity `lem:P15-field` Steps 1–3 consume, at
  **two** weight orders. `hS3` is at `q_0`, which is what `sum_shear_pairing_le` reads (its own side
  condition is at `N = 0` and carries no `γ_W` threshold, and its route uses `q_0` simultaneously as
  data order and output mode weight); `hS3mid` is the same bundle at `p_mid`, which is what
  `sum_comm_pairing_le` reads. **Neither implies the other**: `S3RegX q g` is a bundle of
  `Integrable`/`MemLp` statements about the derivatives `∂^β(w·g)` of the *weighted* fibre, so
  changing `w`'s order changes every one of them, and `CauchyRepair/Order.lean`'s monotonicity
  lemmas — which cover `weightedCoeffSq`, `sobolevNormQ` and `xlowNorm` — cannot cover it. See
  register entry `DEBT-P19-mid-order-class`. `hL2` is carried at the **enlarged** order
  `pmidOf σ_𝒰 d` only; its `p_mid` and `q_0` forms are the derived
  `UnregClass.hL2mid`/`hL2low`, because the weight *increases* with the order.
* `hL2`, `hfin`, `hbound` — **and only these three of the seventeen fields** — are the
  *order-dependent* ones, and since 2026-09-06 they are asserted at the enlarged internal threshold
  `σ_𝒰 = 2q₀ + 2d + 3` (`Limit.uniqSigma`), i.e. `hL2` at `pmidOf σ_𝒰 d = 2q₀ + 3d + 4`. That is
  exactly the order at which `Limit.cancelLicense_of_envBound` derives all nine slots of
  `Limit.CancelLicense` at the bare field from the class's own pointwise envelope, so
  `Limit.UnregDiffLicense` becomes a theorem about any two class members rather than a bundle of
  hypotheses (`Limit.unregDiffLicense_of_classes`). Every lower order the assembly reads — `q₀`,
  `q₀ + 1`, `p_mid`, and `σ_𝒰` itself — is one monotonicity step below it and is *derived*
  (`UnregClass.hL2mid`/`hfinMid`/`hboundMid`, then `hfin1`/`hbound1`, then `hfin0`/`hbound0`, in
  `CauchyRepair/UniqData.lean` through `CauchyRepair/Order.lean`). The enlargement is internal to
  this definition and appears in no public binder — locked decision 13's precedent; register entry
  `DEBT-R9-class-order-enlargement`, which prices and authorizes it.
* `hfin`, `hbound` — finiteness and the size bound `sup_{t ≤ T}` of the source's class, at that
  enlarged order (`def:P15-Xmid` with `q₀` read at `σ_𝒰`), which dominates the `q_0 + 1` order the
  streaming bracket `𝒟ₜ` spends, the `q_0` order the estimates consume, and the `p_mid` order the
  commutator group consumes.
* `hf0meas`, `hf0fin`, `hf0bound` — the same three for the equilibrium datum `f̂⁰`, also at `p_mid`,
  from which the `∇_v f̂⁰` data is derived by `sobolevNormQ_gradVCoeff_le`.
* `hf0areg`, `hf0L2` — the equilibrium twins of `hareg` and `hL2mid`, added 2026-09-06 so that the
  equilibrium's retained moments carry a *pointwise* envelope (`UnregClass.norm_f0_moment_le`) and
  not merely an `X_mid` size bound. Only the energy majorant of `GATE-H1`
  (`MATH-P15a-uniqueness-assembly` residual (b)) reads them.

Faithfulness: weaker: the source's class `𝒰` is "continuous into `X_low`, with
`sup_{t≤T}𝓔_t(u(t)) < ∞` on every finite horizon"; the Lean class replaces the Gevrey energy by the
fixed finite Sobolev order `pmidOf σ_𝒰 d = 2q_0 + 3d + 4` of `eq:P15-pmid` read at the internal
threshold `σ_𝒰 = 2q_0 + 2d + 3` (which `𝓔_t` dominates through
`xlowNorm_le_enerFun`), and it additionally carries the conjugate symmetry of `Ŵ` and of the datum
that `ass:P00-potential` does not supply (`MATH-P08-Wreal`) and the integer-order bookkeeping
`hN : (N : ℝ) = q_0 + 1`, which restricts the applied commutator estimate to integer `q_0`.
Register entries `MATH-P15a-uniqueness-assembly`, `MATH-P08-Wreal`,
`DEBT-P19-mid-order-class`. -/
structure UnregClass (P : LDParameters d) (W : LatticeVec d → ℂ) (q0 T M C_W gamma : ℝ)
    (N : ℕ) (U : UnregProfileSolution P W) where
  /-- `ass:P01-params`'s `m > d/2` at the integer order `⌊m⌋`. -/
  hq : d < 2 * Nat.floor P.m
  /-- `q_0` is an admissible low Sobolev order. -/
  hq0 : q0Admissible P q0
  /-- The applied commutator estimate's integer-order bookkeeping. -/
  hN : (N : ℝ) = q0 + 1
  /-- The potential constant is positive. -/
  hCW : 0 < C_W
  /-- `γ_W ≥ 1`. -/
  hgam : 1 ≤ gamma
  /-- `ass:P00-potential`: the interaction's mode decay. -/
  hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma))
  /-- `GATE-B(β)`: `Ŵ` is conjugate-symmetric. -/
  hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k)
  /-- `GATE-B(β)`: the solution's zero-th moment is conjugate-symmetric. -/
  hbconj : ∀ (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
    U.a t 0 (-k) (-η) = (starRingEnd ℂ) (U.a t 0 k η)
  /-- **Finite-order** regularity of every zero-th-moment fibre, in the position-space chart, at
  the order `⌊m⌋ + 2` — exactly `FieldTrace.S3RegX ⌊m⌋`'s own regularity clause, and exactly what
  the retained moment range `|α| ≤ ⌊m⌋` consumes (`+2` is that bundle's Clairaut budget). See
  `MATH-R9-limit-class-membership` item (b1): this field asked for `ContDiff ℝ ∞` until
  2026-09-06, which is unsatisfiable at the `ε` limit at any budget. -/
  hareg : ∀ (t : ℝ) (m : LatticeVec d),
    ContDiff ℝ ((Nat.floor P.m + 2 : ℕ) : WithTop ℕ∞)
      (fun ζ : X d => U.a t 0 m (xToEuclidean ζ))
  /-- `lem:P15-field` Step 1's fibre bundle, at the weight `q_0` — what the three shear groups
  read. -/
  hS3 : ∀ (t : ℝ) (k : LatticeVec d),
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * U.a t 0 k (xToEuclidean ζ))
  /-- The same fibre bundle at the intermediate weight `p_mid` — what the commutator group reads.
  Not derivable from `hS3`, and `hS3` not from it: see the class docstring and
  `DEBT-P19-mid-order-class`. -/
  hS3mid : ∀ (t : ℝ) (k : LatticeVec d),
    S3RegX (Nat.floor P.m) (fun ζ : X d =>
      ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean ζ) : ℝ) : ℂ)
        * U.a t 0 k (xToEuclidean ζ))
  /-- Fibrewise weighted `L²` integrability of every moment, at the weight
  `pmidOf σ_𝒰 d = 2q₀ + 3d + 4` (`Limit.uniqSigma`). The `p_mid` and `q_0` forms are the derived
  `UnregClass.hL2mid` and `UnregClass.hL2low`. -/
  hL2 : ∀ (t : ℝ) (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (pmidOf (uniqSigma q0 d) d) 0 0 k ξ * ‖U.a t α k ξ‖) ^ 2)
  /-- Finiteness of the weighted coefficient square, at the enlarged data order
  `pmidOf σ_𝒰 d`. -/
  hfin : ∀ (t : ℝ), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevWeight (pmidOf (uniqSigma q0 d) d))
      (mixedCoeffUncurry (U.a t α)) ≠ ⊤
  /-- **The class `𝒰`**: `X_mid` control at the enlarged order, uniformly on the horizon. -/
  hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
    xmidNorm P (uniqSigma q0 d) (fun α => mixedCoeffUncurry (U.a t α)) ≤ M
  /-- Product-measure measurability of the equilibrium datum's moments. -/
  hf0meas : ∀ α : Fin d → ℕ,
    AEStronglyMeasurable (mixedCoeffUncurry (U.f0 α)) (coeffMeasure d d)
  /-- Finiteness for the equilibrium datum, at the intermediate order `p_mid`. -/
  hf0fin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevWeight (pmidOf q0 d)) (mixedCoeffUncurry (U.f0 α)) ≠ ⊤
  /-- The size of the equilibrium datum, at the intermediate order `p_mid`. -/
  hf0bound : xmidNorm P q0 (fun α => mixedCoeffUncurry (U.f0 α)) ≤ M
  /-- **Finite-order regularity of the equilibrium's zeroth fibre**, at the same budget `⌊m⌋ + 2`
  as `hareg` — the equilibrium twin of that field.

  Added 2026-09-06 for `MATH-P15a-uniqueness-assembly` residual (b). The energy identity's
  dominating function needs a *pointwise* envelope of the difference equation's right-hand side,
  one term of which is the shear against `∇_v f̂⁰`; and a pointwise envelope of an equilibrium
  moment is exactly the Sobolev sup trace, which reads the naming equations
  (`UnregProfileSolution.hf0vel`, already carried and untruncated), fibre measurability
  (`hf0meas`, already carried), this regularity clause and `hf0L2`. Neither of the last two was
  derivable from the rest, and no field before residual (b) read them. -/
  hf0areg : ∀ m : LatticeVec d,
    ContDiff ℝ ((Nat.floor P.m + 2 : ℕ) : WithTop ℕ∞)
      (fun ζ : X d => U.f0 0 m (xToEuclidean ζ))
  /-- Fibrewise weighted `L²` integrability of every retained equilibrium moment, at the weight
  `pmidOf (q₀+1) d` — the equilibrium twin of `UnregClass.hL2mid`, and the second input of the same sup
  trace. Stated at `p_mid` and not at the enlarged `σ_𝒰`: the equilibrium enters the energy
  majorant through a *flat* bound only (the decay is spent by the difference, not by the datum),
  so nothing asks for more. -/
  hf0L2 : ∀ (k : LatticeVec d), ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (pmidOf (q0 + 1) d) 0 0 k ξ * ‖U.f0 α k ξ‖) ^ 2)

/-! ## The pair-level licences -/

/-- **The analytic licences the assembly of `thm:P15a-uniqueness` threads**, for an ordered pair of
solutions on the horizon `[0, T]`.

Each field is a fibrewise summability or an integrability statement about one explicitly named
family — never a conclusion. Read the module docstring for why these cannot be fields of
`UnregClass`: every one of them mixes the field coefficients of one solution with the data of the
other.

The ten `ShearSummable` fields are, in order: the three families `Limit.unreg_diff_hasDerivAt`
needs for its `∇_v f̂⁰` term, the three it needs for its two `𝒟ₜ` terms, the two the difference
shear and its moment split need, and the two the split produces (the top-order transport shear and
the lower-moment remainder). `hcancel` is `eq:P15a-exact-cancel`'s bundle at the difference field.

All are satisfied identically when the bare field vanishes, which is the case
`Limit.unreg_uniqueness_nonvacuous` exhibits. -/
structure UnregDiffLicense (P : LDParameters d) (W : LatticeVec d → ℂ) (q0 T : ℝ)
    (U U' : UnregProfileSolution P W) where
  /-- `Ê[â_0]·(∇_v f̂⁰)_α` — `unreg_diff_hasDerivAt`'s `r₁`. -/
  hgradU : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U.a t 0) t) (gradVCoeff U.f0 α)
  /-- `Ê[â'_0]·(∇_v f̂⁰)_α` — `unreg_diff_hasDerivAt`'s `r₂`. -/
  hgradU' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t) (gradVCoeff U.f0 α)
  /-- `Ê[â_0 − â'_0]·(∇_v f̂⁰)_α` — the difference field, group (i) of the estimate. -/
  hgradDiff : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α)
  /-- `Ê[â_0]·(𝒟ₜâ)_α` — `unreg_diff_hasDerivAt`'s `q₁`. -/
  hmomUU : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U.a t 0) t) (dtMoment t (U.a t) α)
  /-- `Ê[â'_0]·(𝒟ₜâ)_α` — `unreg_diff_hasDerivAt`'s `q₂`. -/
  hmomU'U : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U.a t) α)
  /-- `Ê[â'_0]·(𝒟ₜâ')_α` — `unreg_diff_hasDerivAt`'s `q₃`. -/
  hmomU'U' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U'.a t) α)
  /-- `Ê[â_0 − â'_0]·(𝒟ₜâ)_α` — group (ii) of the estimate. -/
  hmomDiff : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) α)
  /-- `Ê[â'_0]·(𝒟ₜ(â − â'))_α` — the term the moment split acts on. -/
  hmomTail : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U.a t - U'.a t) α)
  /-- `Ê[â'_0]·𝒟ₜ(â_α − â'_α)` — group (iii), the top-order transport shear. -/
  hmomTop : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t)
      (dtMul t ((U.a t - U'.a t) α))
  /-- `Ê[â'_0]·(α_j(â_{α−e_j} − â'_{α−e_j}))_j` — group (iv), the lower-moment remainder. -/
  hmomLow : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t)
      (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)
  /-- `eq:P15a-exact-cancel`'s eight licences, at the difference field and the difference datum. -/
  hcancel : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    CancelLicense q0 t (bareFieldCoeff W (U'.a t 0) t) (U.a t α - U'.a t α)

end

end Limit

end LandauDamping
