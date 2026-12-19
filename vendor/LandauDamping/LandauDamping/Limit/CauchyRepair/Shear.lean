import LandauDamping.Limit.Classes
import LandauDamping.Gevrey.Nonlinear.Interface
import LandauDamping.Base.GevreySymbol.MomentSup
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule

/-!
# P15a Layer A — the sheared product algebra

The coefficient-side form of multiplication by a free-transport pullback field, and the two
identities that make `lem:P15a-divfree` and `lem:P15a-exact-cancel` bookkeeping rather than
analysis.

## The carrier, and why the source's two defects do not arise here

`IntakeTex/P15a_cauchy_repair_pedantic.tex` works on the physical side, where `Φ = 𝓕[u]` is the
free-transport pullback `E[u](t, z + tv)` of a torus field. Two of its displayed steps have no
`L²`-based meaning there (planner findings M2 and M3): the pullback of a nonzero torus field is
**not** square-integrable over `𝕋^d × ℝ^d`, and its joint Fourier transform is the
lattice-supported measure `Σ_l Ê(l)·δ_{η = tl}` rather than a function.

On the coefficient carrier both difficulties are definitions rather than subtleties.
Multiplication by `Φ` **is** the sheared lattice convolution

    (Φ·u)^(k,η) = Σ_l Ê(l) · û(k − l, η − t·l) ,

which is `shearDot` below; the field enters only through its lattice coefficients `E l j`, and
nothing in this layer mentions an `L²` norm of `Φ`.

## Nothing here is Landau-damping-specific

Items 1–7 mention no field, no potential and no profile: only a lattice-indexed coefficient
family `E`, a coefficient field, and the shear `(k, η) ↦ (k − l, η − t·l)`. The one exception is
`Nonlinear.dtSymbol`, which is this repository's name for the symbol `i(η − tk)` of the streaming
operator `𝒟ₜ = ∇_v − t∇_z`; that symbol's *shear invariance* (`Nonlinear.dtSymbol_shift`) is the
whole content of `lem:P15a-divfree` in Fourier variables, so it is reused rather than restated.
The layer is a promotion candidate beside `Gevrey/Nonlinear/Decomposition/ShearSum.lean`
(register entry `PROM-P15a-shear`).

## Totality

`shearDot`, `shearDtDot` and `commCoeff` are `tsum`s, so they are **total**: no summability is
needed to write them down, and each takes Mathlib's junk value `0` at a point where the lattice
family fails to be summable. Summability enters only where a sum is *split*
(`sobolevWeight_shearDot_dt_eq`) or a fibre is measured (`aestronglyMeasurable_shearDot`), and it
is carried as a hypothesis exactly there.

## Interval and regime

Every real `t`, with no sign condition, and every `d`. The shear vector is
`t • latticeToEuclidean l`, the on-line convention of `Gevrey/Commutator/FieldComparison.lean`;
the conversion `⟨l, t·l⟩ ≤ √2·⟨t⟩·⟨l⟩` that every `(1+t)`-power in this packet comes from is done
once, in `CauchyRepair/Symbol.lean`, and never here.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `lem:P15a-divfree` (`eq:P15a-divfree`),
`lem:P15a-exact-cancel` (`eq:P15a-exact-cancel`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 1 — the sheared product -/

/-- **The sheared product `Φ·u` in coefficients.**

For a lattice-indexed vector family `E` (the Fourier coefficients of a torus field) and a
`Fin d`-indexed family `u` of coefficient fields,

    (shearDot t E u)(k, η) = Σ_l Σ_j E(l)_j · u_j(k − l, η − t·l) .

This is the Fourier representation of the dot product `Φ · u` where `Φ` is the free-transport
pullback of the torus field with coefficients `E` — the tex's own `∫ Φ̂(ξ − ζ) û(ζ) dζ`
specialized to the lattice-supported `Φ̂ = Σ_l Ê(l)·δ_{η = tl}`.

Written with `tsum`, hence total: no summability hypothesis is needed to form it.

Faithfulness: exact. -/
def shearDot (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (u : Fin d → MixedCoeffField d d) :
    MixedCoeffField d d :=
  fun k η => ∑' l : LatticeVec d, ∑ j : Fin d,
    E l j * u j (k - l) (η - t • latticeToEuclidean l)

theorem shearDot_apply (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearDot t E u k η
      = ∑' l : LatticeVec d, ∑ j : Fin d,
          E l j * u j (k - l) (η - t • latticeToEuclidean l) := rfl

/-! ## Item 2 — the scalar case -/

/-- **The scalar slice.** When every component of `u` is the same field `w`, the `j`-sum collapses
onto the coefficients: `shearDot t E (fun _ => w) = Σ_l (Σ_j E(l)_j) · w(k − l, η − t·l)`.

Faithfulness: exact (helper). -/
theorem shearDot_scalar (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d) :
    shearDot t E (fun _ => w)
      = fun k η => ∑' l : LatticeVec d,
          (∑ j : Fin d, E l j) * w (k - l) (η - t • latticeToEuclidean l) := by
  funext k η
  exact tsum_congr fun l => (Finset.sum_mul _ _ _).symm

/-! ## Item 3 — `lem:P15a-divfree` on the coefficient carrier -/

/-- **`eq:P15a-divfree`, termwise.** The symbol of `𝒟ₜ = ∇_v − t∇_z` may be moved from the
*inner* (shifted) frequency to the *outer* one inside every term of the sheared product:

    E(l)_j · (p_j(k − l, η − t·l) · ŵ(k − l, η − t·l))
      = E(l)_j · p_j(k, η) · ŵ(k − l, η − t·l) .

This **is** `lem:P15a-divfree` in Fourier variables. The source proves that `𝒟ₜ` annihilates the
free-transport pullback field, `𝒟ₜ·Φ = 0`, and concludes that `Φ` slides through `𝒟ₜ`; on the
coefficient carrier the same fact is the shear invariance of the symbol
`p_j(k, η) = i(η − tk)_j`, which is the landed `Nonlinear.dtSymbol_shift`.

Regime: every `t`, `k`, `l`, `η`, `j`. Pure algebra — no summability, no `l ≠ 0`.

Faithfulness: exact. -/
theorem shearDot_dtSymbol_termwise (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (w : MixedCoeffField d d) (k l : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    E l j * (Nonlinear.dtSymbol t (k - l) (η - t • latticeToEuclidean l) j
        * w (k - l) (η - t • latticeToEuclidean l))
      = E l j * Nonlinear.dtSymbol t k η j * w (k - l) (η - t • latticeToEuclidean l) := by
  rw [Nonlinear.dtSymbol_shift, mul_assoc]

/-! ## Item 4 — `Φ·𝒟ₜw = 𝒟ₜ·(Φw)` -/

/-- **The coefficient field of `𝒟ₜ·(Φ w)`**, the streaming divergence of the sheared product:

    (shearDtDot t E w)(k, η) = Σ_l Σ_j E(l)_j · p_j(k, η) · ŵ(k − l, η − t·l) ,

with the symbol at the **outer** frequency. Total, like `shearDot`. -/
def shearDtDot (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d) :
    MixedCoeffField d d :=
  fun k η => ∑' l : LatticeVec d, ∑ j : Fin d,
    E l j * Nonlinear.dtSymbol t k η j * w (k - l) (η - t • latticeToEuclidean l)

theorem shearDtDot_apply (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearDtDot t E w k η
      = ∑' l : LatticeVec d, ∑ j : Fin d,
          E l j * Nonlinear.dtSymbol t k η j * w (k - l) (η - t • latticeToEuclidean l) := rfl

/-- **`eq:P15a-divfree`, assembled: `Φ·𝒟ₜw = 𝒟ₜ·(Φ w)`.**

The sheared product of `E` against the family `j ↦ p_j·ŵ` (that is, `Φ·𝒟ₜw`) equals
`shearDtDot t E w` (that is, `𝒟ₜ·(Φ w)`) — the identity that turns the derivative-loss
bookkeeping of `find:I` into algebra: one derivative is gained by the commutator and one spent by
`𝒟ₜ`, net zero.

⚠ **Deviation from the blueprint's displayed form, recorded.** Blueprint item 4 writes the
right-hand side as `(Σ_j p_j(k,η)) · shearDot t E (fun _ => w) k η`. That is a scalar-for-vector
slip: `Σ_j E(l)_j p_j ≠ (Σ_j p_j)(Σ_j E(l)_j)`, so the displayed identity is false for `d > 1`,
while the statement below — with the two indices kept paired, as the dot product `E · 𝒟ₜ` requires
— is the intended content of `lem:P15a-divfree` and is what every consumer needs.

Regime: every `t`, every `E`, every `w`; no summability (both sides are the *same* `tsum`, term by
term).

Faithfulness: exact. -/
theorem shearDot_dt_eq_shearDtDot (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (w : MixedCoeffField d d) :
    shearDot t E (fun j k η => Nonlinear.dtSymbol t k η j * w k η) = shearDtDot t E w := by
  funext k η
  rw [shearDot_apply, shearDtDot_apply]
  refine tsum_congr fun l => Finset.sum_congr rfl fun j _ => ?_
  exact shearDot_dtSymbol_termwise t E w k l η j

/-! ## Item 5 — the commutator coefficient -/

/-- **`eq:P15a-exact-cancel`, the `C[w]` half.** The coefficient field of the commutator
`C[w] = 𝒟ₜ·[⟨∇⟩^q, Φ·]w`:

    Ĉ[w](k, η) = Σ_l Σ_j E(l)_j · p_j(k, η) · (⟨k,η⟩^q − ⟨k−l, η−t·l⟩^q) · ŵ(k−l, η−t·l) ,

the tex's `Ĉ[w](ξ) = ∫ Φ̂(ξ−ζ) p(ζ) [⟨ξ⟩^q − ⟨ζ⟩^q] ŵ(ζ) dζ` with the integral the lattice sum
and `p` at the outer frequency by `shearDot_dtSymbol_termwise`.

All powers are `Real.rpow`. Total: a `tsum`, no summability needed to form it.

Faithfulness: exact. -/
def commCoeff (q t : ℝ) (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d) :
    MixedCoeffField d d :=
  fun k η => ∑' l : LatticeVec d, ∑ j : Fin d,
    E l j * Nonlinear.dtSymbol t k η j
      * ((mixedBracket k η ^ q
          - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
      * w (k - l) (η - t • latticeToEuclidean l)

theorem commCoeff_apply (q t : ℝ) (E : LatticeVec d → Fin d → ℂ) (w : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    commCoeff q t E w k η
      = ∑' l : LatticeVec d, ∑ j : Fin d,
          E l j * Nonlinear.dtSymbol t k η j
            * ((mixedBracket k η ^ q
                - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l) := rfl

/-! ## Item 6 — the bookkeeping split -/

/-- **`eq:P15a-exact-cancel`, the split.** Multiplying the sheared product by the Sobolev symbol
`⟨k,η⟩^q` and moving the symbol inside the shear costs exactly the commutator:

    ⟨k,η⟩^q · (Φ·𝒟ₜw)^(k,η)
      = (Φ·𝒟ₜ(⟨∇⟩^q w))^(k,η) + Ĉ[w](k,η) .

The tex says of this display that "it is bookkeeping, not a claim", and so it is: the identity is
termwise (add and subtract `⟨k−l, η−t·l⟩^q` inside the lattice sum). What is *not* free is
splitting one `tsum` into two, so the two summability hypotheses `h1`, `h2` are carried — they are
the absolute convergence of the two halves at the point `(k, η)`, and the majorant of
`CauchyRepair/Symbol.lean` supplies them at every consumer.

Faithfulness: exact. -/
theorem sobolevWeight_shearDot_dt_eq (q t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (w : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (h1 : Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * w (k - l) (η - t • latticeToEuclidean l))
    (h2 : Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((mixedBracket k η ^ q
            - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
        * w (k - l) (η - t • latticeToEuclidean l)) :
    ((mixedBracket k η ^ q : ℝ) : ℂ)
        * shearDot t E (fun j k η => Nonlinear.dtSymbol t k η j * w k η) k η
      = shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j
          * ((mixedBracket k' η' ^ q : ℝ) : ℂ) * w k' η') k η
        + commCoeff q t E w k η := by
  classical
  -- the first right-hand summand, with the symbol moved to the outer frequency
  have hfirst : shearDot t E (fun j k' η' => Nonlinear.dtSymbol t k' η' j
        * ((mixedBracket k' η' ^ q : ℝ) : ℂ) * w k' η') k η
      = ∑' l : LatticeVec d, ∑ j : Fin d,
          E l j * Nonlinear.dtSymbol t k η j
            * ((mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l) := by
    rw [shearDot_apply]
    refine tsum_congr fun l => Finset.sum_congr rfl fun j _ => ?_
    rw [Nonlinear.dtSymbol_shift]
    ring
  -- the termwise identity: add and subtract the shifted weight
  have hterm : ∀ l : LatticeVec d,
      ((mixedBracket k η ^ q : ℝ) : ℂ) * (∑ j : Fin d,
          E l j * (Nonlinear.dtSymbol t (k - l) (η - t • latticeToEuclidean l) j
            * w (k - l) (η - t • latticeToEuclidean l)))
        = (∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * ((mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
              * w (k - l) (η - t • latticeToEuclidean l))
          + ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
              * ((mixedBracket k η ^ q
                  - mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q : ℝ) : ℂ)
              * w (k - l) (η - t • latticeToEuclidean l) := by
    intro l
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nonlinear.dtSymbol_shift, Complex.ofReal_sub]
    ring
  rw [hfirst, commCoeff_apply, shearDot_apply, ← tsum_mul_left,
    ← Summable.tsum_add h1 h2]
  exact tsum_congr hterm

/-! ## Item 7 — measurability of the fibre -/

/-- **The velocity fibres of a sheared product are a.e.-strongly measurable.**

`shearDot` is a lattice `tsum` of finite sums of *shifted* fibres of `u`; each shift is a
translation of `EuclideanSpace ℝ (Fin d)`, hence measure preserving
(`measurePreserving_sub_right`), so every term is a.e.-strongly measurable.

Route: the partial sums over `Finset (LatticeVec d)` are finite sums of shifted fibres, hence
a.e.-strongly measurable, and where the family is summable they converge to the `tsum`
(`Summable.hasSum` *is* that `Tendsto` along `atTop`). `aestronglyMeasurable_of_tendsto_ae` then
applies, because `atTop` on `Finset (LatticeVec d)` is countably generated — `LatticeVec d` is
`Fin d → ℤ`, which is countable.

⚠ **Divergence from the blueprint's item 7, disclosed.** The blueprint states this with `deps:[1]`
and **no** hypothesis beyond measurability of `u`'s fibres. An a.e.-summability hypothesis is added.
It is not removable by a better proof at this Mathlib version: measurability of a `tsum` valued in a
Banach space is available here only for `ℝ≥0∞`/`ℝ≥0` (`Measurable.ennreal_tsum`), and on the
non-summable branch the `tsum` is Mathlib's junk value `0` while the partial sums do not converge to
it, so no limit argument reaches the unconditional statement. Discharging `hsum` at a consumer is
free: each one already holds a summable `ℓ¹`-majorant for the lattice family (the shape
`memLp_summable_and_mixedL2_le_of_enorm_le_shearConv` consumes), and absolute convergence gives
`Summable`.

Regime: every `t` (no sign condition), every `E`, every `k`, every `u` with a.e.-strongly
measurable fibres, and a.e.-summability of the lattice family at the fixed mode `k`.

Faithfulness: weaker: an a.e.-summability hypothesis on the lattice family is added, which the
source's helper role does not state, because a Banach-valued `tsum` is not measurable
unconditionally at this Mathlib version. -/
theorem aestronglyMeasurable_shearDot (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (u : Fin d → MixedCoeffField d d)
    (hu : ∀ (j : Fin d) (k : LatticeVec d),
      AEStronglyMeasurable (u j k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : LatticeVec d)
    (hsum : ∀ᵐ η : EuclideanSpace ℝ (Fin d),
      Summable fun l : LatticeVec d => ∑ j : Fin d,
        E l j * u j (k - l) (η - t • latticeToEuclidean l)) :
    AEStronglyMeasurable (shearDot t E u k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  -- the `l`-th summand of the lattice series, as a function of the velocity frequency
  set g : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun l η => ∑ j : Fin d, E l j * u j (k - l) (η - t • latticeToEuclidean l) with hg
  -- each summand is a.e.-strongly measurable: a finite sum of shifted fibres
  have hgm : ∀ l : LatticeVec d,
      AEStronglyMeasurable (g l) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro l
    have hshift : ∀ j : Fin d, AEStronglyMeasurable
        (fun η : EuclideanSpace ℝ (Fin d) => E l j * u j (k - l) (η - t • latticeToEuclidean l))
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      intro j
      exact ((hu j (k - l)).comp_measurePreserving
        (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (t • latticeToEuclidean l))).const_mul _
    have hfun : g l
        = ∑ j : Fin d, fun η : EuclideanSpace ℝ (Fin d) =>
            E l j * u j (k - l) (η - t • latticeToEuclidean l) := by
      funext η
      rw [Finset.sum_apply, hg]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum Finset.univ fun j _ => hshift j
  -- every partial sum is a.e.-strongly measurable
  have hpart : ∀ s : Finset (LatticeVec d),
      AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, g l η)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro s
    have hfun : (fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, g l η) = ∑ l ∈ s, g l := by
      funext η
      rw [Finset.sum_apply]
    rw [hfun]
    exact Finset.aestronglyMeasurable_sum s fun l _ => hgm l
  refine aestronglyMeasurable_of_tendsto_ae
    (Filter.atTop : Filter (Finset (LatticeVec d))) hpart ?_
  filter_upwards [hsum] with η hη
  exact hη.hasSum

/-! ## Item 8 — the moment-family closure, and exactly what it is conditional on

**Read this section before answering `GATE-E` of
`_formalization/p10_regprofile_coefficient_carrier.blueprint.md`.** That gate asks what form this
item lands in, and the answer is: **conditional, on two named licenses, of which one is a pure
calculus fact and the other is differentiation under the lattice sum.** -/

/-- **The velocity-moment class is closed under the sheared product — conditionally.**

`X_low`'s data class is a velocity-moment family of coefficient fields, and the shear product must
stay inside it. Termwise that is immediate and is the blueprint's own sketch: `E` carries no
`η`-dependence and the shift `η ↦ η − t·l` is a *translation*, so `∂_η^α` of the `l`-th term is the
translate of `∂_η^α`, and `ha` names it as `i^{|α|}·a_α` at the shifted mode. Summed, the family of
the shear product is the shear product of the family.

## What is conditional, and why — finding F5 of the P10 regprofile blueprint

⚠ **The blueprint states this item with `deps:[1,7]` and no analytic hypothesis. That is not
provable.** Two steps are not free, and they are carried as the two hypotheses below:

* `hreg` — **standing regularity, not a license.** `ContDiff ℝ ∞` of each velocity fibre of the
  `α = 0` member. Every consumer in this development already carries it (it is the `S3RegX` bundle's
  content), and it is what the translation chain rule needs. Note `iteratedCoordDerivX` is *total*,
  returning `fderiv`'s junk value `0` off the differentiable set, so smoothness is genuinely needed
  rather than cosmetic.
* `hcomm` — **the real license, and the one `GATE-E` is about.** `∂_η^α` must commute with the
  lattice `tsum`. This is differentiation under an infinite series and needs a locally uniform
  summable bound on the derivatives: Mathlib's `contDiff_tsum` / `iteratedFDeriv_tsum`
  (`Mathlib/Analysis/Calculus/SmoothSeries.lean`) require `∀ n ≤ N, Summable (v n)` together with
  `∀ n ≤ N, ∀ i x, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ v n i`. Nothing weaker suffices: without it the
  `tsum` is Mathlib's junk value `0` on the divergent branch and no derivative identity can hold
  there. Note that `iteratedCoordDerivX` is a *coordinate* fold rather than `iteratedFDeriv`, and
  the landed bridge `norm_iteratedCoordDerivX_le_norm_iteratedFDeriv` runs the wrong way (it pushes
  estimates *down* from `iteratedFDeriv`), so even with `SmoothSeries` in hand a consumer must
  supply the bound at the coordinate fold.

**For `GATE-E`, therefore, the answer is unambiguous: there is EXACTLY ONE license, and it is the
interchange.** The blueprint's sketch names two mechanisms — "`∂_η^α` commutes with the shear
because `E` is `η`-independent and the shift is a translation" — and the translation half is
**proved here**, not assumed, from the landed `iteratedCoordDerivX_translation`
(`Base/FieldTrace/PullbackField/ChainRule.lean:374`) plus `ha` and `hreg`. So a consumer of this
item inherits `hcomm` and nothing else. Branch (γ) of `GATE-E` is therefore what this item supports;
branch (β) ("derive the license from the standing energy") remains open as future work and would
discharge `hcomm` from `bareFieldCoeff_l1_le_xlowNorm` plus a sup bound on the moment fibres —
nothing in this packet does it. Branch (α) would put `hcomm` into a solution structure, which this
file does not do.

**Nonvacuity.** `hcomm` holds whenever `E` has finite support (the `tsum` is a `Finset.sum`, and
differentiation commutes with finite sums), in particular at `E = 0`, so the hypothesis is
satisfiable and the statement is not vacuous.

Regime: every `t` (no sign condition), every `E`, every moment family `a` with `C^∞` fibres.

Faithfulness: weaker: the source's closure claim is unconditional, while the Lean statement carries
one explicit license — the term-by-term differentiation of the lattice sum (`hcomm`), which
genuinely requires a summable uniform derivative bound (Mathlib's `contDiff_tsum` /
`iteratedFDeriv_tsum`) and is register entry `MATH-P10-shear-momentderiv`. The translation half of
the source's argument is proved rather than assumed. -/
theorem isVelocityMomentFamily_shearDot (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    {a : (Fin d → ℕ) → MixedCoeffField d d} (ha : IsVelocityMomentFamily a)
    (hreg : ∀ m : LatticeVec d,
      ContDiff ℝ ∞ (fun ζ : Geometry.X d => a 0 m (xToEuclidean ζ)))
    (hcomm : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      CoordSobolev.iteratedCoordDerivX α
          (fun ζ : Geometry.X d => shearDot t E (fun _ => a 0) k (xToEuclidean ζ))
        = fun ζ : Geometry.X d => ∑' l : LatticeVec d,
            (∑ j : Fin d, E l j)
              * CoordSobolev.iteratedCoordDerivX α
                  (fun ζ' : Geometry.X d =>
                    a 0 (k - l) (xToEuclidean ζ' - t • latticeToEuclidean l)) ζ) :
    IsVelocityMomentFamily (fun α => shearDot t E (fun _ => a α)) := by
  classical
  -- the re-norming is additive, so a shear shift in `EuclideanSpace` is a translation on `X d`
  have hadd : ∀ (ζ : Geometry.X d) (c : EuclideanSpace ℝ (Fin d)),
      xToEuclidean (ζ + (-(euclideanToX c))) = xToEuclidean ζ - c := by
    intro ζ c
    ext i
    simp [xToEuclidean, euclideanToX, sub_eq_add_neg]
  -- **The translation half of the blueprint's sketch, proved rather than assumed.**
  have hshift : ∀ (β : Fin d → ℕ) (m : LatticeVec d) (c : EuclideanSpace ℝ (Fin d)),
      CoordSobolev.iteratedCoordDerivX β
          (fun ζ : Geometry.X d => a 0 m (xToEuclidean ζ - c))
        = fun ζ : Geometry.X d =>
            Complex.I ^ (∑ i, β i) * a β m (xToEuclidean ζ - c) := by
    intro β m c
    have hfun : (fun ζ : Geometry.X d => a 0 m (xToEuclidean ζ - c))
        = fun ζ : Geometry.X d =>
            (fun ζ' : Geometry.X d => a 0 m (xToEuclidean ζ')) (ζ + (-(euclideanToX c))) := by
      funext ζ
      rw [← hadd ζ c]
    rw [hfun, FieldTrace.iteratedCoordDerivX_translation β (hreg m) (-(euclideanToX c)),
      ha β m]
    funext ζ
    simp only [hadd]
  -- the assembly: `hcomm` moves `∂_η^α` inside the lattice sum, then `hshift` termwise
  intro α k
  have hzero : (fun α => shearDot t E (fun _ => a α)) 0 = shearDot t E (fun _ => a 0) := rfl
  rw [hzero, hcomm α k]
  funext ζ
  have hterm : ∀ l : LatticeVec d,
      (∑ j : Fin d, E l j)
          * CoordSobolev.iteratedCoordDerivX α
              (fun ζ' : Geometry.X d =>
                a 0 (k - l) (xToEuclidean ζ' - t • latticeToEuclidean l)) ζ
        = Complex.I ^ (∑ i, α i)
            * ((∑ j : Fin d, E l j)
                * a α (k - l) (xToEuclidean ζ - t • latticeToEuclidean l)) := by
    intro l
    rw [congrFun (hshift α (k - l) (t • latticeToEuclidean l)) ζ]
    ring
  rw [tsum_congr hterm, tsum_mul_left]
  congr 1
  exact (congrFun (congrFun (shearDot_scalar t E (a α)) k) (xToEuclidean ζ)).symm

end

end Limit

end LandauDamping
