import LandauDamping.Limit.GlobalData.QuadPairing
import LandauDamping.Limit.GlobalData.Forcing
import LandauDamping.Limit.Existence.Gevrey.Terms

/-!
# P22 moment-cancellation Layer E, part 2 — the shear objects at a finitely supported field

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §7, items E1–E2 and the
measurability they need.)

`Limit.shearMulCoeff` and `Limit.commCoeffW` are lattice `tsum`s, hence **total** and equal to
Mathlib's junk `0` off the summable set. At the regularized field `Limit.fieldCoeff ε W c t` they
are not: `Π_ε` has finite mode support (`Limit.fieldCoeff_eq_zero_of_not_mem_regModes`), so both
series are `Finset` sums over `Limit.regModes`. That single fact discharges, at once,

* every `Summable`-in-`ℓ` clause of `Limit.RegQuadLicence`'s `hLeib` and of
  `Limit.ShearCancelLicence`'s `h1`/`h2` — a finitely supported family is summable;
* fibrewise measurability of both objects — a finite sum of measurable summands;
* the Gevrey envelope of both — `Limit.gevBound_shear_shift` at each of the finitely many modes,
  exactly as `Limit.gevBound_shearDot_of_support` does for `Limit.shearDot`.

**This is the only place `Π_ε` is used in Layer E**, and it is why no lattice decay of the field is
needed — the same mechanism `Limit/Existence/Gevrey/Terms.lean`'s module docstring records for
Part B.

## The outer-frequency multiplier

`Limit.shearMulCoeff` evaluates its multiplier `μ` at the **outer** frequency `(k, η)`, so `μ` is
not part of the shear and contributes a bare `‖μ‖ ≤ K` to every bound and a measurability clause
of its own. All five shapes of the blueprint's §1 table have a bounded, fibrewise-continuous `μ`:
constants, `Nonlinear.dtSymbol` (`Limit.measurable_dtSymbol_fibre`) and
`Nonlinear.sepsDerivSymbol` (`continuous_sepsDerivSymbol_fibre` below).

## Interval and regime

Every `d`, every `ε > 0`, every real `t` with `|t| ≤ T`, Gevrey exponent `0 ≤ s ≤ 1` and radius
`lam ≥ 0` for the envelope statements (both forced by `Limit.gevBound_shear_shift`'s
`mixedBracket_rpow_add_le`); no restriction at all for the measurability and finite-sum statements.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` — the standing analytic assumptions
`ass:P08-S`/`ass:P08-R`, which is what these lemmas replace by theorems at the regularized field.
No displayed equation of the source corresponds to a declaration here.

## Main declarations

* `shearMulCoeff_eq_finsetSum_of_support`, `commCoeffW_eq_finsetSum_of_support` -- the two `tsum`s
  as `Finset` sums.
* `summable_shearMulCoeff_mode`, `summable_commCoeff_mode`, `summable_drop_mode` -- the `ℓ`-series.
* `aestronglyMeasurable_shearMulCoeff_of_support`, `aestronglyMeasurable_commCoeffW_of_support`,
  `aestronglyMeasurable_shearPairingIntegrand` -- fibrewise measurability.
* `gevBound_shearMulCoeff_of_support` -- blueprint item E2.
* `continuous_sepsDerivSymbol_fibre` -- the mismatch symbol's fibre.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The two lattice series as `Finset` sums -/

/-- **`Limit.shearMulCoeff` at a finitely supported field is a `Finset` sum.** The
`Limit.shearDot` analogue is the landed `Limit.shearDot_eq_finsetSum_of_support`; the outer
multiplier `μ` rides along unchanged, because it does not depend on the summation index.

Regime: every `t`, `μ`, `y`, `k`, `η`, `d`. Faithfulness: exact (helper; no source label). -/
theorem shearMulCoeff_eq_finsetSum_of_support (t : ℝ) (s : Finset (LatticeVec d))
    (E : LatticeVec d → Fin d → ℂ) (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (y : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearMulCoeff t E μ y k η
      = ∑ l ∈ s, ∑ j : Fin d,
          E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l) := by
  classical
  rw [shearMulCoeff_apply]
  refine tsum_eq_sum fun l hl => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hEsupp l hl j, zero_mul, zero_mul]

/-- **`Limit.commCoeffW` at a finitely supported field is a `Finset` sum.**

Regime: every weight `Ψ`, every `t`, `w`, `k`, `η`, `d`.
Faithfulness: exact (helper; no source label). -/
theorem commCoeffW_eq_finsetSum_of_support (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (s : Finset (LatticeVec d)) (E : LatticeVec d → Fin d → ℂ)
    (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0) (w : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    commCoeffW Ψ t E w k η
      = ∑ l ∈ s, ∑ j : Fin d,
          E l j * Nonlinear.dtSymbol t k η j
            * ((Ψ k η - Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l) := by
  classical
  rw [commCoeffW_apply]
  refine tsum_eq_sum fun l hl => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hEsupp l hl j, zero_mul, zero_mul, zero_mul]

/-! ## The `ℓ`-series, from finite support -/

/-- **A family supported in a `Finset` is summable** — the shape every `Summable`-in-`ℓ` clause of
the two licence bundles takes at the regularized field. Faithfulness: exact (helper). -/
theorem summable_of_support_subset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    (s : Finset ι) {f : ι → M} (h : ∀ i ∉ s, f i = 0) : Summable f :=
  summable_of_ne_finset_zero h

/-- **`Limit.ShearCancelLicence`'s `h1` at a finitely supported field.**
Faithfulness: exact (helper; no source label). -/
theorem summable_shearMulCoeff_mode (t : ℝ) (s : Finset (LatticeVec d))
    (E : LatticeVec d → Fin d → ℂ) (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (y : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l) := by
  refine summable_of_support_subset s fun l hl => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hEsupp l hl j, zero_mul, zero_mul]

/-- **`Limit.RegQuadLicence`'s `hLeib` drop slots at a finitely supported field.**
Faithfulness: exact (helper; no source label). -/
theorem summable_drop_mode (t : ℝ) (s : Finset (LatticeVec d))
    (E : LatticeVec d → Fin d → ℂ) (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0)
    (c : ℂ) (y : MixedCoeffField d d) (j : Fin d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : LatticeVec d =>
      E l j * c * y (k - l) (η - t • latticeToEuclidean l) := by
  refine summable_of_support_subset s fun l hl => ?_
  rw [hEsupp l hl j, zero_mul, zero_mul]

/-- **`Limit.ShearCancelLicence`'s `h2` at a finitely supported field.**
Faithfulness: exact (helper; no source label). -/
theorem summable_commCoeff_mode (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (s : Finset (LatticeVec d)) (E : LatticeVec d → Fin d → ℂ)
    (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0) (w : MixedCoeffField d d)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    Summable fun l : LatticeVec d => ∑ j : Fin d,
      E l j * Nonlinear.dtSymbol t k η j
        * ((Ψ k η - Ψ (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
        * w (k - l) (η - t • latticeToEuclidean l) := by
  refine summable_of_support_subset s fun l hl => ?_
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [hEsupp l hl j, zero_mul, zero_mul, zero_mul]

/-! ## Fibrewise measurability -/

/-- **A pointwise `Finset` sum of measurable fibres is measurable**, in the `fun η => ∑ …`
spelling. `Finset.aestronglyMeasurable_sum` is stated at the *function* sum `∑ i ∈ s, f i`, and
unifying that against `fun η => ∑ i ∈ s, f i η` is a higher-order problem Lean will not solve — it
reports a stuck `ContinuousAdd ?m` instead. `Finset.sum_apply` once, here, is the whole fix.

Regime: every `d`, every index type, every finite index set.
Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_finsetSum_fun {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d) → ℂ)
    (h : ∀ i ∈ s, AEStronglyMeasurable (f i) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin d) => ∑ i ∈ s, f i η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hfun : (fun η : EuclideanSpace ℝ (Fin d) => ∑ i ∈ s, f i η) = ∑ i ∈ s, f i := by
    funext η
    rw [Finset.sum_apply]
  rw [hfun]
  exact Finset.aestronglyMeasurable_sum s h

/-- **The mismatch symbol's velocity fibre is continuous.** `Nonlinear.sepsDerivSymbol ε γ k` is a
coordinate derivative family of the `C^∞` Gaussian symbol
(`CoordSobolev.contDiff_euclidCoordDerivFamily` off `Nonlinear.contDiff_sepsSymbol`) — the same
step `Limit.measurable_sepsMomentTerm_symbol` takes, isolated here because Layer E needs the
symbol alone rather than the summand's whole multiplier.

Regime: every `d`, every `ε`, every `γ`, every mode.
Faithfulness: exact (helper; no source label). -/
theorem continuous_sepsDerivSymbol_fibre (ε : ℝ) (γ : Fin d → ℕ) (k : LatticeVec d) :
    Continuous fun η : EuclideanSpace ℝ (Fin d) => Nonlinear.sepsDerivSymbol ε γ k η :=
  (CoordSobolev.contDiff_euclidCoordDerivFamily γ
    (Nonlinear.contDiff_sepsSymbol (n := d) ε k)).continuous

/-- **The shifted velocity fibre of a coefficient field is measurable.** Translation by
`t·ℓ` preserves Lebesgue measure (`MeasureTheory.measurePreserving_sub_right`), so
`AEStronglyMeasurable.comp_measurePreserving` applies. The idiom is used inline a dozen times in
this repository; naming it once is what lets Layer E's three measurability lemmas be three lines
each.

Regime: every `d`, every field, every mode, every shift.
Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_shift (y : MixedCoeffField d d) (k : LatticeVec d)
    (hy : AEStronglyMeasurable (y k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (c : EuclideanSpace ℝ (Fin d)) :
    AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin d) => y k (η - c))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  hy.comp_measurePreserving
    (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d))) c)

/-- **`Limit.shearMulCoeff` has measurable velocity fibres at a finitely supported field**, given
measurable fibres of the datum and of the outer multiplier.

Regime: every `d`, `t`, `E` supported in `s`, every measurable `μ` and `y`.
Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_shearMulCoeff_of_support (t : ℝ) (s : Finset (LatticeVec d))
    (E : LatticeVec d → Fin d → ℂ) (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (hμ : ∀ (k' : LatticeVec d) (j : Fin d),
      AEStronglyMeasurable (fun η : EuclideanSpace ℝ (Fin d) => μ k' η j)
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (y : MixedCoeffField d d)
    (hy : ∀ k' : LatticeVec d,
      AEStronglyMeasurable (y k') (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : LatticeVec d) :
    AEStronglyMeasurable (shearMulCoeff t E μ y k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hfun : shearMulCoeff t E μ y k
      = fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, ∑ j : Fin d,
          E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l) := by
    funext η
    exact shearMulCoeff_eq_finsetSum_of_support t s E hEsupp μ y k η
  rw [hfun]
  refine aestronglyMeasurable_finsetSum_fun s _ fun l _ => ?_
  refine aestronglyMeasurable_finsetSum_fun Finset.univ _ fun j _ => ?_
  exact (aestronglyMeasurable_const.mul (hμ k j)).mul
    (aestronglyMeasurable_shift y (k - l) (hy (k - l)) (t • latticeToEuclidean l))

/-- **`Limit.shearDot` has measurable velocity fibres at a finitely supported field**, with **no**
a.e.-summability hypothesis — the landed `Limit.aestronglyMeasurable_shearDot` carries one because
it is stated at an arbitrary field, and finite mode support discharges it.

Regime: every `d`, `t`, `E` supported in `s`, every measurable vector datum.
Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_shearDot_of_support (t : ℝ) (s : Finset (LatticeVec d))
    (E : LatticeVec d → Fin d → ℂ) (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0)
    (u : Fin d → MixedCoeffField d d)
    (hu : ∀ (j : Fin d) (k' : LatticeVec d),
      AEStronglyMeasurable (u j k') (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : LatticeVec d) :
    AEStronglyMeasurable (shearDot t E u k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hfun : shearDot t E u k
      = fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, ∑ j : Fin d,
          E l j * u j (k - l) (η - t • latticeToEuclidean l) := by
    funext η
    exact shearDot_eq_finsetSum_of_support t s E hEsupp u k η
  rw [hfun]
  refine aestronglyMeasurable_finsetSum_fun s _ fun l _ => ?_
  refine aestronglyMeasurable_finsetSum_fun Finset.univ _ fun j _ => ?_
  exact aestronglyMeasurable_const.mul
    (aestronglyMeasurable_shift (u j) (k - l) (hu j (k - l)) (t • latticeToEuclidean l))

/-- **`Limit.commCoeffW` at the energy weight has measurable velocity fibres at a finitely
supported field.** The weight fibre is measurable by
`CylinderFourier.measurable_sobolevGevreyWeight` through `Limit.symbolB_eq_sobolevGevreyWeight`,
and the shifted weight fibre by `aestronglyMeasurable_shift` applied to the weight itself.

Regime: every `d`, `P`, `t`, `E` supported in `s`, every measurable datum.
Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_commCoeffW_of_support (P : LDParameters d) (t : ℝ)
    (s : Finset (LatticeVec d)) (E : LatticeVec d → Fin d → ℂ)
    (hEsupp : ∀ l ∉ s, ∀ j : Fin d, E l j = 0) (w : MixedCoeffField d d)
    (hw : ∀ k' : LatticeVec d,
      AEStronglyMeasurable (w k') (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k : LatticeVec d) :
    AEStronglyMeasurable (commCoeffW (symbolB P t) t E w k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hBm : ∀ k' : LatticeVec d,
      Measurable fun η : EuclideanSpace ℝ (Fin d) => symbolB P t k' η := by
    intro k'
    have hEq : (fun η : EuclideanSpace ℝ (Fin d) => symbolB P t k' η)
        = fun η : EuclideanSpace ℝ (Fin d) =>
            sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k' η := by
      funext η
      exact symbolB_eq_sobolevGevreyWeight P t k' η
    rw [hEq]
    exact measurable_sobolevGevreyWeight (P.sigma + 1) (lam P t) P.s k'
  have hfun : commCoeffW (symbolB P t) t E w k
      = fun η : EuclideanSpace ℝ (Fin d) => ∑ l ∈ s, ∑ j : Fin d,
          E l j * Nonlinear.dtSymbol t k η j
            * ((symbolB P t k η
                - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ)
            * w (k - l) (η - t • latticeToEuclidean l) := by
    funext η
    exact commCoeffW_eq_finsetSum_of_support (symbolB P t) t s E hEsupp w k η
  rw [hfun]
  refine aestronglyMeasurable_finsetSum_fun s _ fun l _ => ?_
  refine aestronglyMeasurable_finsetSum_fun Finset.univ _ fun j _ => ?_
  have hdt : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => Nonlinear.dtSymbol t k η j)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (measurable_dtSymbol_fibre t k j).aestronglyMeasurable
  have hBout : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => symbolB P t k η)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := (hBm k).aestronglyMeasurable
  have hBin : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) =>
        symbolB P t (k - l) (η - t • latticeToEuclidean l))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    ((hBm (k - l)).aestronglyMeasurable).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean l))
  have hdiff : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) =>
        ((symbolB P t k η
          - symbolB P t (k - l) (η - t • latticeToEuclidean l) : ℝ) : ℂ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable (hBout.sub hBin)
  exact (((aestronglyMeasurable_const.mul hdt).mul hdiff)).mul
    (aestronglyMeasurable_shift w (k - l) (hw (k - l)) (t • latticeToEuclidean l))

/-- **`Limit.shearPairingIntegrand` has measurable velocity fibres** whenever its datum does.
No support hypothesis: the integrand is a *single* `(k, ℓ)`-term, so no lattice series appears.

Regime: every `d`, `t`, `E`, every measurable datum, every `k`, `ℓ`.
Faithfulness: exact (helper; no source label). -/
theorem aestronglyMeasurable_shearPairingIntegrand (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d)
    (hg : ∀ k' : LatticeVec d,
      AEStronglyMeasurable (g k') (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (k l : LatticeVec d) :
    AEStronglyMeasurable (shearPairingIntegrand t E g k l)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  have hfun : shearPairingIntegrand t E g k l
      = fun η : EuclideanSpace ℝ (Fin d) =>
          (starRingEnd ℂ) (g k η)
            * ∑ j : Fin d, E l j * Nonlinear.dtSymbol t k η j
                * g (k - l) (η - t • latticeToEuclidean l) := by
    funext η
    exact shearPairingIntegrand_apply t E g k l η
  rw [hfun]
  refine (Complex.continuous_conj.comp_aestronglyMeasurable (hg k)).mul ?_
  refine aestronglyMeasurable_finsetSum_fun Finset.univ _ fun j _ => ?_
  have hdt : AEStronglyMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => Nonlinear.dtSymbol t k η j)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (measurable_dtSymbol_fibre t k j).aestronglyMeasurable
  exact (aestronglyMeasurable_const.mul hdt).mul
    (aestronglyMeasurable_shift g (k - l) (hg (k - l)) (t • latticeToEuclidean l))

/-! ## Blueprint item E2 — the Gevrey envelope of a `shearMulCoeff` -/

/-- **Blueprint item E2 — the shear of a finitely supported field against a Gevrey-bounded datum,
at a bounded outer multiplier, is Gevrey-bounded at the same radius and exponent:**

    e^{λ⟨k,η⟩^{s}}‖(E·μ·y)(k,η)‖ ≤ Σ^{gev}_ε(λ,s,T)·M·K·G .

`Limit.gevBound_shearDot_of_support`'s proof with one extra bounded factor: the finite-mode-support
rewriting, the triangle inequality, and `Limit.gevBound_shear_shift` on each summand. The
multiplier is at the **outer** frequency, so it never meets the shift and contributes exactly its
bound `K`.

Interval and regime: `0 ≤ s ≤ 1` and `0 ≤ lam` (forced by `Limit.gevBound_shear_shift`),
`|t| ≤ T`, `0 ≤ M`, `0 ≤ K`, every `ε > 0`.

Faithfulness: exact (helper; no source label). -/
theorem gevBound_shearMulCoeff_of_support {ε lam s G M K t T : ℝ} (hε : 0 < ε) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hlam : 0 ≤ lam) (hM0 : 0 ≤ M) (hK0 : 0 ≤ K) (htT : |t| ≤ T)
    (E : LatticeVec d → Fin d → ℂ)
    (hEsupp : ∀ l ∉ regModes (d := d) hε, ∀ j : Fin d, E l j = 0)
    (hM : ∀ (l : LatticeVec d) (j : Fin d), ‖E l j‖ ≤ M)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ)
    (hμ : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d), ‖μ k η j‖ ≤ K)
    {y : MixedCoeffField d d} (hy : GevBound lam s G y) :
    GevBound lam s (shearEnvGevConst d hε lam s T * (M * (K * G)))
      (shearMulCoeff t E μ y) := by
  classical
  intro k η
  have hw0 : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s) := (Real.exp_pos _).le
  have hG0 : (0 : ℝ) ≤ G := hy.nonneg
  rw [shearMulCoeff_eq_finsetSum_of_support t (regModes (d := d) hε) E hEsupp μ y k η]
  have hstep1 : Real.exp (lam * mixedBracket k η ^ s)
        * ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          Real.exp (lam * mixedBracket k η ^ s)
            * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ := by
    have hnorm : ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
          E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
        ≤ ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ :=
      le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun l _ => norm_sum_le _ _)
    calc Real.exp (lam * mixedBracket k η ^ s)
          * ‖∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
              E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
        ≤ Real.exp (lam * mixedBracket k η ^ s)
            * ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
                ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ :=
          mul_le_mul_of_nonneg_left hnorm hw0
      _ = ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
            Real.exp (lam * mixedBracket k η ^ s)
              * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum]
  refine le_trans hstep1 ?_
  have hterm : ∀ l ∈ regModes (d := d) hε, ∀ j : Fin d,
      Real.exp (lam * mixedBracket k η ^ s)
          * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
        ≤ M * (K * (Real.exp (lam * gevShiftConst d hε s T) * G)) := by
    intro l hl j
    have hshift := gevBound_shear_shift hε hs0 hs1 hlam htT hy hl k η
    have hnorm : Real.exp (lam * mixedBracket k η ^ s)
          * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
        = ‖E l j‖ * (‖μ k η j‖ * (Real.exp (lam * mixedBracket k η ^ s)
            * ‖y (k - l) (η - t • latticeToEuclidean l)‖)) := by
      rw [norm_mul, norm_mul]; ring
    rw [hnorm]
    have hshift0 : (0 : ℝ) ≤ Real.exp (lam * mixedBracket k η ^ s)
        * ‖y (k - l) (η - t • latticeToEuclidean l)‖ :=
      mul_nonneg hw0 (norm_nonneg _)
    have hinner : ‖μ k η j‖ * (Real.exp (lam * mixedBracket k η ^ s)
          * ‖y (k - l) (η - t • latticeToEuclidean l)‖)
        ≤ K * (Real.exp (lam * gevShiftConst d hε s T) * G) :=
      mul_le_mul (hμ k η j) hshift hshift0 hK0
    have hinner0 : (0 : ℝ) ≤ ‖μ k η j‖ * (Real.exp (lam * mixedBracket k η ^ s)
        * ‖y (k - l) (η - t • latticeToEuclidean l)‖) :=
      mul_nonneg (norm_nonneg _) hshift0
    exact mul_le_mul (hM l j) hinner hinner0 hM0
  have hstep2 : ∑ l ∈ regModes (d := d) hε, ∑ j : Fin d,
        Real.exp (lam * mixedBracket k η ^ s)
          * ‖E l j * μ k η j * y (k - l) (η - t • latticeToEuclidean l)‖
      ≤ ∑ _l ∈ regModes (d := d) hε, ∑ _j : Fin d,
          M * (K * (Real.exp (lam * gevShiftConst d hε s T) * G)) :=
    Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun j _ => hterm l hl j
  refine le_trans hstep2 ?_
  have hkey : ∑ _l ∈ regModes (d := d) hε, ∑ _j : Fin d,
        M * (K * (Real.exp (lam * gevShiftConst d hε s T) * G))
      = shearEnvGevConst d hε lam s T * (M * (K * G)) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      shearEnvGevConst]
    ring
  rw [hkey]

end

end Limit

end LandauDamping
