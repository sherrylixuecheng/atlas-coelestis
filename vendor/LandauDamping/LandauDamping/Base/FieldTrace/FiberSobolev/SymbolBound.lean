import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.Plancherel

/-!
# The `S1` symbol bound and `S_ε a k ∈ L¹ ∩ L²` -- P00A `M008.a`

The first step of `M008`: the regularized fibre `S_ε a k : E → ℂ`,
`S_ε a k η = ŝ_ε(k,η)·a k η`, is `L¹ ∩ L²`, with the `L²` norm carrying the Gaussian
lattice factor

    ‖S_ε a k‖_{L²}  ≤  e^{-ε²(1+|k|²)} · ‖a k‖_{L²}.

That lattice factor is the whole point: it is what will eventually beat the polynomial growth
of the `-i k` field prefactor and make the field series summable.

## The `D3` factorization is the mechanism

Everything here follows from splitting the bracket:

    ŝ_ε(k,η) = e^{-ε²⟨k,η⟩²} = e^{-ε²(1+|k|²)} · e^{-ε²‖η‖²},

which is `sepsSymbol_factor`, and which is just `mixedBracket_sq` plus `Real.exp_add`. The
first factor is a constant in `η` -- it comes out of every integral and *is* the `S1` bound.
The second is a genuine Gaussian in `η`, which is what puts the fibre in `L¹`
(Gaussian × `L²` ⊆ `L¹` by Cauchy-Schwarz) rather than merely `L²`.

`mixedBracket_sq` itself is a **base citation** (`CylinderFourier.mixedBracket_sq`), not a
port: the base states it as `⟨k,η⟩² = 1 + latticeNorm k ² + ‖η‖²`.

## The velocity-frequency re-typing, and where it bites

The source states all of `M008` on the **sup-normed** `PDEGeometry.X n`, using
`MixedFrequencyWeights.etaFreqSq η = ∑ᵢ ηᵢ²` and `latticeFreqSq k = ∑ᵢ kᵢ²`. Stage 4
committed this repo to `EuclideanSpace ℝ (Fin n)` for the velocity frequency, so:

* `etaFreqSq η` becomes `‖η‖ ^ 2`, the *Euclidean* norm squared -- the same real number, and
  `Base/FieldTrace/Defs.lean` records that the base deliberately has no `etaFreqSq`;
* `latticeFreqSq k` becomes `latticeNorm k ^ 2`, **not `‖k‖ ^ 2`** -- the staging plan's
  standing norm trap, since a bare `‖k‖` on `Fin d → ℤ` would be Mathlib's `Pi` sup norm;
* `etaFreqSq_nonneg η` becomes `sq_nonneg ‖η‖`.

**The re-typing does *not* remove the need for the `M007.g` bridge, and it is worth saying why
the opposite guess is tempting.** The fibre `η ↦ Ĵ_ε h_k(η)` is on `E` here, where the source
has it on `X n`, so one might expect the chain to use `S3RegE` and `norm_le_CqCore_sobolev`
directly and leave `M007.g` off the critical path. **It does not work out that way.**
`M008.b`'s coordinate-product factorization of the Gaussian kernel is built on `volume_pi` and
`Integrable.fintype_prod`, which need the *literal* `Pi` structure of `X d = Fin d → ℝ`;
`EuclideanSpace`'s volume is defined *through* the re-norming, so that route would mean
re-deriving the product rule against `EuclideanSpace` projections. The cheaper and adopted
route is the reverse: **do the derivative work on `X d` for the pulled-back kernel and transfer
with `M007.g`**, whose `S3RegE_of_S3RegX` at `g := fibre ∘ xToEuclidean` yields exactly
`S3RegE q fibre`. So the bridge is load-bearing after all.

`integrable_gaussian_normSq` below is the one place this module pays the `E`-side price, and it
pays it by transferring *to* `Fin n → ℝ` -- the same move, in the same direction.

`normSq_eq_sum` is the one new helper the re-typing needs: it re-exposes
`‖η‖² = ∑ᵢ ηᵢ²` so that the Gaussian factors coordinatewise, which the source got for free
from `etaFreqSq`'s definition.

## The data-hypothesis bundle (source `OQ-M008-1`), carried forward verbatim

`MixedCoeffL2 a` carries **no measurability** -- it is finiteness of an `ℝ≥0∞` functional that
is total by design. But the convolution and integrability work needs the fibre `a k` to be a
genuine `L²` *function*, so every `M008` theorem touching a single fibre takes

    (a : MixedCoeffField d n)
    (hmeas : ∀ k, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a)

in that order. This is a **recorded regularity hypothesis, not a weakening**: any genuine
`h ∈ L²` has a measurable representative, and the coefficient field that downstream actually
supplies -- `coeffFieldOf F`, an `Lp` representative -- is measurable outright. Downstream
nodes must reuse this exact spelling, which is why it is a docstring section in the source and
is one here.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 1364-1561 (milestone
`M008.a`) at TestProject tag `phase4-reference` (`d806e17`). Statements verbatim modulo the
re-typing above; `mixedBracket_sq` is dropped in favour of the base's.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open scoped BigOperators ENNReal NNReal

namespace FieldTrace

variable {d n : ℕ}

/-! ## The re-typing helper -/

/-- `‖η‖² = ∑ᵢ ηᵢ²` on `EuclideanSpace`. The source read this off `etaFreqSq`'s definition;
under the Stage-4 re-typing it needs stating, and it is what lets the `η`-Gaussian factor
coordinatewise. -/
theorem normSq_eq_sum (η : EuclideanSpace ℝ (Fin n)) : ‖η‖ ^ 2 = ∑ i, (η i) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])

/-! ## `M008.a` -- the `D3` factorization and the pointwise `S1` bound -/

/-- **`M008.a` (i) / `D3`.** Bracket factorization of the Gaussian symbol:

    ŝ_ε(k,η) = e^{-ε²(1+|k|²)} · e^{-ε²‖η‖²}.

`mixedBracket_sq` (base) plus `Real.exp_add`. **This is the mechanism of the whole
milestone**: the first factor is constant in `η` and becomes the `S1` bound; the second is a
Gaussian in `η` and is what upgrades `L²` to `L¹`. -/
theorem sepsSymbol_factor (ε : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)) :
    sepsSymbol ε k η
      = Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) := by
  rw [sepsSymbol_def, mixedBracket_sq, ← Real.exp_add]
  congr 1; ring

/-- **`M008.a` (pointwise `S1`).** Dropping the `η`-Gaussian, which is `≤ 1`:

    ‖S_ε a k η‖ ≤ e^{-ε²(1+|k|²)} · ‖a k η‖. -/
theorem norm_Seps_le (ε : ℝ) (a : MixedCoeffField d n) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin n)) :
    ‖Seps ε a k η‖ ≤ Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * ‖a k η‖ := by
  rw [Seps_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sepsSymbol_nonneg ε k η)]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [sepsSymbol_factor]
  have hη1 : Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff, neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (sq_nonneg ε) (sq_nonneg ‖η‖))
  calc Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * Real.exp (-(ε ^ 2) * ‖η‖ ^ 2)
      ≤ Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * 1 :=
        mul_le_mul_of_nonneg_left hη1 (Real.exp_nonneg _)
    _ = Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) := mul_one _

/-! ## The bridge to `M006`, and fibre `L²`-membership -/

/-- **`M008.a` (fibre `L²` representation).** `eLpNorm (a k) 2` is the `½`-power of the fibre
square that `M006`'s `fiber_L2_le` is stated on. **The join between the two milestones**:
`M006` works with `ℝ≥0∞` lintegrals, `M008` with `eLpNorm`, and this is the only place the two
spellings meet. -/
theorem eLpNorm_fiber_eq (a : MixedCoeffField d n) (k : LatticeVec d)
    (hak : AEStronglyMeasurable (a k) volume) :
    eLpNorm (a k) 2 volume
      = (∫⁻ η, mixedCoeffSquareIntegrand a k η) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top hak,
      ENNReal.toReal_ofNat]
  have hint : (∫⁻ η, ‖a k η‖ₑ ^ (2 : ℝ) ∂volume)
      = ∫⁻ η, mixedCoeffSquareIntegrand a k η := by
    refine lintegral_congr (fun η => ?_)
    rw [ENNReal.rpow_two]
    rfl
  rw [hint]

/-- **`M008.a` (fibre `L²`).** `a k ∈ L²` from `MixedCoeffL2 a` plus fibre measurability: the
fibre square is `≤` the finite total, by `M006`'s unconditional `mixedCoeffFiberSquare_le`.

**This is where the `hmeas` half of the bundle is spent** -- `MixedCoeffL2` alone cannot give
this, because it says nothing about measurability. -/
theorem memLp_fiber (a : MixedCoeffField d n) (ha : MixedCoeffL2 a)
    (k : LatticeVec d) (hak : AEStronglyMeasurable (a k) volume) :
    MemLp (a k) 2 volume := by
  refine (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ?_
  rw [eLpNorm_fiber_eq a k hak]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (lt_of_le_of_lt (mixedCoeffFiberSquare_le a k)
      (show mixedCoeffSquare a < ⊤ from ha)).ne

/-! ## The `η`-Gaussian -/

/-- **`M008.a` (Gaussian integrability).** For `c > 0` the multivariate Gaussian
`η ↦ e^{-c‖η‖²}` is integrable on `EuclideanSpace ℝ (Fin n)`.

Proved by transferring to `Fin n → ℝ` along the measure-preserving re-norming and factoring
into 1-D Gaussians. **The transfer is what the re-typing costs here**: on the source's `X n`
the product structure was immediate from `etaFreqSq`'s definition together with `volume_pi`,
whereas `EuclideanSpace`'s volume is defined *through* that re-norming. -/
theorem integrable_gaussian_normSq {c : ℝ} (hc : 0 < c) :
    Integrable (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-c * ‖η‖ ^ 2)) volume := by
  have hemb : MeasurableEmbedding
      (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
  have hpi : Integrable (fun x : Fin n → ℝ => Real.exp (-c * ∑ i, (x i) ^ 2)) volume := by
    have hfac : (fun x : Fin n → ℝ => Real.exp (-c * ∑ i, (x i) ^ 2))
        = fun x : Fin n → ℝ => ∏ i, Real.exp (-c * (x i) ^ 2) := by
      funext x
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hfac, volume_pi]
    exact Integrable.fintype_prod (f := fun (_ : Fin n) (v : ℝ) => Real.exp (-c * v ^ 2))
      (μ := fun _ => volume) (fun _ => integrable_exp_neg_mul_sq hc)
  rw [← (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb hemb] at hpi
  refine hpi.congr (Filter.Eventually.of_forall (fun η => ?_))
  simp only [Function.comp_apply]
  rw [normSq_eq_sum]

/-- **`M008.a` (Gaussian `∈ L²`).** The `ℂ`-lift of the `η`-Gaussian `e^{-ε²‖η‖²}` is `L²`: its
squared modulus is the Gaussian at rate `2ε² > 0`. -/
theorem memLp_gaussianC {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun η : EuclideanSpace ℝ (Fin n) => (Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) : ℂ)) 2 volume := by
  have hcontR : Continuous (fun η : EuclideanSpace ℝ (Fin n) => Real.exp (-(ε ^ 2) * ‖η‖ ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))
  have hcont : Continuous
      (fun η : EuclideanSpace ℝ (Fin n) => (Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) : ℂ)) :=
    Complex.continuous_ofReal.comp hcontR
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  refine (integrable_gaussian_normSq (show (0 : ℝ) < 2 * ε ^ 2 by positivity)).congr ?_
  filter_upwards with η
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _),
      show -(2 * ε ^ 2) * ‖η‖ ^ 2
        = (-(ε ^ 2) * ‖η‖ ^ 2) + (-(ε ^ 2) * ‖η‖ ^ 2) by ring, Real.exp_add]
  ring

/-! ## The four `M008.a` deliverables -/

private theorem aestronglyMeasurable_Seps_fiber (ε : ℝ) (a : MixedCoeffField d n)
    (k : LatticeVec d) (hak : AEStronglyMeasurable (a k) volume) :
    AEStronglyMeasurable (Seps ε a k) volume := by
  have hcontS : Continuous (fun η : EuclideanSpace ℝ (Fin n) => (sepsSymbol ε k η : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_
    unfold sepsSymbol
    exact Real.continuous_exp.comp
      (continuous_const.mul ((continuous_mixedBracket k).pow 2))
  have hrw : (Seps ε a k) = fun η => (sepsSymbol ε k η : ℂ) * a k η := by
    funext η; rw [Seps_apply]
  rw [hrw]
  exact hcontS.aestronglyMeasurable.mul hak

/-- **`M008.a` (fibre measurability).** `S_ε a k` is a.e.-strongly measurable, from fibre
measurability of `a k` and continuity of the symbol -- the latter a base citation
(`continuous_mixedBracket`). -/
theorem aestronglyMeasurable_Seps (ε : ℝ) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume) (k : LatticeVec d) :
    AEStronglyMeasurable (Seps ε a k) volume :=
  aestronglyMeasurable_Seps_fiber ε a k (hmeas k)

/-- **`M008.a` (ii).** `S_ε a k ∈ L²`, from the pointwise `S1` bound and `a k ∈ L²`. -/
theorem Seps_memLp (ε : ℝ) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (k : LatticeVec d) :
    MemLp (Seps ε a k) 2 volume :=
  MemLp.of_le_mul (memLp_fiber a ha k (hmeas k)) (aestronglyMeasurable_Seps ε a hmeas k)
    (Filter.Eventually.of_forall (fun η => norm_Seps_le ε a k η))

/-- **`M008.a` (iii).** `S_ε a k ∈ L¹`: Gaussian × `L²` ⊆ `L¹` by Cauchy-Schwarz, after the
`k`-constant factor of the `D3` split is pulled out.

**`0 < ε` is needed here and nowhere else in the milestone** -- it is what makes the
`η`-Gaussian a genuine decaying Gaussian rather than the constant `1`, and at `ε = 0` the
fibre is `a k`, which is `L²` but need not be `L¹`. -/
theorem Seps_integrable {ε : ℝ} (hε : 0 < ε) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (k : LatticeVec d) :
    Integrable (Seps ε a k) volume := by
  have hak : MemLp (a k) 2 volume := memLp_fiber a ha k (hmeas k)
  have hg : MemLp
      (fun η : EuclideanSpace ℝ (Fin n) => (Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) : ℂ)) 2 volume :=
    memLp_gaussianC hε
  haveI : ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
    ⟨by rw [inv_one]; exact ENNReal.inv_two_add_inv_two⟩
  have hprod : Integrable
      (fun η : EuclideanSpace ℝ (Fin n) =>
        (Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) : ℂ) * a k η) volume :=
    memLp_one_iff_integrable.mp (hg.fun_mul hak)
  have hScaled : Integrable
      (fun η : EuclideanSpace ℝ (Fin n) =>
        (Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) : ℂ)
          * ((Real.exp (-(ε ^ 2) * ‖η‖ ^ 2) : ℂ) * a k η)) volume :=
    hprod.const_mul _
  refine hScaled.congr ?_
  filter_upwards with η
  rw [Seps_apply, sepsSymbol_factor, Complex.ofReal_mul, mul_assoc]

/-- **`M008.a` (iv) -- the `S1` `L²` bound.**

    ‖S_ε a k‖_{L²} ≤ ofReal e^{-ε²(1+|k|²)} · ‖a k‖_{L²}.

For measurable fibers, integrate the pointwise bound. For other fibers the right-hand side
is infinite, since the exponential factor is strictly positive. -/
theorem Seps_eLpNorm_le (ε : ℝ) (a : MixedCoeffField d n) (k : LatticeVec d) :
    eLpNorm (Seps ε a k) 2 volume
      ≤ ENNReal.ofReal (Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)))
          * eLpNorm (a k) 2 volume := by
  by_cases hak : AEStronglyMeasurable (a k) volume
  · exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (aestronglyMeasurable_Seps_fiber ε a k hak)
      (Filter.Eventually.of_forall (fun η => norm_Seps_le ε a k η)) 2
  · rw [eLpNorm_of_not_aestronglyMeasurable hak, ENNReal.mul_top
        (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _)))]
    exact le_top

/-- **`M008.a` (iv), real form.** The same bound in `ℝ`, which is the shape the lattice
summation of `M008.f`/`M010` consumes. Needs the bundle, because `toReal` is only monotone
below `⊤`. -/
theorem Seps_eLpNorm_toReal_le (ε : ℝ) (a : MixedCoeffField d n)
    (hmeas : ∀ k : LatticeVec d, AEStronglyMeasurable (a k) volume)
    (ha : MixedCoeffL2 a) (k : LatticeVec d) :
    (eLpNorm (Seps ε a k) 2 volume).toReal
      ≤ Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)) * (eLpNorm (a k) 2 volume).toReal := by
  have hak := memLp_fiber a ha k (hmeas k)
  have hfin : ENNReal.ofReal (Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)))
      * eLpNorm (a k) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hak.eLpNorm_ne_top
  calc (eLpNorm (Seps ε a k) 2 volume).toReal
      ≤ (ENNReal.ofReal (Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2)))
          * eLpNorm (a k) 2 volume).toReal :=
        ENNReal.toReal_mono hfin (Seps_eLpNorm_le ε a k)
    _ = Real.exp (-(ε ^ 2) * (1 + latticeNorm k ^ 2))
          * (eLpNorm (a k) 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]

end FieldTrace
