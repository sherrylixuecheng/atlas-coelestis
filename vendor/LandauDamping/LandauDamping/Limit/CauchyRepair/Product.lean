import LandauDamping.Limit.CauchyRepair.NormBridge
import LandauDamping.Limit.CauchyRepair.MixedNorm
import LandauDamping.Limit.CauchyRepair.Symbol
import LandauDamping.Limit.CauchyRepair.Shear

/-!
# P15a Layer F — the repaired product estimate (`lem:P15a-product`)

The estimate the source calls a symmetric Moser/tame product bound, restated as the
**anisotropic** bound its own argument actually needs, and proved.

## What is being repaired, and why

`IntakeTex/P15a_cauchy_repair_pedantic.tex` states `lem:P15a-product` in the joint norm
`H^{q_0}_{z,v}`, one factor of which is the free-transport pullback field `𝓕[h](t)`. Planner
finding **M3** records that this is not merely lossy but ill-posed: the pullback of a nonzero torus
field is **not** square-integrable over `𝕋^d × ℝ^d`, so `‖𝓕[h](t)‖_{H^{q_0}_{z,v}} = ∞` for every
nonzero field and the source's right-hand side reads `‖g‖_{L^∞}·∞`. The Peetre/Moser proof, which
needs both factors in the same `L²`-based space, does not apply.

The conclusion the repair plan draws from the lemma is nevertheless correct, and unconditionally so
— no hypothesis on `γ_W` beyond the standing `γ_W ≥ 1`, in every dimension, Coulomb at `d = 3`
included. It follows from the **anisotropic** split: Hölder in `z` at fixed `v`, then `L²` in `v`.
On the coefficient carrier that is

    ⟨k,η⟩^{q_0}·|(Φ·g)^(k,η)|
      ≲ 2^{q_0} Σ_ℓ (Σ_j|Ê(ℓ)_j|)·⟨k−ℓ, η−tℓ⟩^{q_0}|ĝ(k−ℓ, η−tℓ)|      (data side, ℓ¹ weight)
        + 2^{q_0} Σ_ℓ (√2⟨t⟩⟨ℓ⟩)^{q_0}(Σ_j|Ê(ℓ)_j|)·|ĝ(k−ℓ, η−tℓ)|    (field side, ℓ² weight)

— the two pieces closed by *different* engines: the landed `ℓ¹`-weighted sheared Minkowski bound
`Nonlinear.ennMixedL2_enorm_shearConv_le` on the first, and its dual
`ennMixedL2_shearConv_l2_le` (whose output is the `ℓ¹_kL²_η` mixed norm `l1L2Norm`) on the second.

## Why the whole argument lives in `ℝ≥0∞` and descends exactly once

`sobolevNormQ` is a `toReal` and takes the junk value `0` on the infinite branch, so every
intermediate step is run on the `ennMixedL2` carrier, where there are no junk branches, no
summability side conditions and `⊤` is a legal value. The single descent to `ℝ` is
`sobolevNormQ_le_of_ennMixedL2_le` at the very end. See `CauchyRepair/NormBridge.lean`'s module
docstring for the dictionary.

The constant `2^{q_0}` of the Peetre split is folded into each lattice weight rather than carried
outside, so that no `ennMixedL2` homogeneity lemma is needed.

## Interval and regime

Every real `t` (the sign hypothesis `ht` is carried for interface fidelity with the blueprint's
displayed signature and with `commCoeff_sobolevNormQ_le`; the estimate itself needs no sign, since
`jbr t = ⟨t⟩` is even), every `d ≥ 1`, every low Sobolev order `q_0` admissible for `P`
(`q0Admissible`, i.e. `d < q_0 < σ+1`), every lattice field coefficient family `E` with the two
stated summabilities, and every coefficient field `g` with a.e.-strongly-measurable velocity
fibres and finite weighted coefficient square.

## Source

`IntakeTex/P15a_cauchy_repair_pedantic.tex`: `lem:P15a-product` / `eq:P15a-product` (item 23) and
`rem:P15a-vbeta-Jeps` (item 24), as repaired under blueprint gate **GATE-A(i)**
(`_formalization/p15a_cauchy_repair.blueprint.md`, items 23–24). Register entry
`MATH-P15a-aniso-Hq0`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The Peetre constant -/

/-- **The Peetre-split constant `2^{q_0}`** of `eq:P15a-product`.

It is exactly the constant of `mixedBracket_rpow_sub_one_shear_le` at `q = q_0 + 1`: splitting
`⟨k,η⟩^{q_0}` across the shear costs `2^{q_0}` and nothing else. `Real.rpow`, so it is meaningful
for every real `q_0`.

Regime: every real `q_0`. Faithfulness: exact (the source's own constant; the source leaves it
implicit in `≲`, and this development names every constant). -/
def peetreConst (q0 : ℝ) : ℝ := 2 ^ q0

theorem peetreConst_pos (q0 : ℝ) : 0 < peetreConst q0 :=
  Real.rpow_pos_of_pos (by norm_num) q0

theorem peetreConst_nonneg (q0 : ℝ) : 0 ≤ peetreConst q0 := (peetreConst_pos q0).le

/-! ## The weighted field, and finiteness of its `ℓ¹_kL²_η` norm -/

/-- **The Sobolev-weighted coefficient field** `Ψ(k,η) = ⟨k,η⟩^{q_0}·ĝ(k,η)`.

This is the object that makes the data-side piece of the Peetre split an *unweighted* sheared
`ℓ¹`-convolution: the shifted weight `⟨k−ℓ, η−tℓ⟩^{q_0}` is not a constant in `ℓ`, but attached to
the shifted argument of `g` it **is** `Ψ` at the shifted argument, which is exactly the shape
`Nonlinear.ennMixedL2_enorm_shearConv_le` consumes.

**Name.** The weight is named in the identifier deliberately. A bare `weightedField` collides with
the landed `LandauDamping.Background.weightedField`
(`Gevrey/Background/Estimate/Pairing.lean:46`), which is a *different* weight (the Gevrey
`sobolevGevreyWeight σ lam s`) on a different carrier (`CoeffIndex d d → ℂ`); the fidelity index
keys on bare declaration names, so the two would be an unallowlisted duplicate. Note also that
`CauchyRepair/Cancellation.lean`'s `sobolevMulCoeff` is the same function written with
`mixedBracket _ _ ^ q` in place of `sobolevWeight q _ _`; the two files do not import each other
and neither is stated in terms of the other. -/
def sobolevWeightedField (q0 : ℝ) (g : MixedCoeffField d d) : MixedCoeffField d d :=
  fun k η => ((sobolevWeight q0 k η : ℝ) : ℂ) * g k η

theorem sobolevWeightedField_apply (q0 : ℝ) (g : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevWeightedField q0 g k η = ((sobolevWeight q0 k η : ℝ) : ℂ) * g k η := rfl

/-- The `ℝ≥0∞`-norm of the weighted field is the weight times the norm — the weight is positive,
so no absolute value is lost. -/
theorem enorm_sobolevWeightedField (q0 : ℝ) (g : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ‖sobolevWeightedField q0 g k η‖ₑ = ENNReal.ofReal (sobolevWeight q0 k η) * ‖g k η‖ₑ := by
  rw [sobolevWeightedField_apply, enorm_mul,
    Nonlinear.enorm_ofReal_of_nonneg (sobolevWeight_pos q0 k η).le]

/-- **A field with finite weighted coefficient square has finite `ℓ¹_kL²_η` norm**, above the
critical order `d/2`.

This is the finiteness companion to `l1L2Norm_le_sobolevNormQ` (blueprint item 18): that item
bounds `(l1L2Norm a).toReal`, which is vacuous on the branch `l1L2Norm a = ⊤`, and the product
estimate below genuinely needs the branch excluded — its right-hand side carries
`(l1L2Norm g).toReal`, so without finiteness the bound could be satisfied by a collapsed
right-hand side. Landing it here rather than assuming `l1L2Norm g ≠ ⊤` keeps
`shearDot_sobolevNormQ_le` with **one** finiteness hypothesis, the standing
`weightedCoeffSq … ≠ ⊤` every `Limit/` statement already carries.

Route, entirely in `ℝ≥0∞` (no `toReal`, no real summability): the discrete Cauchy–Schwarz
`ennL2_tsum_mul_le` applied to the split
`‖a(k,·)‖_{L²} = ⟨k⟩^{-p}·(⟨k⟩^{p}‖a(k,·)‖_{L²})`. The first factor's `ℓ²` norm is finite by
`summable_latticeBracket_rpow_neg` (this is where `d/2 < p` enters, and it is the only place); the
second factor's `ℓ²` norm is finite because its square is dominated termwise by the summands of
`weightedCoeffSq (sobolevWeight p) a`, via `⟨k⟩ ≤ ⟨k,η⟩`.

Regime: every `d`, every real `p` with `d/2 < p`, every coefficient field. Faithfulness: exact
(new; no source label — a companion to blueprint item 18, and a promotion candidate beside it in
`CauchyRepair/MixedNorm.lean`, register entry `PROM-P15a-shear`). -/
theorem l1L2Norm_ne_top_of_weightedCoeffSq_ne_top {p : ℝ} (hp : (d : ℝ) / 2 < p)
    (a : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight p) (mixedCoeffUncurry a) ≠ ⊤)
    (ha : ∀ k, AEStronglyMeasurable (a k) volume) :
    l1L2Norm a ≠ ⊤ := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 := by positivity
  have hp0 : (0 : ℝ) < p := lt_of_le_of_lt hd0 hp
  have hb : ∀ k : LatticeVec d, (0 : ℝ) < latticeBracket k := fun k => mixedBracket_pos k 0
  -- the Cauchy–Schwarz split `‖a(k,·)‖ = ⟨k⟩^{-p}·(⟨k⟩^{p}‖a(k,·)‖)`
  have hsplit : ∀ k : LatticeVec d,
      ENNReal.ofReal (latticeBracket k ^ (-p))
          * (ENNReal.ofReal (latticeBracket k ^ p)
              * eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
        = eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hb k).le _),
      ← Real.rpow_add (hb k), neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one, one_mul]
  have hCS := ennL2_tsum_mul_le
    (fun k : LatticeVec d => ENNReal.ofReal (latticeBracket k ^ (-p)))
    (fun k : LatticeVec d => ENNReal.ofReal (latticeBracket k ^ p)
      * eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
  rw [tsum_congr hsplit] at hCS
  -- the first factor: finite because `∑_k ⟨k⟩^{-2p} < ∞` above the critical order
  have husq : ∀ k : LatticeVec d,
      ENNReal.ofReal (latticeBracket k ^ (-p)) ^ 2
        = ENNReal.ofReal (latticeBracket k ^ (-(2 * p))) := by
    intro k
    have h1 : (latticeBracket (d := d) k ^ (-p)) ^ (2 : ℕ)
        = latticeBracket (d := d) k ^ (-(2 * p)) := by
      rw [← Real.rpow_natCast (latticeBracket (d := d) k ^ (-p)) 2,
        ← Real.rpow_mul (hb k).le]
      norm_num
      ring_nf
    rw [← ENNReal.ofReal_pow (Real.rpow_nonneg (hb k).le _), h1]
  have hutop : ennL2 (fun k : LatticeVec d => ENNReal.ofReal (latticeBracket k ^ (-p))) ≠ ⊤ := by
    have hsum : (∑' k : LatticeVec d, ENNReal.ofReal (latticeBracket k ^ (-p)) ^ 2)
        = ENNReal.ofReal (∑' k : LatticeVec d, latticeBracket k ^ (-(2 * p))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => Real.rpow_nonneg (hb k).le _)
        (summable_latticeBracket_rpow_neg (d := d) hp)]
      exact tsum_congr husq
    rw [ennL2, hsum]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  -- the second factor: its square is termwise below the summands of `weightedCoeffSq`
  have hlbm : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      latticeBracket k ≤ mixedBracket k η := by
    intro k η
    rw [latticeBracket_eq_sqrt]
    simp only [mixedBracket]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖η‖])
  have hwterm : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ENNReal.ofReal (latticeBracket k ^ p) ^ 2
        ≤ ENNReal.ofReal (sobolevWeight p k η) ^ 2 := by
    intro k η
    refine pow_le_pow_left' (ENNReal.ofReal_le_ofReal ?_) 2
    rw [sobolevWeight_apply]
    exact Real.rpow_le_rpow (hb k).le (hlbm k η) hp0.le
  have hvterm : ∀ k : LatticeVec d,
      (ENNReal.ofReal (latticeBracket k ^ p)
          * eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ^ 2
        ≤ ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevWeight p k η) ^ 2 * ‖a k η‖ₑ ^ 2 := by
    intro k
    rw [mul_pow, ← ennFiberL2_enorm_eq_eLpNorm a k (ha k), ennFiberL2_sq,
      ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
    exact lintegral_mono fun η => mul_le_mul_left (hwterm k η) _
  have hvtop : ennL2 (fun k : LatticeVec d => ENNReal.ofReal (latticeBracket k ^ p)
      * eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ := by
    have hle : (∑' k : LatticeVec d, (ENNReal.ofReal (latticeBracket k ^ p)
          * eLpNorm (a k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ^ 2)
        ≤ weightedCoeffSq (sobolevWeight p) (mixedCoeffUncurry a) :=
      ENNReal.tsum_le_tsum hvterm
    rw [ennL2]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top hfin hle)
  -- assemble
  rw [l1L2Norm_def]
  exact ne_top_of_le_ne_top (by rw [Ne, ENNReal.mul_eq_top]; tauto) hCS

/-! ## The pointwise majorant -/

/-- **The sheared product is dominated by its `ℓ¹`-weighted convolution majorant**, pointwise in
`(k, η)`:

    |(Φ·g)^(k,η)| ≤ Σ_ℓ (Σ_j |Ê(ℓ)_j|)·|ĝ(k−ℓ, η−t·ℓ)| .

Unconditional in `ℝ≥0∞`: `enorm_tsum_le_tsum_enorm` needs no summability, and `⊤` is a legal
value on the right. The only inequality used is `‖Σ_j Ê(ℓ)_j‖ ≤ Σ_j ‖Ê(ℓ)_j‖`, which is where the
`Fin d`-index of the dot product is discarded — the estimate does not exploit the pairing.

Regime: every real `t` (no sign condition), every `E`, `g`, `k`, `η`, every `d`.
Faithfulness: exact (helper; the source's `∫ Φ̂(ξ−ζ)ĝ(ζ)dζ` majorized in absolute value). -/
theorem enorm_shearDot_scalar_le (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    ‖shearDot t E (fun _ => g) k η‖ₑ
      ≤ ∑' l : LatticeVec d,
          ENNReal.ofReal (∑ j : Fin d, ‖E l j‖)
            * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
  have hrw : shearDot t E (fun _ => g) k η
      = ∑' l : LatticeVec d,
          (∑ j : Fin d, E l j) * g (k - l) (η - t • latticeToEuclidean l) :=
    congrFun (congrFun (shearDot_scalar t E g) k) η
  rw [hrw]
  refine le_trans enorm_tsum_le_tsum_enorm (ENNReal.tsum_le_tsum fun l => ?_)
  rw [enorm_mul]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_le_ofReal (norm_sum_le _ _)

/-- **The Peetre split, performed before the convolution.** The weighted sheared product is
dominated by the sum of two sheared convolutions — one carrying the *weighted* field `Ψ` against an
`ℓ¹` lattice weight, the other carrying the *unweighted* field `g` against the `ℓ²` lattice weight
`(√2⟨t⟩⟨ℓ⟩)^{q_0}`:

    ⟨k,η⟩^{q_0}|(Φ·g)^(k,η)|
      ≤ Σ_ℓ 2^{q_0}(Σ_j|Ê(ℓ)_j|)·|Ψ(k−ℓ, η−tℓ)|
        + Σ_ℓ 2^{q_0}(√2⟨t⟩⟨ℓ⟩)^{q_0}(Σ_j|Ê(ℓ)_j|)·|ĝ(k−ℓ, η−tℓ)| ,   Ψ = ⟨·⟩^{q_0}ĝ .

This is the step the source's own boldface warns must be done **before** convolving in `ℓ`: after
the convolution `⟨k,η⟩^{q_0}` no longer separates into a `t`-factor times a lattice factor. The
split itself is `mixedBracket_rpow_sub_one_shear_le` at `q = q_0 + 1`, whose exponent `q−1` is then
exactly `q_0`; the constant `2^{q_0}` is folded into each lattice weight.

Regime: `1 ≤ q_0`; every real `t` (no sign condition), every `E`, `g`, `k`, `η`, every `d`.
Unconditional in `ℝ≥0∞`. Faithfulness: exact (the source's Peetre step, on the coefficient
carrier). -/
theorem sobolevWeight_mul_enorm_shearDot_le {q0 : ℝ} (hq1 : (1 : ℝ) ≤ q0) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) :
    ENNReal.ofReal (sobolevWeight q0 k η) * ‖shearDot t E (fun _ => g) k η‖ₑ
      ≤ (∑' l : LatticeVec d,
            ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
              * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
        + ∑' l : LatticeVec d,
            ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
                * ∑ j : Fin d, ‖E l j‖)
              * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
  have h2q0 : (0 : ℝ) ≤ 2 ^ q0 := Real.rpow_nonneg (by norm_num) q0
  have hc0 : ∀ l : LatticeVec d, (0 : ℝ) ≤ ∑ j : Fin d, ‖E l j‖ :=
    fun l => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hlb0 : ∀ l : LatticeVec d, (0 : ℝ) ≤ latticeBracket l :=
    fun l => (mixedBracket_pos l 0).le
  have hZ0 : ∀ l : LatticeVec d, (0 : ℝ) ≤ Real.sqrt 2 * jbr t * latticeBracket l :=
    fun l => mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le) (hlb0 l)
  -- the Peetre split at `q = q0 + 1`
  have hpeetre : ∀ l : LatticeVec d,
      mixedBracket k η ^ q0
        ≤ 2 ^ q0 * ((Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
            + mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0) := by
    intro l
    have h := mixedBracket_rpow_sub_one_shear_le (d := d) (q0 + 1) (by linarith) t k l η
    rwa [add_sub_cancel_right] at h
  -- the termwise `ℝ≥0∞` inequality, with the constant folded into the two weights
  have hstep : ∀ l : LatticeVec d,
      ENNReal.ofReal (mixedBracket k η ^ q0) * ENNReal.ofReal (∑ j : Fin d, ‖E l j‖)
        ≤ ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
              * ENNReal.ofReal (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0)
            + ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
                * ∑ j : Fin d, ‖E l j‖) := by
    intro l
    have hA : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
      Real.rpow_nonneg (mixedBracket_nonneg k η) q0
    have hB : (0 : ℝ) ≤ mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0 :=
      Real.rpow_nonneg (mixedBracket_nonneg _ _) q0
    have hZq : (0 : ℝ) ≤ (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 :=
      Real.rpow_nonneg (hZ0 l) q0
    rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_mul (mul_nonneg h2q0 (hc0 l)),
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg h2q0 (hc0 l)) hB)
        (mul_nonneg (mul_nonneg h2q0 hZq) (hc0 l))]
    refine ENNReal.ofReal_le_ofReal ?_
    calc mixedBracket k η ^ q0 * ∑ j : Fin d, ‖E l j‖
        ≤ (2 ^ q0 * ((Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
              + mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0))
            * ∑ j : Fin d, ‖E l j‖ :=
          mul_le_mul_of_nonneg_right (hpeetre l) (hc0 l)
      _ = 2 ^ q0 * (∑ j : Fin d, ‖E l j‖)
              * mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0
            + 2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
              * ∑ j : Fin d, ‖E l j‖ := by ring
  calc ENNReal.ofReal (sobolevWeight q0 k η) * ‖shearDot t E (fun _ => g) k η‖ₑ
      ≤ ENNReal.ofReal (mixedBracket k η ^ q0)
          * ∑' l : LatticeVec d, ENNReal.ofReal (∑ j : Fin d, ‖E l j‖)
              * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
        rw [sobolevWeight_apply]
        exact mul_le_mul_right (enorm_shearDot_scalar_le t E g k η) _
    _ = ∑' l : LatticeVec d, ENNReal.ofReal (mixedBracket k η ^ q0)
          * (ENNReal.ofReal (∑ j : Fin d, ‖E l j‖)
              * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ) := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' l : LatticeVec d,
          (ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
              * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ
            + ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
                * ∑ j : Fin d, ‖E l j‖)
              * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ) := by
        refine ENNReal.tsum_le_tsum fun l => ?_
        rw [enorm_sobolevWeightedField, sobolevWeight_apply]
        calc ENNReal.ofReal (mixedBracket k η ^ q0)
                * (ENNReal.ofReal (∑ j : Fin d, ‖E l j‖)
                    * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            = (ENNReal.ofReal (mixedBracket k η ^ q0)
                  * ENNReal.ofReal (∑ j : Fin d, ‖E l j‖))
                * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ := by rw [mul_assoc]
          _ ≤ (ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
                  * ENNReal.ofReal (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0)
                + ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
                    * ∑ j : Fin d, ‖E l j‖))
                * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ :=
              mul_le_mul_left (hstep l) _
          _ = ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
                  * (ENNReal.ofReal (mixedBracket (k - l) (η - t • latticeToEuclidean l) ^ q0)
                      * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
                + ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
                    * ∑ j : Fin d, ‖E l j‖)
                  * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
              rw [add_mul, mul_assoc]
    _ = _ := ENNReal.tsum_add

/-! ## Item 23 — `lem:P15a-product`, repaired -/

set_option linter.unusedVariables false in
/-- **`lem:P15a-product` / `eq:P15a-product`, repaired: the anisotropic product estimate.**

For an admissible low Sobolev order `q_0`, a lattice field coefficient family `E` and a
coefficient field `g`,

    ‖⟨∇⟩^{q_0}(Φ·g)‖_{L²}
      ≤ 2^{q_0}·[ (Σ_ℓ Σ_j|Ê(ℓ)_j|)·‖⟨∇⟩^{q_0}g‖_{L²}
                  + (√2⟨t⟩)^{q_0}·(Σ_ℓ(⟨ℓ⟩^{q_0}Σ_j|Ê(ℓ)_j|)²)^{1/2}·‖g‖_{ℓ¹_kL²_η} ] ,

where `Φ` is the free-transport pullback field with coefficients `E` and `Φ·g` is the sheared
lattice convolution `shearDot t E (fun _ => g)`.

## Route

Peetre (`mixedBracket_rpow_sub_one_shear_le` at `q = q_0+1`, via
`sobolevWeight_mul_enorm_shearDot_le`) splits `⟨k,η⟩^{q_0}` across the shear, **before** the
`ℓ`-sum, into a piece landing on the data and a piece landing on the field. `ennMixedL2_mono` and
`ennMixedL2_add_le` separate the two, and each is closed by its own engine — the landed
`ℓ¹`-weighted `Nonlinear.ennMixedL2_enorm_shearConv_le` against the *weighted* field
`sobolevWeightedField q0 g`, and the dual `ℓ²`-weighted `ennMixedL2_shearConv_l2_le`, whose
output factor is the `ℓ¹_kL²_η` mixed norm `l1L2Norm g`. The whole argument runs in `ℝ≥0∞` and
descends to `ℝ` exactly once, by `sobolevNormQ_le_of_ennMixedL2_le`.

## Hypotheses, and what is *not* assumed

* `hE1`, `hE2` are the two field-coefficient summabilities the two engines need; both are supplied
  ε-uniformly at every finite order by `bareFieldCoeff_l1_le_xlowNorm` and
  `bareFieldCoeff_l2_weighted_le_xlowNorm` (blueprint items 20–21).
* `hgfin` is the standing `weightedCoeffSq … ≠ ⊤` every `Limit/` statement carries, and it sits on
  the **dominating** side, as it must: `sobolevNormQ` is a `toReal` and would otherwise collapse.
  It is the *only* finiteness hypothesis: the second summand's `(l1L2Norm g).toReal` also needs its
  argument finite, and that is **derived** from `hgfin` by
  `l1L2Norm_ne_top_of_weightedCoeffSq_ne_top` rather than assumed — which is why the blueprint's
  displayed `hgfin : l1L2Norm g ≠ ⊤` does not appear.
* `1 ≤ q_0`, which the Peetre split needs, is **derived**, not assumed: `LDParameters.hd` gives
  `1 ≤ d` and `hq0.lt_of_dim` gives `d < q_0`.
* No measurability of the sheared product is needed. `aestronglyMeasurable_shearDot` and its
  a.e.-summability license are **not** used: the descent lemma reads a `∫⁻`, and the two
  measurability hypotheses `ennMixedL2_add_le` needs are about the *majorants*, which are lattice
  `tsum`s of shifted fibres of `g`.
* `ht : 0 ≤ t` is carried for interface fidelity with the blueprint's displayed signature and with
  the sibling `commCoeff_sobolevNormQ_le`, and is not used: `jbr t = ⟨t⟩` is even, and the shear
  bound `mixedBracket_onLine_le_sqrt_two_latticeBracket` holds for every real `t`.

Regime: every `d ≥ 1`, every `q_0` with `q0Admissible P q0`, every real `t`.

Faithfulness: weaker — the source states a symmetric Moser/tame product estimate in the joint norm
`H^{q_0}_{z,v}`, one factor of which is infinite for a pullback field; the Lean statement is the
anisotropic estimate the argument actually needs — the field measured by its `ℓ²_k`-weighted mode
sum and the smooth factor by its `ℓ¹_kL²_η` mixed norm — which yields the same conclusion with no
hypothesis on `γ_W` beyond the standing `γ_W ≥ 1`, in every dimension. Register entry
`MATH-P15a-aniso-Hq0`. -/
theorem shearDot_sobolevNormQ_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (ht : 0 ≤ t)
    (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (hE1 : Summable fun l : LatticeVec d => ∑ j : Fin d, ‖E l j‖)
    (hE2 : Summable fun l : LatticeVec d =>
      (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
    (hg : ∀ k : LatticeVec d,
      AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hgfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry g) ≠ ⊤) :
    sobolevNormQ q0 (mixedCoeffUncurry (shearDot t E (fun _ => g)))
      ≤ peetreConst q0
          * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
                * sobolevNormQ q0 (mixedCoeffUncurry g)
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d,
                  (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
              * (l1L2Norm g).toReal) := by
  classical
  -- `1 ≤ q0` and `d/2 < q0`, both from `q0Admissible` plus `LDParameters.hd`
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
  have hq1 : (1 : ℝ) ≤ q0 := le_of_lt (lt_of_le_of_lt hd1 hq0.lt_of_dim)
  have hdhalf : (d : ℝ) / 2 < q0 := by
    have hd := hq0.lt_of_dim
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  have hgl1 : l1L2Norm g ≠ ⊤ := l1L2Norm_ne_top_of_weightedCoeffSq_ne_top hdhalf g hgfin hg
  -- nonnegativity bookkeeping
  have h2q0 : (0 : ℝ) ≤ 2 ^ q0 := Real.rpow_nonneg (by norm_num) q0
  have hc0 : ∀ l : LatticeVec d, (0 : ℝ) ≤ ∑ j : Fin d, ‖E l j‖ :=
    fun l => Finset.sum_nonneg fun j _ => norm_nonneg _
  have hlb0 : ∀ l : LatticeVec d, (0 : ℝ) ≤ latticeBracket l :=
    fun l => (mixedBracket_pos l 0).le
  have hsq2jbr : (0 : ℝ) ≤ Real.sqrt 2 * jbr t :=
    mul_nonneg (Real.sqrt_nonneg 2) (jbr_pos t).le
  have hZ0 : ∀ l : LatticeVec d, (0 : ℝ) ≤ Real.sqrt 2 * jbr t * latticeBracket l :=
    fun l => mul_nonneg hsq2jbr (hlb0 l)
  have hsumc0 : (0 : ℝ) ≤ ∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖ := tsum_nonneg hc0
  have hK0 : (0 : ℝ) ≤ 2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0 :=
    mul_nonneg h2q0 (Real.rpow_nonneg hsq2jbr q0)
  have hX0 : (0 : ℝ) ≤ Real.sqrt (∑' l : LatticeVec d,
      (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2) := Real.sqrt_nonneg _
  have hKX0 : (0 : ℝ) ≤ 2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
      * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2) :=
    mul_nonneg hK0 hX0
  -- measurability of the weighted field's fibres
  have hwm : ∀ k : LatticeVec d,
      AEStronglyMeasurable (sobolevWeightedField q0 g k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    have h1 : Measurable fun η : EuclideanSpace ℝ (Fin d) => ((sobolevWeight q0 k η : ℝ) : ℂ) :=
      Complex.measurable_ofReal.comp (measurable_sobolevWeight q0 k)
    exact h1.aestronglyMeasurable.mul (hg k)
  -- measurability of the two majorant fibres, for two-term Minkowski
  have hF1m : ∀ k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
          * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    refine AEMeasurable.tsum fun l => ?_
    exact (((hwm (k - l)).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean l))).enorm).const_mul _
  have hF2m : ∀ k : LatticeVec d, AEMeasurable
      (fun η : EuclideanSpace ℝ (Fin d) => ∑' l : LatticeVec d,
        ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
            * ∑ j : Fin d, ‖E l j‖)
          * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro k
    refine AEMeasurable.tsum fun l => ?_
    exact (((hg (k - l)).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (t • latticeToEuclidean l))).enorm).const_mul _
  -- **Piece 1** — the `ℓ¹`-weighted engine against the weighted field
  have hHsum : (∑' l : LatticeVec d, ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖))
      = ENNReal.ofReal (2 ^ q0 * ∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => mul_nonneg h2q0 (hc0 l))
      (hE1.mul_left (2 ^ q0)), tsum_mul_left]
  have hright : ennMixedL2 (fun k η => ‖sobolevWeightedField q0 g k η‖ₑ)
      = ENNReal.ofReal (sobolevNormQ q0 (mixedCoeffUncurry g)) := by
    have hcongr : (fun (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
          ‖sobolevWeightedField q0 g k η‖ₑ)
        = fun k η => ENNReal.ofReal (sobolevWeight q0 k η) * ‖g k η‖ₑ := by
      funext k η
      exact enorm_sobolevWeightedField q0 g k η
    rw [hcongr]
    exact ennMixedL2_weighted_eq_ofReal_sobolevNormQ g hgfin
  have hpiece1 : ennMixedL2 (fun k η => ∑' l : LatticeVec d,
        ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
          * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal (2 ^ q0 * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
            * sobolevNormQ q0 (mixedCoeffUncurry g))) := by
    refine le_trans (Nonlinear.ennMixedL2_enorm_shearConv_le t
      (fun l : LatticeVec d => ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖))
      (sobolevWeightedField q0 g) hwm) ?_
    rw [hHsum, hright, ← ENNReal.ofReal_mul (mul_nonneg h2q0 hsumc0), mul_assoc]
  -- **Piece 2** — the dual `ℓ²`-weighted engine against the unweighted field
  have hHfac : ∀ l : LatticeVec d,
      2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0 * (∑ j : Fin d, ‖E l j‖)
        = 2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
            * (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) := by
    intro l
    rw [Real.mul_rpow hsq2jbr (hlb0 l)]
    ring
  have hH0 : ∀ l : LatticeVec d,
      (0 : ℝ) ≤ 2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
        * ∑ j : Fin d, ‖E l j‖ :=
    fun l => mul_nonneg (mul_nonneg h2q0 (Real.rpow_nonneg (hZ0 l) q0)) (hc0 l)
  have hHsq : Summable fun l : LatticeVec d =>
      (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
        * ∑ j : Fin d, ‖E l j‖) ^ 2 := by
    refine (hE2.mul_left ((2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0) ^ 2)).congr fun l => ?_
    rw [hHfac l]
    ring
  have hsqsum : (∑' l : LatticeVec d,
        (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
          * ∑ j : Fin d, ‖E l j‖) ^ 2)
      = (2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0) ^ 2
          * ∑' l : LatticeVec d, (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [hHfac l, mul_pow]
  have hsqrt : Real.sqrt (∑' l : LatticeVec d,
        (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
          * ∑ j : Fin d, ‖E l j‖) ^ 2)
      = 2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d,
              (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2) := by
    rw [hsqsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hK0]
  have hLmul : ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d,
              (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2))
        * l1L2Norm g
      = ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t) ^ q0
          * Real.sqrt (∑' l : LatticeVec d,
              (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
          * (l1L2Norm g).toReal) := by
    rw [ENNReal.ofReal_mul hKX0, ENNReal.ofReal_toReal hgl1]
  have hpiece2 : ennMixedL2 (fun k η => ∑' l : LatticeVec d,
        ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
            * ∑ j : Fin d, ‖E l j‖)
          * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
      ≤ ENNReal.ofReal (2 ^ q0 * ((Real.sqrt 2 * jbr t) ^ q0
            * Real.sqrt (∑' l : LatticeVec d,
                (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
            * (l1L2Norm g).toReal)) := by
    refine le_trans (ennMixedL2_shearConv_l2_le t
      (fun l : LatticeVec d => 2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
        * ∑ j : Fin d, ‖E l j‖) hH0 hHsq g hg) ?_
    rw [hsqrt, hLmul]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- the two real right-hand sides, and their nonnegativity
  have hR1 : (0 : ℝ) ≤ 2 ^ q0 * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
      * sobolevNormQ q0 (mixedCoeffUncurry g)) :=
    mul_nonneg h2q0 (mul_nonneg hsumc0 (sobolevNormQ_nonneg q0 _))
  have hR2 : (0 : ℝ) ≤ 2 ^ q0 * ((Real.sqrt 2 * jbr t) ^ q0
      * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
      * (l1L2Norm g).toReal) :=
    mul_nonneg h2q0 (mul_nonneg (mul_nonneg (Real.rpow_nonneg hsq2jbr q0) hX0)
      ENNReal.toReal_nonneg)
  have hCnn : (0 : ℝ) ≤ peetreConst q0
      * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
            * sobolevNormQ q0 (mixedCoeffUncurry g)
          + (Real.sqrt 2 * jbr t) ^ q0
            * Real.sqrt (∑' l : LatticeVec d,
                (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
            * (l1L2Norm g).toReal) := by
    refine mul_nonneg (peetreConst_nonneg q0) (add_nonneg ?_ ?_)
    · exact mul_nonneg hsumc0 (sobolevNormQ_nonneg q0 _)
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hsq2jbr q0) hX0) ENNReal.toReal_nonneg
  -- the single descent from `ℝ≥0∞` to `ℝ`
  refine sobolevNormQ_le_of_ennMixedL2_le (shearDot t E (fun _ => g)) hCnn ?_
  calc ennMixedL2 (fun k η => ENNReal.ofReal (sobolevWeight q0 k η)
          * ‖shearDot t E (fun _ => g) k η‖ₑ)
      ≤ ennMixedL2 (fun k η =>
          (∑' l : LatticeVec d, ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
              * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
            + ∑' l : LatticeVec d,
                ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
                    * ∑ j : Fin d, ‖E l j‖)
                  * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
        ennMixedL2_mono fun k η => sobolevWeight_mul_enorm_shearDot_le hq1 t E g k η
    _ ≤ ennMixedL2 (fun k η => ∑' l : LatticeVec d,
            ENNReal.ofReal (2 ^ q0 * ∑ j : Fin d, ‖E l j‖)
              * ‖sobolevWeightedField q0 g (k - l) (η - t • latticeToEuclidean l)‖ₑ)
          + ennMixedL2 (fun k η => ∑' l : LatticeVec d,
              ENNReal.ofReal (2 ^ q0 * (Real.sqrt 2 * jbr t * latticeBracket l) ^ q0
                  * ∑ j : Fin d, ‖E l j‖)
                * ‖g (k - l) (η - t • latticeToEuclidean l)‖ₑ) :=
        ennMixedL2_add_le _ _ hF1m hF2m
    _ ≤ ENNReal.ofReal (2 ^ q0 * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
              * sobolevNormQ q0 (mixedCoeffUncurry g)))
          + ENNReal.ofReal (2 ^ q0 * ((Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d,
                  (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
              * (l1L2Norm g).toReal)) := add_le_add hpiece1 hpiece2
    _ = ENNReal.ofReal (peetreConst q0
          * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
                * sobolevNormQ q0 (mixedCoeffUncurry g)
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d,
                  (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
              * (l1L2Norm g).toReal)) := by
        rw [← ENNReal.ofReal_add hR1 hR2, peetreConst]
        exact congrArg ENNReal.ofReal (by ring)

/-! ## Item 24 — the `X_low`-level product estimate -/

/-- **`rem:P15a-vbeta-Jeps`: item 23 at the `X_low` level**, i.e. summed over the velocity-moment
multi-indices `|α| ≤ ⌊m⌋`:

    ‖Φ·a‖_{X_low} ≤ 2^{q_0}·[ (Σ_ℓ Σ_j|Ê(ℓ)_j|)·‖a‖_{X_low}
                              + (√2⟨t⟩)^{q_0}(Σ_ℓ(⟨ℓ⟩^{q_0}Σ_j|Ê(ℓ)_j|)²)^{1/2}
                                · Σ_{|α|≤⌊m⌋}‖a_α‖_{ℓ¹_kL²_η} ] .

The `ℓ¹_kL²_η` factor is kept as the plain `Finset` sum of `(l1L2Norm (a α)).toReal`: no
"`X`-norm" of the mixed norm is invented, because none is needed and none would be canonical.

## ⚠ This is the `α`-wise sum, and is therefore independent of items 8 and 9

The blueprint lists this item with `deps:[8,9,23]`, on the reading that its left-hand side is the
`X_low` norm of a `𝒟ₜ`-composed **velocity-moment family**. As landed it is the plain `α`-sum of
item 23 — `Finset.sum_le_sum` over the members of the family — and needs **neither** of those
items:

* blueprint item 9 (`shearDot_dt_moment`, the affine `𝒟ₜ`-vs-`v^α` Leibniz remainder) **is not
  landed at all** (register entry `MATH-P15a-moment-leibniz`), and
* item 8 (`isVelocityMomentFamily_shearDot`) carries an analytic license — term-by-term
  differentiation of the lattice sum (register entry `MATH-P10-shear-momentderiv`).

Item 23 is a statement about `shearDot t E (fun _ => g)` for an **arbitrary** coefficient field
`g`, so summing it over the members of a family requires nothing about the family. A consumer that
needs the conclusion to be about an object which *is* a velocity-moment family must additionally
invoke item 8 and inherit its license; a consumer that only needs the `X_low` *estimate* — which is
every consumer in `prop:P15a-cauchy-repaired`'s Grönwall assembly — does not.

Regime: as item 23, uniformly in `α`; every `d ≥ 1`, every `q_0` with `q0Admissible P q0`, every
real `t`. `hfin` is required only on the multi-indices the `X_low` sum actually ranges over.

**Faithfulness: weaker** — the source's `rem:P15a-vbeta-Jeps` states the `v^β` extension as a
statement about the moment *family*: that `Φ·a` is again a velocity-moment family and that its
`X_low` norm obeys the product bound. What is landed is only the second half, and only as the plain
`α`-indexed `Finset` sum over `multiIndexLeDeg d ⌊m⌋` of item 23 applied to an **arbitrary** indexed
family `a`. The moment-class membership of the left-hand side is **not** asserted: a consumer that
needs it must additionally invoke `isVelocityMomentFamily_shearDot` and inherit its `hcomm`
term-by-term differentiation license (register entry `MATH-P10-shear-momentderiv`), and the
`𝒟ₜ`-composed form — flag `F1`'s Leibniz remainder, blueprint item 9 — is **not landed at all**
(register entry `MATH-P15a-moment-leibniz`), so flag `F1` is not discharged by this item. The
smooth factor is also measured by `Σ_α (l1L2Norm (a α)).toReal` rather than by any single norm of
the family. (The inherited divergence of item 23 — the anisotropic norms in place of the source's
joint `H^{q_0}_{z,v}` Moser split — is recorded on item 23, not restated as a second one.) -/
theorem xlowNorm_shearDot_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (ht : 0 ≤ t) (E : LatticeVec d → Fin d → ℂ)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hE1 : Summable fun l : LatticeVec d => ∑ j : Fin d, ‖E l j‖)
    (hE2 : Summable fun l : LatticeVec d =>
      (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
    (hg : ∀ (α : Fin d → ℕ) (k : LatticeVec d),
      AEStronglyMeasurable (a α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (a α)) ≠ ⊤) :
    xlowNorm P q0 (fun α => mixedCoeffUncurry (shearDot t E (fun _ => a α)))
      ≤ peetreConst q0
          * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
                * xlowNorm P q0 (fun α => mixedCoeffUncurry (a α))
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d,
                  (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
              * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), (l1L2Norm (a α)).toReal) := by
  classical
  rw [xlowNorm_def, xlowNorm_def]
  refine le_trans (Finset.sum_le_sum (fun α hα =>
    shearDot_sobolevNormQ_le P hq0 ht E (a α) hE1 hE2 (hg α) (hfin α hα))) (le_of_eq ?_)
  calc ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        peetreConst q0
          * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
                * sobolevNormQ q0 (mixedCoeffUncurry (a α))
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d,
                  (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
              * (l1L2Norm (a α)).toReal)
      = ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
          (peetreConst q0 * (∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
              * sobolevNormQ q0 (mixedCoeffUncurry (a α))
            + peetreConst q0 * ((Real.sqrt 2 * jbr t) ^ q0
                * Real.sqrt (∑' l : LatticeVec d,
                    (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2))
              * (l1L2Norm (a α)).toReal) :=
        Finset.sum_congr rfl fun α _ => by ring
    _ = (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
            peetreConst q0 * (∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
              * sobolevNormQ q0 (mixedCoeffUncurry (a α)))
          + ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
              peetreConst q0 * ((Real.sqrt 2 * jbr t) ^ q0
                  * Real.sqrt (∑' l : LatticeVec d,
                      (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2))
                * (l1L2Norm (a α)).toReal := Finset.sum_add_distrib
    _ = peetreConst q0 * (∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
            * (∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                sobolevNormQ q0 (mixedCoeffUncurry (a α)))
          + peetreConst q0 * ((Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d,
                  (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2))
            * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), (l1L2Norm (a α)).toReal := by
        rw [← Finset.mul_sum, ← Finset.mul_sum]
    _ = peetreConst q0
          * ((∑' l : LatticeVec d, ∑ j : Fin d, ‖E l j‖)
                * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                    sobolevNormQ q0 (mixedCoeffUncurry (a α))
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d,
                  (latticeBracket l ^ q0 * ∑ j : Fin d, ‖E l j‖) ^ 2)
              * ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
                  (l1L2Norm (a α)).toReal) := by ring

end

end Limit

end LandauDamping
