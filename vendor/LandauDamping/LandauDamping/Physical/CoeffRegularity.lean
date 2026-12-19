import LandauDamping.Physical.MomentIntegrability
import LandauDamping.Physical.Multiplier
import LandauDamping.Physical.VelocityIntegral

/-!
# Regularity of the mixed coefficient field of a physical competitor

`LandauDamping/Physical/Analysis.lean` defines `Limit.physCoeff` as the position analysis map
applied to the velocity transform, i.e. with the `x`-integral **outside**:

    physCoeff u k η = boxCoeff (x ↦ velocityAnalysis (u x) η) k .

In that spelling the `η`-dependence sits under an `x`-integral and nothing about it is visible.
This module turns the two integrals inside out once,

    physCoeff u k η = velocityAnalysis (v ↦ boxCoeff (x ↦ u x v) k) η ,

after which the whole `η`-dependence is a **single velocity transform of one fixed function**,
and smoothness in the velocity frequency is Mathlib's `Real.contDiff_fourier` and nothing else.
Everything below that swap is a corollary of it.

## What forces the `L` floor

`contDiff_physMomentCoeff_fibre` is the `hareg` field of `Limit.UnregClassOn`
(`Limit/EpsilonLimit/HkmClass/ClassOn.lean`), and it is the field with the tightest velocity-moment
budget in the whole R10 packet (Finding M1, row 3).  `Real.contDiff_fourier` at order `N` asks for
`‖v‖^n‖g v‖ ∈ L¹` for every `n ≤ N`, which on the physical side is the bracket-weighted
integrability `⟨v⟩^{N}‖u‖ ∈ L¹(Q_d × ℝ^d)`.  That is `MomentIntegrability`'s Cauchy–Schwarz with the
moment budget spent twice over, hence the side conditions

    N ≤ L      and      d < 2 (L − N)

carried, verbatim and unweakened, by every declaration here.  At the `hareg` order `N = ⌊m⌋ + 2`
these read `⌊m⌋ + 2 ≤ L` and `d < 2(L − ⌊m⌋ − 2)`; that pair, and nothing else, is what
`Limit.physClassFloorL` must clear.

## Regime

Every `d`, every `K, L : ℕ`, every multi-index and every lattice frequency; on the box
`Q_d = (0, 2π]^d` times the full velocity space `ℝ^d`.  Nothing here mentions the Vlasov equation,
a field, or a time variable.

## Fidelity

Helpers throughout; no source `label:`, hence no `alignment:` row.  These are the regularity
fields of blueprint Layer C (`_formalization/r10_physical_uniqueness.blueprint.md`, items 19.17 and
19.19).

## Main declarations

* `physCoeff_eq_velocityAnalysis_boxCoeff` — **the Fubini swap** that the rest is read off.
* `integrable_velocityBracket_pow_mul_of_memPhysHkEll` — `⟨v⟩^{n}‖u‖ ∈ L¹`, the dominating family.
* `contDiff_physCoeff_of_integrable` — the hypothesis-free core: `C^N` in the velocity frequency.
* `contDiff_physCoeff_velocityFreq`, `contDiff_physMomentCoeff_fibre` — the `hareg` field.
* `continuous_physMomentCoeff_fibre`, `aestronglyMeasurable_physMomentCoeff`,
  `aestronglyMeasurable_physMomentCoeff_fibre` — the `hmeas` field and its fibrewise form.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal FourierTransform RealInnerProductSpace

-- Same local priority bump `Physical/EquilibriumClass.lean` carries: without it the
-- `SecondCountableTopologyEither` side condition on `AEStronglyMeasurable` reports a
-- (deterministic) typeclass timeout on the product `X d × ℝ^d`.
attribute [local instance 101] secondCountableTopologyEither_of_left

noncomputable section

variable {d : ℕ}

/-! ## The Fubini swap -/

/-- **The swap that makes the velocity frequency visible.**

    physCoeff u k η = velocityAnalysis (v ↦ boxCoeff (x ↦ u x v) k) η .

`Limit.physCoeff` is defined with the `x`-integral outside; this is the same number with the
`v`-integral outside.  The two constant factors of `Limit.boxCoeff` pull through both integrals,
and the remaining interchange is `MeasureTheory.integral_integral_swap` on the jointly integrable
integrand `(x, v) ↦ u x v · e^{-i⟪η,v⟫} · e^{-i⟪k,x⟫}`, whose modulus is `‖u x v‖` because both
characters are unimodular (`Limit.norm_exp_neg_I_mul_ofReal`).

Regime: every `d`, `k`, `η`; `u` integrable on `Q_d × ℝ^d`. -/
theorem physCoeff_eq_velocityAnalysis_boxCoeff {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCoeff u k eta = velocityAnalysis (fun v => boxCoeff (fun x => u x v) k) eta := by
  classical
  have hprod : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [← physProdMeasure_def]
    exact hu
  have hchar : Continuous fun v : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) := by
    refine Complex.continuous_exp.comp (Continuous.neg (continuous_const.mul ?_))
    exact Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)
  have hFmeas : AEStronglyMeasurable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      u p.1 p.2 * Complex.exp (-(Complex.I * ((⟪eta, p.2⟫ : ℝ) : ℂ))) * boxChar k p.1)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    (hprod.aestronglyMeasurable.mul
        (hchar.comp continuous_snd).aestronglyMeasurable).mul
      ((continuous_boxChar k).comp continuous_fst).aestronglyMeasurable
  have hF : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      u p.1 p.2 * Complex.exp (-(Complex.I * ((⟪eta, p.2⟫ : ℝ) : ℂ))) * boxChar k p.1)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    refine hprod.mono hFmeas (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_mul, norm_boxChar, norm_exp_neg_I_mul_ofReal, mul_one, mul_one]
  -- the swap, on the box-measure integral alone
  have key : (∫ x, velocityAnalysis (u x) eta * boxChar k x
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      = ∫ v : EuclideanSpace ℝ (Fin d),
          (∫ x, u x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
            * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) := by
    calc (∫ x, velocityAnalysis (u x) eta * boxChar k x
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
        = ∫ x, (∫ v : EuclideanSpace ℝ (Fin d),
            u x v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) * boxChar k x)
              ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only
          rw [velocityAnalysis_def]
          exact (integral_mul_const (boxChar k x) _).symm
      _ = ∫ v : EuclideanSpace ℝ (Fin d), (∫ x,
            u x v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) * boxChar k x
              ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) := integral_integral_swap hF
      _ = ∫ v : EuclideanSpace ℝ (Fin d),
            (∫ x, u x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
              * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp only
          symm
          calc (∫ x, u x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
                * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))
              = ∫ x, u x v * boxChar k x * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))
                  ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
                (integral_mul_const _ _).symm
            _ = ∫ x, u x v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) * boxChar k x
                  ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
                integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hrw : ∀ v : EuclideanSpace ℝ (Fin d),
      boxCoeff (fun x => u x v) k * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))
        = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
          * ((∫ x, u x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
              * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))) := by
    intro v
    rw [boxCoeff_eq_boxMeasure_integral]
    ring
  rw [physCoeff_apply, boxCoeff_eq_boxMeasure_integral, key, velocityAnalysis_def]
  symm
  calc (∫ v : EuclideanSpace ℝ (Fin d),
        boxCoeff (fun x => u x v) k * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))))
      = ∫ v : EuclideanSpace ℝ (Fin d),
          ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
            * ((∫ x, u x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
                * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ)))) :=
        integral_congr_ae (Filter.Eventually.of_forall hrw)
    _ = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
          * ∫ v : EuclideanSpace ℝ (Fin d),
            (∫ x, u x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
              * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) := integral_const_mul _ _

/-! ## The bracket-weighted integrability -/

/-- **The dominating family every `Real.contDiff_fourier` hypothesis is discharged from.**

`⟨v⟩^{n}‖u‖ ∈ L¹(Q_d × ℝ^d)` for a member of `H^K_L` whenever `n ≤ L` leaves the slack
`d < 2(L − n)`.  This is `Limit.integrable_physMoment_of_memPhysHkEll`'s Cauchy–Schwarz with the
velocity monomial replaced by the bracket itself: `⟨v⟩^{n}‖u‖ = ⟨v⟩^{−(L−n)} · (⟨v⟩^{L}‖u‖)`, the
first factor `L²` by `memLp_velocityBracket_neg_pow` under `hslack`, the second by
`memLp_velocityBracket_pow_mul_of_mem`.

Regime: every `d`, `K`, `L`, `n` with `n ≤ L` and `d < 2(L − n)`. -/
theorem integrable_velocityBracket_pow_mul_of_memPhysHkEll {K L n : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hn : n ≤ L) (hslack : d < 2 * (L - n))
    (hu : MemPhysHkEll K L u) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ n : ℝ) * ‖u p.1 p.2‖) (physProdMeasure d) := by
  have hw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - n) : ℝ)⁻¹) 2 (physProdMeasure d) :=
    memLp_velocityBracket_neg_pow d hslack
  have hG : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) 2 (physProdMeasure d) :=
    memLp_velocityBracket_pow_mul_of_mem hu
  have hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ (L - n) : ℝ)⁻¹
        * ((velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖)) (physProdMeasure d) :=
    memLp_one_iff_integrable.mp (MemLp.fun_mul hw hG)
  have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (CylinderFourier.velocityBracket p.2 ^ n : ℝ) * ‖u p.1 p.2‖)
      = fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (velocityBracket p.2 ^ (L - n) : ℝ)⁻¹
          * ((velocityBracket p.2 ^ L : ℝ) * ‖u p.1 p.2‖) := by
    funext p
    have hB0 : (0 : ℝ) < velocityBracket p.2 := velocityBracket_pos p.2
    have hpow : velocityBracket p.2 ^ L
        = velocityBracket p.2 ^ (L - n) * velocityBracket p.2 ^ n := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hB0 _).ne', one_mul]
  rw [hfun]
  exact hint

/-! ## Smoothness in the velocity frequency -/

/-- The velocity fibre `v ↦ boxCoeff (x ↦ u x v) k` of an integrable `u` is itself integrable:
the position character is unimodular, so this is `Integrable.integral_prod_right` on the box leg.

Regime: every `d`, `k`; `u` integrable on `Q_d × ℝ^d`. -/
theorem integrable_boxCoeff_fibre {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hprod : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [← physProdMeasure_def]
    exact hu
  have hFmeas : AEStronglyMeasurable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      u p.1 p.2 * boxChar k p.1)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    hprod.aestronglyMeasurable.mul
      ((continuous_boxChar k).comp continuous_fst).aestronglyMeasurable
  have hF : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2 * boxChar k p.1)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    refine hprod.mono hFmeas (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, norm_boxChar, mul_one]
  have hI : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ∫ x, u x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := hF.integral_prod_right
  have hfun : (fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k)
      = fun v : EuclideanSpace ℝ (Fin d) =>
        ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * (((2 * Real.pi) ^ d : ℝ) : ℂ)⁻¹
          * ∫ x, u x v * boxChar k x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
    funext v
    exact boxCoeff_eq_boxMeasure_integral _ k
  rw [hfun]
  exact hI.const_mul _

/-- **The `Real.contDiff_fourier` hypothesis, discharged at one order `n`.**

`‖v‖^{n}‖boxCoeff (x ↦ u x v) k‖ ∈ L¹(ℝ^d)`.  The velocity norm is dominated by the bracket
(`‖v‖ ≤ ⟨v⟩`) and `Limit.norm_boxCoeff_le` moves the remaining factor inside the box integral, so
the whole thing is the `v`-marginal of the product-measure integrability
`integrable_velocityBracket_pow_mul_of_memPhysHkEll` supplies.

Regime: every `d`, `n`, `k`; `u` integrable with `⟨v⟩^{n}‖u‖` integrable. -/
theorem integrable_pow_mul_norm_boxCoeff_fibre {n : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ n : ℝ) * ‖u p.1 p.2‖) (physProdMeasure d))
    (k : LatticeVec d) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖boxCoeff (fun x => u x v) k‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  -- the box integral of `‖u(·, v)‖`, in the two spellings the two inputs use
  have hbox : ∀ w : X d → ℂ, (∫ x in CylinderFourier.Internal.TorusBox.sourceBox d, ‖w x‖)
      = ∫ x, ‖w x‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := fun _ => rfl
  have hnormle : ∀ v : EuclideanSpace ℝ (Fin d), ‖v‖ ≤ velocityBracket v := by
    intro v
    have hsq : ‖v‖ ^ 2 ≤ velocityBracket v ^ 2 := by
      rw [velocityBracket_sq]
      nlinarith [norm_nonneg v]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg v), Real.sqrt_sq (velocityBracket_pos v).le] at hs
  have hintp : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ n : ℝ) * ‖u p.1 p.2‖)
      ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
        (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
    rw [← physProdMeasure_def]
    exact hint
  have hdom0 : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ∫ x, (CylinderFourier.velocityBracket v ^ n : ℝ) * ‖u x v‖
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := hintp.integral_prod_right
  have hdomfun : (fun v : EuclideanSpace ℝ (Fin d) =>
        ∫ x, (CylinderFourier.velocityBracket v ^ n : ℝ) * ‖u x v‖
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      = fun v : EuclideanSpace ℝ (Fin d) => velocityBracket v ^ n
          * ∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
    funext v
    exact integral_const_mul _ _
  rw [hdomfun] at hdom0
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin d) => boxCoeffConst d *
      (velocityBracket v ^ n * ∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := hdom0.const_mul _
  have hbc : Integrable (fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := integrable_boxCoeff_fibre hu k
  have hmeas : AEStronglyMeasurable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ n * ‖boxCoeff (fun x => u x v) k‖)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (continuous_norm.pow n).aestronglyMeasurable.mul hbc.aestronglyMeasurable.norm
  refine Integrable.mono' hdom hmeas (Filter.Eventually.of_forall fun v => ?_)
  have hI0 : (0 : ℝ) ≤ ∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
    integral_nonneg fun x => norm_nonneg _
  have hBn : (0 : ℝ) ≤ velocityBracket v ^ n := pow_nonneg (velocityBracket_pos v).le n
  have hpowle : ‖v‖ ^ n ≤ velocityBracket v ^ n :=
    pow_le_pow_left₀ (norm_nonneg v) (hnormle v) n
  have hbcle : ‖boxCoeff (fun x => u x v) k‖
      ≤ boxCoeffConst d * ∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
    have h := norm_boxCoeff_le (fun x => u x v) k
    rwa [hbox] at h
  have hlhs0 : (0 : ℝ) ≤ ‖v‖ ^ n * ‖boxCoeff (fun x => u x v) k‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hlhs0]
  calc ‖v‖ ^ n * ‖boxCoeff (fun x => u x v) k‖
      ≤ velocityBracket v ^ n
          * (boxCoeffConst d * ∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) :=
        mul_le_mul hpowle hbcle (norm_nonneg _) hBn
    _ = boxCoeffConst d * (velocityBracket v ^ n
          * ∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) := by ring

/-- **The core smoothness statement**, stated against the integrability it actually uses rather
than against a regularity class — so that the moment-shifted instance
(`continuous_physMomentCoeff_fibre`) can spend it without re-deriving a class membership for
`v^α u`.

After `physCoeff_eq_velocityAnalysis_boxCoeff` and the dilation bridge
`Limit.velocityAnalysis_eq_fourier`, the map is `𝓕 g ∘ ((2π)⁻¹ • ·)` for the single fixed function
`g v = boxCoeff (x ↦ u x v) k`, so `Real.contDiff_fourier` applies and the outer map is a
continuous linear one.

Regime: every `d`, `N`, `k`; `u` integrable on `Q_d × ℝ^d` with `⟨v⟩^{n}‖u‖` integrable for every
`n ≤ N`. -/
theorem contDiff_physCoeff_of_integrable {N : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hint : ∀ n : ℕ, n ≤ N → Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ n : ℝ) * ‖u p.1 p.2‖) (physProdMeasure d))
    (k : LatticeVec d) :
    ContDiff ℝ ((N : ℕ) : WithTop ℕ∞)
      (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) := by
  have hfun : (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta)
      = fun eta : EuclideanSpace ℝ (Fin d) =>
        𝓕 (fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k)
          (((2 * Real.pi)⁻¹ : ℝ) • eta) := by
    funext eta
    rw [physCoeff_eq_velocityAnalysis_boxCoeff hu k eta, velocityAnalysis_eq_fourier]
  have hfourier : ContDiff ℝ ((N : ℕ∞) : WithTop ℕ∞)
      (𝓕 (fun v : EuclideanSpace ℝ (Fin d) => boxCoeff (fun x => u x v) k)) :=
    Real.contDiff_fourier (N := (N : ℕ∞)) fun m hm =>
      integrable_pow_mul_norm_boxCoeff_fibre hu (hint m (by exact_mod_cast hm)) k
  have hsmul : ContDiff ℝ ((N : ℕ) : WithTop ℕ∞)
      (fun eta : EuclideanSpace ℝ (Fin d) => ((2 * Real.pi)⁻¹ : ℝ) • eta) :=
    contDiff_const_smul _
  have hcast : ((N : ℕ∞) : WithTop ℕ∞) = ((N : ℕ) : WithTop ℕ∞) := by
    norm_cast
  rw [hcast] at hfourier
  rw [hfun]
  exact hfourier.comp hsmul

/-- **Blueprint item 19.19, on the velocity frequency.**  The analysis map of a member of `H^K_L`
is `C^N` in the velocity frequency, at every lattice frequency, whenever `N ≤ L` leaves the slack
`d < 2(L − N)`.

Regime: every `d`, `K`, `L`, `N` with `N ≤ L` and `d < 2(L − N)`; every `k`. -/
theorem contDiff_physCoeff_velocityFreq {K L N : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hN : N ≤ L) (hslack : d < 2 * (L - N)) (hu : MemPhysHkEll K L u) (k : LatticeVec d) :
    ContDiff ℝ ((N : ℕ) : WithTop ℕ∞)
      (fun eta : EuclideanSpace ℝ (Fin d) => physCoeff u k eta) := by
  have hsum0 : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
  have hL : d < 2 * L := by omega
  have hu0 : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
      (physProdMeasure d) := by
    have h := integrable_physMoment_of_memPhysHkEll (β := (0 : Fin d → ℕ))
      (by rw [hsum0]; exact Nat.zero_le L) (by rw [hsum0]; simpa using hL) hu
    rwa [physMoment_zero] at h
  refine contDiff_physCoeff_of_integrable hu0 (fun m hm => ?_) k
  exact integrable_velocityBracket_pow_mul_of_memPhysHkEll (by omega) (by omega) hu

/-- **Blueprint item 19.19 — the `hareg` field verbatim.**  `Limit.UnregClassOn.hareg` reads the
zeroth moment's coefficient fibre in the chart `X d`, through `FieldTrace.xToEuclidean`; that map
is a re-norming, i.e. a continuous linear equivalence of the shared vector space `Fin d → ℝ`, so
composing with it costs nothing.

Regime: every `d`, `K`, `L`, `N` with `N ≤ L` and `d < 2(L − N)`; every `k`.  At the class's own
order `N = ⌊P.m⌋ + 2` these are the two inequalities the `L`-floor is computed from. -/
theorem contDiff_physMomentCoeff_fibre {K L N : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hN : N ≤ L) (hslack : d < 2 * (L - N)) (hu : MemPhysHkEll K L u) (k : LatticeVec d) :
    ContDiff ℝ ((N : ℕ) : WithTop ℕ∞)
      (fun z : X d => physMomentCoeff u 0 k (xToEuclidean z)) := by
  have h := contDiff_physCoeff_velocityFreq hN hslack hu k
  rw [physMomentCoeff_zero]
  exact h.comp (piLpCLE d).symm.contDiff

/-! ## Continuity and measurability — the `hmeas` field -/

/-- **Continuity of the `α`-th moment's coefficient fibre.**  The `N = 0` case of the core, at the
moment-shifted integrand `v^α u`: `Limit.physMomentCoeff u α` is `Limit.physCoeff` of that
integrand by definition, and `Limit.integrable_physMoment_of_memPhysHkEll` is exactly its
integrability.

Regime: every `d`, `K`, `L`, `α` with `|α| ≤ L` and `d < 2(L − |α|)`; every `k`. -/
theorem continuous_physMomentCoeff_fibre {K L : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (hu : MemPhysHkEll K L u) (k : LatticeVec d) :
    Continuous (fun eta : EuclideanSpace ℝ (Fin d) => physMomentCoeff u α k eta) := by
  have hpm : Integrable (physMoment α u) (physProdMeasure d) :=
    integrable_physMoment_of_memPhysHkEll hα hslack hu
  have hu' : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * u p.1 p.2) (physProdMeasure d) := hpm
  have hint : ∀ m : ℕ, m ≤ 0 → Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ m : ℝ)
        * ‖CylinderFourier.velMonomial α p.2 * u p.1 p.2‖) (physProdMeasure d) := by
    intro m hm
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (CylinderFourier.velocityBracket p.2 ^ (0 : ℕ) : ℝ)
            * ‖CylinderFourier.velMonomial α p.2 * u p.1 p.2‖)
        = fun p : X d × EuclideanSpace ℝ (Fin d) => ‖physMoment α u p‖ := by
      funext p
      rw [pow_zero, one_mul, physMoment_apply]
    rw [hfun]
    exact hpm.norm
  exact (contDiff_physCoeff_of_integrable (N := 0)
    (u := fun x v => CylinderFourier.velMonomial α v * u x v) hu' hint k).continuous

/-- The fibrewise form of the `hmeas` field: each velocity fibre is a.e.-strongly measurable,
being continuous.

Regime: as `continuous_physMomentCoeff_fibre`. -/
theorem aestronglyMeasurable_physMomentCoeff_fibre {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i)) (hu : MemPhysHkEll K L u) (k : LatticeVec d) :
    AEStronglyMeasurable (physMomentCoeff u α k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (continuous_physMomentCoeff_fibre hα hslack hu k).aestronglyMeasurable

/-- **Blueprint item 19.17 — the `hmeas` field.**  The uncurried coefficient field is
a.e.-strongly measurable for `coeffMeasure d d = count ⊗ volume`.  The lattice leg is countable
with measurable singletons, so fibrewise measurability suffices: this is `AnalysisBase`'s
`CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice`, not a second gluing argument.

Regime: as `continuous_physMomentCoeff_fibre`. -/
theorem aestronglyMeasurable_physMomentCoeff {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i)) (hu : MemPhysHkEll K L u) :
    AEStronglyMeasurable (mixedCoeffUncurry (physMomentCoeff u α)) (coeffMeasure d d) :=
  CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice fun k =>
    aestronglyMeasurable_physMomentCoeff_fibre hα hslack hu k

end

end Limit

end LandauDamping
