import LandauDamping.Limit.CauchyRepair.PairingAlgebra
import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# P15 Layer E — the complete `X_low` carrier

The real-valued `xlowNorm` is a functional on raw representatives and has a junk branch at
infinite weighted mass.  This file packages precisely its finite branch as a complete space: the
finite `PiLp 1` product of coefficient `L²` spaces, after the Sobolev multiplier is applied.

No new completeness or summable-increment theorem is needed.  Completeness and the exact
sum-of-norms formula are `PiLp.completeSpace` and `PiLp.norm_eq_of_L1`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace MeasureTheory MultiIndex Filter
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- The finite set of velocity moments retained by `X_low`, as a type. -/
abbrev RetainedIndex (P : LDParameters d) :=
  {alpha : Fin d → ℕ // alpha ∈ multiIndexLeDeg d (Nat.floor P.m)}

/-- The honest complete carrier underlying the finite branch of `xlowNorm`. -/
abbrev XlowLp (P : LDParameters d) :=
  PiLp 1 (fun _ : RetainedIndex P => CoeffL2 d d)

/-- Embed a measurable finite-`H^q` moment family into the complete `XlowLp` carrier. -/
noncomputable def xlowLpOf (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a alpha)) ≠ ⊤) : XlowLp P :=
  WithLp.toLp 1 fun alpha =>
    (memLp_two_sobolevMulCoeff q (hmeas alpha) (hfin alpha alpha.property)).toLp
      (mixedCoeffUncurry (sobolevMulCoeff q (a alpha)))

/-- The norm of one Sobolev-rescaled `L²` representative is `sobolevNormQ`. -/
theorem norm_toLp_sobolevMulCoeff (q : ℝ) (a : MixedCoeffField d d)
    (hmeas : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤) :
    ‖(memLp_two_sobolevMulCoeff q hmeas hfin).toLp
        (mixedCoeffUncurry (sobolevMulCoeff q a))‖
      = sobolevNormQ q (mixedCoeffUncurry a) := by
  rw [Lp.norm_toLp, sobolevNormQ]
  have hfun : (fun p : CoeffIndex d d =>
      (((sobolevWeight q p.1 p.2 : ℝ) : ℂ) * mixedCoeffUncurry a p))
      = mixedCoeffUncurry (sobolevMulCoeff q a) := by
    funext p
    rw [mixedCoeffUncurry_apply, mixedCoeffUncurry_apply, sobolevMulCoeff_apply,
      sobolevWeight_apply]
  have hsq := weightedCoeffSq_eq_eLpNorm_sq
    (measurable_sobolevWeight q)
    (fun k eta => (sobolevWeight_pos q k eta).le) hmeas
  rw [hfun] at hsq
  rw [hsq, ENNReal.toReal_pow, Real.sqrt_sq ENNReal.toReal_nonneg]

/-- On its finite branch, `xlowNorm` is exactly the norm of `XlowLp`. -/
theorem norm_xlowLpOf (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a alpha)) ≠ ⊤) :
    ‖xlowLpOf P q a hmeas hfin‖ = xlowNorm P q (fun alpha => mixedCoeffUncurry (a alpha)) := by
  classical
  rw [PiLp.norm_eq_of_L1]
  change (∑ alpha : RetainedIndex P,
    ‖(memLp_two_sobolevMulCoeff q (hmeas alpha)
        (hfin alpha alpha.property)).toLp
      (mixedCoeffUncurry (sobolevMulCoeff q (a alpha)))‖) = _
  rw [xlowNorm]
  calc
    _ = ∑ alpha : RetainedIndex P,
        sobolevNormQ q (mixedCoeffUncurry (a alpha)) := by
      apply Fintype.sum_congr
      intro alpha
      exact norm_toLp_sobolevMulCoeff q (a alpha) (hmeas alpha)
        (hfin alpha alpha.property)
    _ = _ := by
      change (multiIndexLeDeg d (Nat.floor P.m)).attach.sum
          (fun alpha => sobolevNormQ q (mixedCoeffUncurry (a alpha))) = _
      exact Finset.sum_attach (multiIndexLeDeg d (Nat.floor P.m))
        (fun alpha => sobolevNormQ q (mixedCoeffUncurry (a alpha)))

/-- Distance in the complete carrier is exactly `xlowNorm` of the raw difference. -/
theorem dist_xlowLpOf (P : LDParameters d) (q : ℝ)
    (a b : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeasA : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (hmeasB : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (b alpha)) (coeffMeasure d d))
    (hfinA : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a alpha)) ≠ ⊤)
    (hfinB : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (b alpha)) ≠ ⊤) :
    dist (xlowLpOf P q a hmeasA hfinA) (xlowLpOf P q b hmeasB hfinB)
      = xlowNorm P q (fun alpha => mixedCoeffUncurry (a alpha - b alpha)) := by
  classical
  let hmeasSub : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha - b alpha)) (coeffMeasure d d) :=
    fun alpha => (hmeasA alpha).sub (hmeasB alpha)
  let hfinSub : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a alpha - b alpha)) ≠ ⊤ :=
    fun alpha halpha => weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q)
      (hmeasA alpha) (hmeasB alpha) (hfinA alpha halpha) (hfinB alpha halpha)
  have hvec : xlowLpOf P q a hmeasA hfinA - xlowLpOf P q b hmeasB hfinB
      = xlowLpOf P q (a - b) hmeasSub hfinSub := by
    apply PiLp.ext
    intro alpha
    change
      (memLp_two_sobolevMulCoeff q (hmeasA alpha) (hfinA alpha alpha.property)).toLp
          (mixedCoeffUncurry (sobolevMulCoeff q (a alpha)))
        - (memLp_two_sobolevMulCoeff q (hmeasB alpha) (hfinB alpha alpha.property)).toLp
          (mixedCoeffUncurry (sobolevMulCoeff q (b alpha)))
      = (memLp_two_sobolevMulCoeff q (hmeasSub alpha)
          (hfinSub alpha alpha.property)).toLp
          (mixedCoeffUncurry (sobolevMulCoeff q ((a - b) alpha)))
    rw [← MemLp.toLp_sub]
    apply (MemLp.toLp_eq_toLp_iff _ _).2
    exact Filter.Eventually.of_forall fun p => by
      change (mixedCoeffUncurry (sobolevMulCoeff q (a alpha))
          - mixedCoeffUncurry (sobolevMulCoeff q (b alpha))) p
        = mixedCoeffUncurry (sobolevMulCoeff q (a alpha - b alpha)) p
      rw [sobolevMulCoeff_sub]
      rfl
  rw [dist_eq_norm, hvec, norm_xlowLpOf]
  rfl

/-- A pairwise distance modulus gives a limit in any complete normed additive group.

This is the thin item-27 wrapper around Mathlib's Cauchy-filter completeness theorem; it is stated
once because the positive-scale filter used below is not a sequence. -/
theorem exists_tendsto_of_pairwise_dist_tendsto_zero {ι E : Type*}
    [NormedAddCommGroup E] [CompleteSpace E] {l : Filter ι} [NeBot l] (u : ι → E)
    (h : Filter.Tendsto (fun p : ι × ι => dist (u p.1) (u p.2)) (l ×ˢ l) (nhds 0)) :
    ∃ z : E, Filter.Tendsto u l (nhds z) := by
  rw [← cauchy_map_iff_exists_tendsto]
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨inferInstance, ?_⟩
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [dist_eq_norm] using h

end

end Limit

end LandauDamping
