import LandauDamping.Limit.EpsilonLimit.Existence

/-!
# P15 Layer E — representatives of the retained limit moments

The complete carrier stores the Sobolev-multiplied coefficient fields as `L²` classes.  This file
chooses their standard `Lp.coeFn` representatives and divides out the everywhere-positive Sobolev
weight.  The construction is only indexed by the finite retained moment type; it makes no claim
about moments outside the range controlled by Layer D.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace MeasureTheory MultiIndex Filter
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- The raw coefficient representative of one retained coordinate of the complete carrier. -/
noncomputable def xlowCoeffRep (P : LDParameters d) (q : ℝ) (u : XlowLp P)
    (alpha : RetainedIndex P) : MixedCoeffField d d :=
  fun k eta => (((sobolevWeight q k eta : ℝ) : ℂ)⁻¹) * (u alpha : CoeffIndex d d → ℂ) (k, eta)

/-- The chosen raw representative is strongly measurable modulo the coefficient measure. -/
theorem xlowCoeffRep_aestronglyMeasurable (P : LDParameters d) (q : ℝ) (u : XlowLp P)
    (alpha : RetainedIndex P) :
    AEStronglyMeasurable (mixedCoeffUncurry (xlowCoeffRep P q u alpha))
      (coeffMeasure d d) := by
  have hw : Measurable fun p : CoeffIndex d d =>
      (((sobolevWeight q p.1 p.2 : ℝ) : ℂ)⁻¹) :=
    measurable_inv.comp (measurable_sobolevWeight_uncurry q)
  exact hw.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (u alpha))

/-- Multiplication by the Sobolev weight exactly undoes the representative construction. -/
theorem sobolevMulCoeff_xlowCoeffRep (P : LDParameters d) (q : ℝ) (u : XlowLp P)
    (alpha : RetainedIndex P) :
    mixedCoeffUncurry (sobolevMulCoeff q (xlowCoeffRep P q u alpha)) =
      (u alpha : CoeffIndex d d → ℂ) := by
  funext p
  change (((sobolevWeight q p.1 p.2 : ℝ) : ℂ) *
      ((((sobolevWeight q p.1 p.2 : ℝ) : ℂ)⁻¹) *
        (u alpha : CoeffIndex d d → ℂ) p)) = _
  rw [← mul_assoc, mul_inv_cancel₀]
  · exact one_mul _
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (sobolevWeight_pos q p.1 p.2))

/-- Every coordinate of the complete carrier yields a finite raw `H^q` representative. -/
theorem xlowCoeffRep_weightedCoeffSq_ne_top (P : LDParameters d) (q : ℝ) (u : XlowLp P)
    (alpha : RetainedIndex P) :
    weightedCoeffSq (sobolevWeight q)
      (mixedCoeffUncurry (xlowCoeffRep P q u alpha)) ≠ ⊤ := by
  rw [← weightedCoeffSq_zero_sobolevMulCoeff,
    sobolevMulCoeff_xlowCoeffRep P q u alpha]
  rw [weightedCoeffSq_eq_eLpNorm_sq (measurable_sobolevWeight (0 : ℝ))
    (fun k eta => (sobolevWeight_pos (0 : ℝ) k eta).le)
    (Lp.aestronglyMeasurable (u alpha))]
  have hfun : (fun p : CoeffIndex d d =>
      (((sobolevWeight (0 : ℝ) p.1 p.2 : ℝ) : ℂ) *
        (u alpha : CoeffIndex d d → ℂ) p)) = (u alpha : CoeffIndex d d → ℂ) := by
    funext p
    rw [sobolevWeight_apply, Real.rpow_zero, Complex.ofReal_one, one_mul]
  rw [hfun]
  exact ENNReal.pow_ne_top (Lp.eLpNorm_ne_top (u alpha))

/-- Convergence in the finite product carrier implies convergence of each retained `L²`
coordinate. -/
theorem tendsto_xlowLp_apply {ι : Type*} {P : LDParameters d} {l : Filter ι}
    {u : ι → XlowLp P} {z : XlowLp P} (h : Tendsto u l (𝓝 z))
    (alpha : RetainedIndex P) : Tendsto (fun i => u i alpha) l (𝓝 (z alpha)) :=
  Tendsto.comp
    (PiLp.continuous_apply 1 (fun _ : RetainedIndex P => CoeffL2 d d) alpha).continuousAt h

/-- Dividing the embedded coordinate by its positive Sobolev weight recovers the original
coefficient field almost everywhere. -/
theorem xlowCoeffRep_xlowLpOf_ae (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a alpha)) ≠ ⊤)
    (alpha : RetainedIndex P) :
    mixedCoeffUncurry (xlowCoeffRep P q (xlowLpOf P q a hmeas hfin) alpha)
      =ᵐ[coeffMeasure d d] mixedCoeffUncurry (a alpha) := by
  have hcoe := (memLp_two_sobolevMulCoeff q (hmeas alpha)
    (hfin alpha alpha.property)).coeFn_toLp
  filter_upwards [hcoe] with p hp
  change (((sobolevWeight q p.1 p.2 : ℝ) : ℂ)⁻¹) *
      ((xlowLpOf P q a hmeas hfin) alpha : CoeffIndex d d → ℂ) p = a alpha p.1 p.2
  change (((sobolevWeight q p.1 p.2 : ℝ) : ℂ)⁻¹) *
      ((memLp_two_sobolevMulCoeff q (hmeas alpha)
        (hfin alpha alpha.property)).toLp
          (mixedCoeffUncurry (sobolevMulCoeff q (a alpha))) : CoeffIndex d d → ℂ) p
    = a alpha p.1 p.2
  rw [hp]
  change (((sobolevWeight q p.1 p.2 : ℝ) : ℂ)⁻¹) *
      (((sobolevWeight q p.1 p.2 : ℝ) : ℂ) * a alpha p.1 p.2)
    = a alpha p.1 p.2
  rw [← mul_assoc, inv_mul_cancel₀]
  · exact one_mul _
  · exact Complex.ofReal_ne_zero.mpr (ne_of_gt (sobolevWeight_pos q p.1 p.2))

end

end Limit

end LandauDamping
