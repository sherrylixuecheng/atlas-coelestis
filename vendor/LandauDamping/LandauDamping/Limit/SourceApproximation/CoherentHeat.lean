import LandauDamping.Limit.Forcing.MomentNorm

/-!
# Coherent heat smoothing at an arbitrary Gevrey radius

The Gaussian smoothing symbol commutes with every scalar Fourier weight.  Consequently the
velocity-moment estimate from `Limit.Forcing.MomentNorm` is independent of the special radius
`lam P t`.  This module records the estimate directly at `sobolevGevreyWeight r mu s`, uniformly
in the smoothing scale and for any finite retained moment order `N`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ENNReal

noncomputable section

variable {d : ℕ}

/-- Direct multiplication by an arbitrary Sobolev--Gevrey weight. -/
def directGevreyMul (r mu s : ℝ) (w : MixedCoeffField d d) : MixedCoeffField d d :=
  fun k eta => ((sobolevGevreyWeight r mu s k eta : ℝ) : ℂ) * w k eta

@[simp]
theorem enorm_directGevreyMul (r mu s : ℝ) (w : MixedCoeffField d d)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖directGevreyMul r mu s w k eta‖ₑ
      = ENNReal.ofReal (sobolevGevreyWeight r mu s k eta) * ‖w k eta‖ₑ := by
  rw [directGevreyMul, enorm_mul, ← ofReal_norm_eq_enorm,
    Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sobolevGevreyWeight_nonneg r mu s k eta)]

/-- The direct arbitrary-radius multiplier preserves fibrewise strong measurability. -/
theorem aestronglyMeasurable_directGevreyMul (r mu s : ℝ) (w : MixedCoeffField d d)
    (k : LatticeVec d)
    (hw : AEStronglyMeasurable (w k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable (directGevreyMul r mu s w k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hW : AEStronglyMeasurable
      (fun eta : EuclideanSpace ℝ (Fin d) =>
        ((sobolevGevreyWeight r mu s k eta : ℝ) : ℂ))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_sobolevGevreyWeight r mu s k)).aestronglyMeasurable
  exact hW.mul hw

/-- A bounded Fourier multiplier costs its pointwise bound at every radius and exponent. -/
theorem ennMixedL2_directGevreyMul_mul_le (r mu s K : ℝ) (_hK : 0 ≤ K)
    (mult : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℂ)
    (hmult : ∀ k eta, ‖mult k eta‖ ≤ K) (c : MixedCoeffField d d) :
    ennMixedL2 (fun k eta =>
        ‖directGevreyMul r mu s (fun k' eta' => mult k' eta' * c k' eta') k eta‖ₑ)
      ≤ ENNReal.ofReal K
          * ennMixedL2 (fun k eta => ‖directGevreyMul r mu s c k eta‖ₑ) := by
  have hpt : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ‖directGevreyMul r mu s (fun k' eta' => mult k' eta' * c k' eta') k eta‖ₑ
        ≤ ENNReal.ofReal K * ‖directGevreyMul r mu s c k eta‖ₑ := by
    intro k eta
    have hmulte : ‖mult k eta‖ₑ ≤ ENNReal.ofReal K := by
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hmult k eta)
    rw [enorm_directGevreyMul, enorm_mul, enorm_directGevreyMul]
    calc
      ENNReal.ofReal (sobolevGevreyWeight r mu s k eta) * (‖mult k eta‖ₑ * ‖c k eta‖ₑ)
          ≤ ENNReal.ofReal (sobolevGevreyWeight r mu s k eta)
              * (ENNReal.ofReal K * ‖c k eta‖ₑ) := by gcongr
      _ = ENNReal.ofReal K
              * (ENNReal.ofReal (sobolevGevreyWeight r mu s k eta) * ‖c k eta‖ₑ) := by ring
  calc
    ennMixedL2 (fun k eta =>
        ‖directGevreyMul r mu s (fun k' eta' => mult k' eta' * c k' eta') k eta‖ₑ)
        ≤ ennMixedL2 (fun k eta =>
            ENNReal.ofReal K * ‖directGevreyMul r mu s c k eta‖ₑ) := ennMixedL2_mono hpt
    _ = ENNReal.ofReal K
          * ennMixedL2 (fun k eta => ‖directGevreyMul r mu s c k eta‖ₑ) :=
      ennMixedL2_const_mul ENNReal.ofReal_ne_top _

/-- One term in the coherent velocity-moment Leibniz expansion, with an `ε`-free constant. -/
theorem ennMixedL2_directGevreyMul_sepsMomentTerm_le {ε : ℝ} (hε : 0 < ε)
    (r mu s : ℝ) (alpha gamma : Fin d → ℕ) (c : MixedCoeffField d d) :
    ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (sepsMomentTerm ε alpha gamma c) k eta‖ₑ)
      ≤ ENNReal.ofReal (((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, gamma j))
          * ennMixedL2 (fun k eta => ‖directGevreyMul r mu s c k eta‖ₑ) := by
  have hK : (0 : ℝ) ≤ ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
      * GaussianSymbol.SigmaConst d (∑ j, gamma j) :=
    mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg d _)
  have hdom : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      ‖((Nonlinear.multiChoose alpha gamma : ℕ) : ℂ) * (-Complex.I) ^ (∑ j, gamma j)
          * ((Nonlinear.sepsDerivSymbol ε gamma k eta : ℝ) : ℂ)‖
        ≤ ((Nonlinear.multiChoose alpha gamma : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, gamma j) := by
    intro k eta
    rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, mul_one,
      Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
      Nonlinear.sepsDerivSymbol_apply]
    exact mul_le_mul_of_nonneg_left
      (GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one gamma hε k eta)
      (Nat.cast_nonneg _)
  exact ennMixedL2_directGevreyMul_mul_le r mu s _ hK
    (fun k eta => ((Nonlinear.multiChoose alpha gamma : ℕ) : ℂ)
      * (-Complex.I) ^ (∑ j, gamma j)
      * ((Nonlinear.sepsDerivSymbol ε gamma k eta : ℝ) : ℂ)) hdom c

/-- The coherent heat moment estimate at arbitrary radius `mu`, uniform in `ε`. -/
theorem ennMixedL2_directGevreyMul_sepsMoment_le {ε : ℝ} (hε : 0 < ε)
    (r mu s : ℝ) (N : ℕ) {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d N)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ beta k, AEStronglyMeasurable (b beta k)
      (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (sepsMoment ε b alpha) k eta‖ₑ)
      ≤ ENNReal.ofReal (Nonlinear.GammaConst d N)
          * ∑ beta ∈ multiIndexLeDeg d N,
              ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b beta) k eta‖ₑ) := by
  classical
  have hmeas : ∀ gamma : Fin d → ℕ, ∀ k : LatticeVec d,
      AEStronglyMeasurable
        (directGevreyMul r mu s (sepsMomentTerm ε alpha gamma (b (alpha - gamma))) k)
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun gamma k =>
    aestronglyMeasurable_directGevreyMul r mu s _ k
      (aestronglyMeasurable_sepsMomentTerm_fibre ε alpha gamma
        (b (alpha - gamma)) k (hb (alpha - gamma) k))
  have hsum : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      directGevreyMul r mu s (sepsMoment ε b alpha) k eta
        = ∑ gamma ∈ Finset.Iic alpha,
            directGevreyMul r mu s
              (sepsMomentTerm ε alpha gamma (b (alpha - gamma))) k eta := by
    intro k eta
    rw [directGevreyMul, sepsMoment_eq_finsetSum_term, Finset.mul_sum]
    rfl
  have hsubset : Finset.Iic alpha ⊆ multiIndexLeDeg d N := by
    intro beta hbeta
    rw [Finset.mem_Iic] at hbeta
    exact mem_multiIndexLeDeg.mpr
      (le_trans (Finset.sum_le_sum fun j _ => hbeta j) (mem_multiIndexLeDeg.mp halpha))
  have hreindex : ∑ gamma ∈ Finset.Iic alpha,
        ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b (alpha - gamma)) k eta‖ₑ)
      = ∑ beta ∈ Finset.Iic alpha,
          ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b beta) k eta‖ₑ) := by
    refine Finset.sum_nbij' (fun gamma => alpha - gamma) (fun beta => alpha - beta)
      ?_ ?_ ?_ ?_ ?_
    · intro gamma _
      rw [Finset.mem_Iic]
      exact fun j => Nat.sub_le _ _
    · intro beta _
      rw [Finset.mem_Iic]
      exact fun j => Nat.sub_le _ _
    · intro gamma hgamma
      rw [Finset.mem_Iic] at hgamma
      funext j
      exact Nat.sub_sub_self (hgamma j)
    · intro beta hbeta
      rw [Finset.mem_Iic] at hbeta
      funext j
      exact Nat.sub_sub_self (hbeta j)
    · intro gamma _
      rfl
  calc
    ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (sepsMoment ε b alpha) k eta‖ₑ)
        = ennMixedL2 (fun k eta =>
            ‖∑ gamma ∈ Finset.Iic alpha, directGevreyMul r mu s
              (sepsMomentTerm ε alpha gamma (b (alpha - gamma))) k eta‖ₑ) := by
          refine congrArg ennMixedL2 ?_
          funext k eta
          rw [hsum]
    _ ≤ ennMixedL2 (fun k eta => ∑ gamma ∈ Finset.Iic alpha,
          ‖directGevreyMul r mu s
            (sepsMomentTerm ε alpha gamma (b (alpha - gamma))) k eta‖ₑ) :=
      ennMixedL2_mono fun k eta => enorm_sum_le _ _
    _ ≤ ∑ gamma ∈ Finset.Iic alpha,
          ennMixedL2 (fun k eta => ‖directGevreyMul r mu s
            (sepsMomentTerm ε alpha gamma (b (alpha - gamma))) k eta‖ₑ) :=
      ennMixedL2_finsetSum_le _ _ fun gamma _ k => (hmeas gamma k).enorm
    _ ≤ ∑ gamma ∈ Finset.Iic alpha, ENNReal.ofReal (Nonlinear.GammaConst d N)
          * ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b (alpha - gamma)) k eta‖ₑ) := by
      refine Finset.sum_le_sum fun gamma hgamma => ?_
      refine le_trans
        (ennMixedL2_directGevreyMul_sepsMomentTerm_le hε r mu s alpha gamma
          (b (alpha - gamma))) ?_
      gcongr
      exact multiChoose_mul_SigmaConst_le_GammaConst
        (mem_multiIndexLeDeg.mp halpha) hgamma
    _ = ENNReal.ofReal (Nonlinear.GammaConst d N) * ∑ gamma ∈ Finset.Iic alpha,
          ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b (alpha - gamma)) k eta‖ₑ) := by
      rw [Finset.mul_sum]
    _ = ENNReal.ofReal (Nonlinear.GammaConst d N) * ∑ beta ∈ Finset.Iic alpha,
          ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b beta) k eta‖ₑ) := by rw [hreindex]
    _ ≤ ENNReal.ofReal (Nonlinear.GammaConst d N) * ∑ beta ∈ multiIndexLeDeg d N,
          ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b beta) k eta‖ₑ) := by gcongr

/-- The direct weighted mixed norm squares to `weightedCoeffSq`. -/
theorem ennMixedL2_directGevreyMul_sq (r mu s : ℝ) (w : MixedCoeffField d d) :
    ennMixedL2 (fun k eta => ‖directGevreyMul r mu s w k eta‖ₑ) ^ 2
      = weightedCoeffSq (sobolevGevreyWeight r mu s) (mixedCoeffUncurry w) := by
  have hcongr : (fun k eta => ‖directGevreyMul r mu s w k eta‖ₑ)
      = fun (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) =>
          ENNReal.ofReal (sobolevGevreyWeight r mu s k eta) * ‖w k eta‖ₑ := by
    funext k eta
    exact enorm_directGevreyMul r mu s w k eta
  rw [hcongr]
  exact ennMixedL2_weighted_sq _ w

/-- Finiteness crosses the arbitrary-radius square/root bridge. -/
theorem ennMixedL2_directGevreyMul_ne_top (r mu s : ℝ) (w : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevGevreyWeight r mu s) (mixedCoeffUncurry w) ≠ ⊤) :
    ennMixedL2 (fun k eta => ‖directGevreyMul r mu s w k eta‖ₑ) ≠ ⊤ := by
  intro h
  apply hfin
  rw [← ennMixedL2_directGevreyMul_sq, h]
  simp

/-- The retained coherent moment bound in real weighted `L²`, at arbitrary radius `mu`.

The constant depends only on the dimension and retained order, and is independent of `ε`, `mu`,
`r`, and `s`.  Only the finitely retained family is assumed to have finite weighted energy. -/
theorem sqrt_weightedCoeffSq_sepsMoment_le_at_radius {ε : ℝ} (hε : 0 < ε)
    (r mu s : ℝ) (N : ℕ) {alpha : Fin d → ℕ} (halpha : alpha ∈ multiIndexLeDeg d N)
    (b : (Fin d → ℕ) → MixedCoeffField d d)
    (hb : ∀ beta k, AEStronglyMeasurable (b beta k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hfin : ∀ beta ∈ multiIndexLeDeg d N,
      weightedCoeffSq (sobolevGevreyWeight r mu s) (mixedCoeffUncurry (b beta)) ≠ ⊤) :
    Real.sqrt (weightedCoeffSq (sobolevGevreyWeight r mu s)
        (mixedCoeffUncurry (sepsMoment ε b alpha))).toReal
      ≤ Nonlinear.GammaConst d N * ∑ beta ∈ multiIndexLeDeg d N,
          Real.sqrt (weightedCoeffSq (sobolevGevreyWeight r mu s)
            (mixedCoeffUncurry (b beta))).toReal := by
  have hne : ∀ beta ∈ multiIndexLeDeg d N,
      ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b beta) k eta‖ₑ) ≠ ⊤ :=
    fun beta hbeta => ennMixedL2_directGevreyMul_ne_top r mu s (b beta) (hfin beta hbeta)
  have hRHS : ENNReal.ofReal (Nonlinear.GammaConst d N)
      * ∑ beta ∈ multiIndexLeDeg d N,
          ennMixedL2 (fun k eta => ‖directGevreyMul r mu s (b beta) k eta‖ₑ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_lt_top.mpr fun beta hbeta => (hne beta hbeta).lt_top).ne
  have htoReal := ENNReal.toReal_mono hRHS
    (ennMixedL2_directGevreyMul_sepsMoment_le hε r mu s N halpha b hb)
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Nonlinear.GammaConst_pos d N).le,
    ENNReal.toReal_sum hne] at htoReal
  have hbridge : ∀ w : MixedCoeffField d d,
      (ennMixedL2 (fun k eta => ‖directGevreyMul r mu s w k eta‖ₑ)).toReal
        = Real.sqrt
            (weightedCoeffSq (sobolevGevreyWeight r mu s) (mixedCoeffUncurry w)).toReal := by
    intro w
    have hsq : (ennMixedL2 (fun k eta => ‖directGevreyMul r mu s w k eta‖ₑ)).toReal ^ 2
        = (weightedCoeffSq (sobolevGevreyWeight r mu s) (mixedCoeffUncurry w)).toReal := by
      rw [← ennMixedL2_directGevreyMul_sq]
      exact (ENNReal.toReal_pow _ 2).symm
    rw [← hsq, Real.sqrt_sq ENNReal.toReal_nonneg]
  simpa only [hbridge] using htoReal

end

end Limit

end LandauDamping
