import LandauDamping.Physical.ClassPositionDeriv
import LandauDamping.Physical.CoeffRegularity

/-!
# The lattice envelope: decay of `physCoeff` in the mode, uniformly in the velocity frequency

`Limit.mixedBracket_pow_mul_norm_physCoeff_le` is the *joint* envelope, in `⟨k,ξ⟩`, and it costs
pure derivatives in **both** variables.  The competitor's electric field needs much less: only
decay in the lattice mode `k`, because the field's coefficients are read on the characteristic
line `ξ = t·k`, and `⟨k⟩ ≤ ⟨k,ξ⟩` there.  This module supplies exactly that:

    ⟨k⟩^{2N}·‖physCoeff u k ξ‖
      ≤ (1 + 2d)^N·boxCoeffConst d·( ∫‖u‖ + ∑_j ∫‖∂_{x_j}^{2N} u‖ ) ,

**uniformly in `ξ`**, and it costs only *position* derivatives — which commute with the velocity
weight (`Limit.iteratedPositionDeriv_const_mul`), so the class transfer
`Limit.integrable_iteratedPositionDeriv_physMoment` supplies its hypotheses with no Leibniz
remainder.

## The route

`Limit.physCoeff_eq_velocityAnalysis_boxCoeff` turns `physCoeff` into a single velocity transform
of `v ↦ boxCoeff (u(·,v)) k`, and the velocity transform is bounded by the `L¹` norm of its
argument (`Limit.norm_velocityAnalysis_le`) with **no dependence on `ξ`**.  Inside the velocity
integral, `Limit.latticeBracket_pow_mul_norm_boxCoeff_le` is the position-only coefficient bound of
`Physical/PositionSup.lean`.  Fubini closes.

## Regime

Every `d`, every `N` with `1 ≤ N`, every `k` and `ξ`; `u` fibrewise `C^{2N+1}` and `2π`-periodic in
position, with `u` and its `d` pure position derivatives of order `2N` jointly integrable on
`Q_d × ℝ^d`.  No decay, smallness or Gevrey hypothesis.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The envelope -/

/-- **The lattice envelope.**

    ⟨k⟩^{2N}·‖physCoeff u k ξ‖
      ≤ (1 + 2d)^N·boxCoeffConst d·( ∫‖u‖ + ∑_j ∫‖∂_{x_j}^{2N} u‖ ) ,

uniformly in the velocity frequency `ξ`.

Regime: every `d`, `N` with `1 ≤ N`, `k`, `ξ`; `u` fibrewise `C^{2N+1}` and `2π`-periodic in
position, `u` and its pure position derivatives of order `2N` jointly integrable. -/
theorem latticeBracket_pow_mul_norm_physCoeff_le (N : ℕ) (hN1 : 1 ≤ N)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞) fun x : X d => u x v)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) (physProdMeasure d))
    (hd : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j (2 * N) u p.1 p.2) (physProdMeasure d))
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    latticeBracket k ^ (2 * N : ℕ) * ‖physCoeff u k xi‖
      ≤ ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d *
        ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
          + ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
              ∂(physProdMeasure d)) := by
  classical
  have hbr0 : (0 : ℝ) ≤ latticeBracket k ^ (2 * N : ℕ) :=
    pow_nonneg (le_trans zero_le_one (one_le_latticeBracket k)) _
  -- the two Fubini identities
  have hprodU : (∫ v, (∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
      = ∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d) :=
    (integral_prod_symm _ hu.norm).symm
  have hprodD : ∀ j : Fin d,
      (∫ v, (∫ x, ‖iteratedPositionDeriv j (2 * N) u x v‖
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
      = ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖ ∂(physProdMeasure d) := fun j =>
    (integral_prod_symm _ (hd j).norm).symm
  -- the fibrewise integrability in the velocity variable
  have hintU : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := hu
    exact h.integral_norm_prod_right
  have hintD : ∀ j : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ∫ x, ‖iteratedPositionDeriv j (2 * N) u x v‖
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro j
    have h : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedPositionDeriv j (2 * N) u p.1 p.2)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := hd j
    exact h.integral_norm_prod_right
  -- the dominating function in the velocity variable
  set C1 : ℝ := ((1 + 2 * d : ℕ) : ℝ) ^ N * boxCoeffConst d with hC1
  have hC1nn : (0 : ℝ) ≤ C1 := by
    rw [hC1]
    exact mul_nonneg (by positivity) (boxCoeffConst_nonneg d)
  set D : EuclideanSpace ℝ (Fin d) → ℝ := fun v =>
    C1 * ((∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      + ∑ j : Fin d, ∫ x, ‖iteratedPositionDeriv j (2 * N) u x v‖
          ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)) with hD
  have hDint : Integrable D (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [hD]
    exact ((hintU.add (integrable_finsetSum Finset.univ fun j _ => hintD j)).const_mul C1)
  -- the fibrewise coefficient bound
  have hfibre : ∀ v : EuclideanSpace ℝ (Fin d),
      latticeBracket k ^ (2 * N : ℕ) * ‖boxCoeff (fun x : X d => u x v) k‖ ≤ D v := by
    intro v
    have h := latticeBracket_pow_mul_norm_boxCoeff_le N hN1 (hfib v) (hper v) k
    rw [hD, hC1]
    have hbox : CylinderFourier.Internal.TorusBox.boxMeasure d
        = (volume : Measure (X d)).restrict
            (CylinderFourier.Internal.TorusBox.sourceBox d) := rfl
    rw [hbox]
    exact h
  -- assemble
  have hstep1 : ‖physCoeff u k xi‖
      ≤ ∫ v, ‖boxCoeff (fun x : X d => u x v) k‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [physCoeff_eq_velocityAnalysis_boxCoeff hu k xi]
    exact norm_velocityAnalysis_le _ xi
  have hstep2 : latticeBracket k ^ (2 * N : ℕ) * ‖physCoeff u k xi‖
      ≤ ∫ v, latticeBracket k ^ (2 * N : ℕ) * ‖boxCoeff (fun x : X d => u x v) k‖
          ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [MeasureTheory.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hstep1 hbr0
  have hstep3 : (∫ v, latticeBracket k ^ (2 * N : ℕ) * ‖boxCoeff (fun x : X d => u x v) k‖
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
      ≤ ∫ v, D v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun v => ?_) hDint
      (Filter.Eventually.of_forall hfibre)
    exact mul_nonneg hbr0 (norm_nonneg _)
  have hstep4 : (∫ v, D v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))))
      = C1 * ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
        + ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
            ∂(physProdMeasure d)) := by
    rw [hD, MeasureTheory.integral_const_mul,
      integral_add hintU (integrable_finsetSum Finset.univ fun j _ => hintD j),
      integral_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => hintD j), hprodU]
    congr 2
    exact Finset.sum_congr rfl fun j _ => hprodD j
  calc latticeBracket k ^ (2 * N : ℕ) * ‖physCoeff u k xi‖
      ≤ ∫ v, D v ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := hstep2.trans hstep3
    _ = C1 * ((∫ p, ‖u p.1 p.2‖ ∂(physProdMeasure d))
          + ∑ j : Fin d, ∫ p, ‖iteratedPositionDeriv j (2 * N) u p.1 p.2‖
              ∂(physProdMeasure d)) := hstep4

end

end Limit

end LandauDamping
