import LandauDamping.Physical.ClassL1Bounds
import LandauDamping.Physical.CompetitorBracket

/-!
# `L¹` bounds on the bracket, with the constant bound before the profile

The FTC–Fubini route (`MATH-R10-time-derivative-route`) needs the `L¹` norm of the profile
equation's right-hand side bounded **uniformly in time**.  That right-hand side is the field
against `𝒟ₜ` of the profile and against the equilibrium's velocity gradient, so what has to be
bounded uniformly is

* `∫‖v^α∂_{v_j}u‖` — the velocity half, and
* `∫‖v^α(𝒟ₜu)_j‖` — the whole bracket, whose position half costs an extra factor `|t| ≤ T`.

Both follow from the two `L¹` bounds of `Physical/ClassL1Bounds.lean` and the pointwise Leibniz
identities already landed:

* in the velocity direction, `Limit.fderiv_velMonomial_mul_single` reads the weight past the
  derivative, leaving a lower moment as remainder;
* in the position direction there is no remainder at all
  (`Limit.iteratedPositionDeriv_const_mul`).

Every constant depends on `d`, `K`, `L`, `α`, `j` and the horizon `T` only — never on the profile
(`AGENTS.md`: constants uniform-by-type), which is what makes the bound serve every time at once.

## Regime

Every `d`, `K`, `L`, `α`, `j` with `2 ≤ K`, `|α| ≤ L` and the Cauchy–Schwarz slack
`d < 2(L − |α|)`; every horizon `0 ≤ T` and every `t ∈ [0, T]`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The pointwise bounds -/

/-- **The velocity half, pointwise.**  The weight reads past one velocity derivative at the cost of
a lower moment:

    ‖v^α∂_{v_j}u(p)‖ ≤ ‖∂(v^αu)(p)‖ + α_j‖v^{α−e_j}u(p)‖ .

Extracted from the proof of `Limit.integrable_physMoment_velocityDeriv`, where it appears as the
domination step.

Regime: every `d`, `α`, `j`, `p`; `u` jointly `C¹`. -/
theorem norm_physMoment_fderiv_velocity_le {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (α : Fin d → ℕ) (j : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) :
    ‖CylinderFourier.velMonomial α p.2 * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))‖
      ≤ ‖fderiv ℝ (physMoment α u) p‖
        + (α j : ℝ) * ‖physMoment (α - (Pi.single j 1 : Fin d → ℕ)) u p‖ := by
  classical
  have hgdiff : Differentiable ℝ (u p.1) := by
    have hinc : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun w : EuclideanSpace ℝ (Fin d) => ((p.1, w) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_const.prodMk contDiff_id
    exact (hu.comp hinc).differentiable (by exact_mod_cast Nat.one_ne_zero)
  have hleib := fderiv_velMonomial_mul_single (u := u p.1) α j hgdiff p.2
  have hsplit : CylinderFourier.velMonomial α p.2
      * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))
      = fderiv ℝ (fun w => CylinderFourier.velMonomial α w * u p.1 w) p.2
          (EuclideanSpace.single j (1 : ℝ))
        - (α j : ℂ) * CylinderFourier.velMonomial (α - (Pi.single j 1 : Fin d → ℕ)) p.2
            * u p.1 p.2 := by
    rw [hleib]
    ring
  have hfibbound : ‖fderiv ℝ (fun w => CylinderFourier.velMonomial α w * u p.1 w) p.2
        (EuclideanSpace.single j (1 : ℝ))‖
      ≤ ‖fderiv ℝ (physMoment α u) p‖ := by
    have hle : ‖fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
          CylinderFourier.velMonomial α w * u p.1 w) p.2‖
        ≤ ‖fderiv ℝ (physMoment α u) p‖ := by
      have hcd' : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
          (fun q : X d × EuclideanSpace ℝ (Fin d) =>
            CylinderFourier.velMonomial α q.2 * u q.1 q.2) := contDiff_physMoment α hu
      have h1 := norm_iteratedFDeriv_velocityFibre_le
        (u := fun x v => CylinderFourier.velMonomial α v * u x v) hcd' p.1 p.2
      rwa [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1
    refine le_trans ?_ hle
    have hone : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin d))‖ ≤ 1 := by
      rw [PiLp.norm_single]
      norm_num
    have hop := (fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α w * u p.1 w) p.2).le_opNorm_of_le hone
    rwa [mul_one] at hop
  have hlowp : ‖(α j : ℂ) * CylinderFourier.velMonomial (α - (Pi.single j 1 : Fin d → ℕ)) p.2
        * u p.1 p.2‖
      = (α j : ℝ) * ‖physMoment (α - (Pi.single j 1 : Fin d → ℕ)) u p‖ := by
    rw [physMoment_apply, mul_assoc, norm_mul, Complex.norm_natCast]
  rw [hsplit]
  refine le_trans (norm_sub_le _ _) ?_
  rw [hlowp]
  exact add_le_add hfibbound le_rfl

/-- **The position half, pointwise — and it is an identity.**  A position derivative commutes with
the velocity weight, so `v^α∂_{z_j}u` *is* `∂_{z_j}(v^αu)`.

Regime: every `d`, `α`, `j`, `p`; `u` jointly `C¹`. -/
theorem physMoment_coordDerivX_eq {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (α : Fin d → ℕ) (j : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) :
    CylinderFourier.velMonomial α p.2
        * CoordSobolev.coordDerivX j (fun y : X d => u y p.2) p.1
      = iteratedPositionDeriv j 1
          (fun y w => CylinderFourier.velMonomial α w * u y w) p.1 p.2 := by
  have hufib : ∀ w : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) fun y : X d => u y w := by
    intro w
    exact hu.comp (contDiff_id.prodMk contDiff_const)
  exact (iteratedPositionDeriv_const_mul j 1
    (c := fun w : EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial α w)
    (u := u) hufib p.1 p.2).symm

/-! ## The `L¹` bounds -/

/-- **The `L¹` bound on the velocity half**, with the constant bound before the profile. -/
theorem exists_bound_integral_physMoment_velocityDeriv (K L : ℕ) (hK : 2 ≤ K) (α : Fin d → ℕ)
    (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) (j : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
      (∫ p, ‖CylinderFourier.velMonomial α p.2
          * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))‖ ∂(physProdMeasure d))
        ≤ C * physHkEllNorm K L u := by
  classical
  have hαj : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ L := by
    have hle : ∀ i : Fin d, (α - (Pi.single j 1 : Fin d → ℕ)) i ≤ α i := fun i => by
      simp only [Pi.sub_apply]
      omega
    exact le_trans (Finset.sum_le_sum fun i _ => hle i) hα
  have hslackj : d < 2 * (L - ∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) := by
    have hmono : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ ∑ i, α i := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      omega
    omega
  obtain ⟨C1, hC10, hC1⟩ := exists_bound_integral_norm_fderiv_physMoment (d := d) K L
    (by omega) α hα hslack
  obtain ⟨C2, hC20, hC2⟩ := exists_bound_integral_physMoment (d := d) (K := K) (L := L)
    (β := α - (Pi.single j 1 : Fin d → ℕ)) hαj hslackj
  refine ⟨C1 + (α j : ℝ) * C2, by positivity, ?_⟩
  intro u hu
  have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := by
    refine hu.contDiff.of_le ?_
    exact_mod_cast (by omega : (1 : ℕ) ≤ K)
  -- the two majorants
  have hfd : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖fderiv ℝ (physMoment α u) p‖) (physProdMeasure d) :=
    integrable_norm_fderiv_physMoment (K := K) (L := L) (by omega) hu hα hslack
  have hlow : Integrable (physMoment (α - (Pi.single j 1 : Fin d → ℕ)) u) (physProdMeasure d) :=
    integrable_physMoment_of_memPhysHkEll hαj hslackj hu
  have hmaj : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖fderiv ℝ (physMoment α u) p‖
        + (α j : ℝ) * ‖physMoment (α - (Pi.single j 1 : Fin d → ℕ)) u p‖)
      (physProdMeasure d) := hfd.add (hlow.norm.const_mul _)
  have hlhs : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))) (physProdMeasure d) :=
    integrable_physMoment_velocityDeriv hK hu hα hslack j
  -- integrate the pointwise bound
  have hmono : (∫ p, ‖CylinderFourier.velMonomial α p.2
        * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))‖ ∂(physProdMeasure d))
      ≤ ∫ p, (‖fderiv ℝ (physMoment α u) p‖
          + (α j : ℝ) * ‖physMoment (α - (Pi.single j 1 : Fin d → ℕ)) u p‖)
          ∂(physProdMeasure d) :=
    integral_mono hlhs.norm hmaj (fun p => norm_physMoment_fderiv_velocity_le hcd α j p)
  refine hmono.trans ?_
  rw [integral_add hfd (hlow.norm.const_mul _),
    MeasureTheory.integral_const_mul ((α j : ℝ))
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖physMoment (α - (Pi.single j 1 : Fin d → ℕ)) u p‖)]
  have h1 := hC1 u hu
  have h2 := hC2 u hu
  have hαj0 : (0 : ℝ) ≤ (α j : ℝ) := by positivity
  nlinarith [h1, h2, hαj0, physHkEllNorm_nonneg K L u]

/-- **The `L¹` bound on the whole `𝒟ₜ` bracket**, uniform on the horizon: the position half costs
the extra factor `|t| ≤ T` and nothing else.

Regime: every `d`, `K`, `L`, `α`, `j` with `2 ≤ K`, `|α| ≤ L`, `d < 2(L − |α|)`; every horizon
`0 ≤ T` and every `t ∈ [0, T]`. -/
theorem exists_bound_integral_physMoment_dtBracket (K L : ℕ) (hK : 2 ≤ K) (α : Fin d → ℕ)
    (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) (j : Fin d) {T : ℝ} (hT0 : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        (∫ p, ‖CylinderFourier.velMonomial α p.2 * dtBracket t j u p.1 p.2‖
            ∂(physProdMeasure d))
          ≤ C * physHkEllNorm K L u := by
  classical
  obtain ⟨Cv, hCv0, hCv⟩ := exists_bound_integral_physMoment_velocityDeriv (d := d) K L hK α hα
    hslack j
  obtain ⟨Cp, hCp0, hCp⟩ := exists_bound_integral_iteratedPositionDeriv_physMoment (d := d) K L 1
    (by omega) α hα hslack j
  refine ⟨Cv + T * Cp, by positivity, ?_⟩
  intro u hu t ht
  have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := by
    refine hu.contDiff.of_le ?_
    exact_mod_cast (by omega : (1 : ℕ) ≤ K)
  have hv : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))) (physProdMeasure d) :=
    integrable_physMoment_velocityDeriv hK hu hα hslack j
  have hp : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j 1
        (fun y w => CylinderFourier.velMonomial α w * u y w) p.1 p.2) (physProdMeasure d) :=
    integrable_iteratedPositionDeriv_physMoment (m := 1) hu (by omega) hα hslack j
  have hlhs : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * dtBracket t j u p.1 p.2) (physProdMeasure d) :=
    integrable_physMoment_dtBracket hK hu hα hslack t j
  have hmaj : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖CylinderFourier.velMonomial α p.2
          * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))‖
        + T * ‖iteratedPositionDeriv j 1
            (fun y w => CylinderFourier.velMonomial α w * u y w) p.1 p.2‖)
      (physProdMeasure d) := hv.norm.add (hp.norm.const_mul _)
  -- the pointwise bound
  have hpt : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      ‖CylinderFourier.velMonomial α p.2 * dtBracket t j u p.1 p.2‖
        ≤ ‖CylinderFourier.velMonomial α p.2
            * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))‖
          + T * ‖iteratedPositionDeriv j 1
              (fun y w => CylinderFourier.velMonomial α w * u y w) p.1 p.2‖ := by
    intro p
    have hsplit : CylinderFourier.velMonomial α p.2 * dtBracket t j u p.1 p.2
        = CylinderFourier.velMonomial α p.2
            * fderiv ℝ (u p.1) p.2 (EuclideanSpace.single j (1 : ℝ))
          - ((t : ℝ) : ℂ) * (CylinderFourier.velMonomial α p.2
              * CoordSobolev.coordDerivX j (fun y : X d => u y p.2) p.1) := by
      rw [dtBracket_apply]
      ring
    rw [hsplit, physMoment_coordDerivX_eq hcd α j p]
    refine le_trans (norm_sub_le _ _) (add_le_add le_rfl ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
  have hmono := integral_mono hlhs.norm hmaj hpt
  refine hmono.trans ?_
  rw [integral_add hv.norm (hp.norm.const_mul _),
    MeasureTheory.integral_const_mul T
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖iteratedPositionDeriv j 1
          (fun y w => CylinderFourier.velMonomial α w * u y w) p.1 p.2‖)]
  have h1 := hCv u hu
  have h2 := hCp u hu
  nlinarith [h1, h2, hT0, physHkEllNorm_nonneg K L u, hCp0]

end

end Limit

end LandauDamping
