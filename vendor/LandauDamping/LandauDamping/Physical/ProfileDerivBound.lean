import LandauDamping.Physical.ProfileL1
import LandauDamping.Physical.ProfileDeriv
import LandauDamping.Physical.FieldUniform

/-!
# The profile's time derivative is `L¹` uniformly on the horizon

This is the estimate the FTC–Fubini route is *for* (`MATH-R10-time-derivative-route`).  The
approved route asked for a pointwise dominating function uniform in the time parameter and no such
function exists; what does exist, and what Fubini actually needs, is a single bound

    ∫ ‖v^α ∂_σ g(σ, ·)‖ ≤ Mb ,  every σ in the open horizon,

and this module assembles it from three uniform inputs that are each landed:

* the field, bounded uniformly on the horizon — `Limit.PhysicalCompetitor.exists_bound_field`;
* the bracket's `L¹` norm against the class norm, with the constant bound before the profile —
  `Limit.exists_bound_integral_physMoment_dtBracket`;
* the class norm of the profile, bounded uniformly on the horizon —
  `Limit.PhysicalCompetitor.exists_bound_physHkEllNorm_physProfile`, which is where the source's
  continuity-in-`t` hypothesis is spent.

The equilibrium's own velocity gradient contributes a fourth term, with the class norm of the
Schwartz equilibrium in place of the profile's — a constant, not a function of `σ`.

## Regime

Every `d`, `K`, `L`, `α` with `2 ≤ K`, the class floors `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every horizon `0 ≤ T` and every `σ ∈ (0, T)`.  The kernel hypothesis is
`cleanLD.tex`'s own `|Ŵ(k)| ≤ C_w|k|^{-2}`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers; no source `label:`.  Blueprint item 19.25's replacement route.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Integrability of the weighted derivative -/

/-- The velocity moment of the profile's time derivative is jointly integrable: it is the sum of
the two field terms, each of which is a bounded `ℓ¹` superposition of characters against an
integrable factor. -/
theorem PhysicalCompetitor.integrable_physMoment_dsProfile {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hLd : d < 2 * L) {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) T) {α : Fin d → ℕ}
    (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      ‖bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j‖) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2) (physProdMeasure d) := by
  classical
  have hσIcc : σ ∈ Set.Icc (0 : ℝ) T := ⟨hσ.1.le, hσ.2.le⟩
  have hgmem : MemPhysHkEll K L (physProfile f0 F σ) := H.memPhysHkEll_physProfile hσIcc
  have hf0mem : MemPhysHkEll K L (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) :=
    memPhysHkEll_of_schwartz K L f0
  have hAint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * ∑ j : Fin d,
        physicalField W (physCompetitorFamily (physProfile f0 F σ) 0) σ
            (p.1 + σ • euclideanToX p.2) j * dtBracket σ j (physProfile f0 F σ) p.1 p.2)
      (physProdMeasure d) :=
    integrable_physMoment_fieldDot (U := fun (j : Fin d) => dtBracket σ j (physProfile f0 F σ))
      σ hE (fun j => integrable_physMoment_dtBracket hK hgmem hα hslack σ j)
  have hBint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * ∑ j : Fin d,
        physicalField W (physCompetitorFamily (physProfile f0 F σ) 0) σ
            (p.1 + σ • euclideanToX p.2) j
          * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) p.2
              (EuclideanSpace.single j (1 : ℝ))) (physProdMeasure d) := by
    refine integrable_physMoment_fieldDot
      (U := fun (j : Fin d) (_ : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v (EuclideanSpace.single j (1 : ℝ)))
      σ hE (fun j => ?_)
    exact integrable_physMoment_velocityDeriv (K := K) (L := L)
      (g := fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) hK hf0mem hα hslack j
  refine ((hAint.add hBint).const_mul (-1 : ℂ)).congr
    (Filter.Eventually.of_forall fun p => ?_)
  simp only [Pi.add_apply]
  rw [dsProfile_eq_bracket_add_equilibrium H hLd hσ p.1 p.2]
  ring

/-! ## The uniform `L¹` bound -/

/-- **The `L¹` norm of `v^α∂_σg(σ)` is bounded uniformly on the open horizon.**

The bound is `S·(∑_j C_b(j)·M + ∑_j C_v(j)·‖f⁰‖)`, with `S` the uniform field bound, `M` the
uniform class norm of the profile, `C_b` and `C_v` the profile-independent `L¹` constants of the
bracket and of one velocity derivative.  Every factor is bound **before** `σ`.

Regime: every `d`, `K`, `L`, `α` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every horizon `0 ≤ T`. -/
theorem PhysicalCompetitor.exists_bound_integral_dsProfile {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) :
    ∃ Mb : ℝ, 0 ≤ Mb ∧ ∀ σ ∈ Set.Ioo (0 : ℝ) T,
      (∫ p, ‖CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2‖
          ∂(physProdMeasure d)) ≤ Mb := by
  classical
  have hLd : d < 2 * L := by
    have := hLf
    rw [physClassFloorL] at this
    omega
  obtain ⟨S, hS0, hS⟩ := H.exists_bound_field hKf hLf hCW hW hT0
  obtain ⟨M, hM0, hM⟩ := H.exists_bound_physHkEllNorm_physProfile hT0
  choose Cb hCb0 hCb using fun j : Fin d =>
    exists_bound_integral_physMoment_dtBracket (d := d) K L hK α hα hslack j hT0
  choose Cv hCv0 hCv using fun j : Fin d =>
    exists_bound_integral_physMoment_velocityDeriv (d := d) K L hK α hα hslack j
  set Nf0 : ℝ := physHkEllNorm K L (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v)
    with hNf0
  have hNf00 : 0 ≤ Nf0 := physHkEllNorm_nonneg _ _ _
  have hf0mem : MemPhysHkEll K L (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) :=
    memPhysHkEll_of_schwartz K L f0
  refine ⟨S * ((∑ j : Fin d, Cb j * M) + ∑ j : Fin d, Cv j * Nf0), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ ∑ j : Fin d, Cb j * M :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hCb0 j) hM0
    have h2 : (0 : ℝ) ≤ ∑ j : Fin d, Cv j * Nf0 :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hCv0 j) hNf00
    have : (0 : ℝ) ≤ (∑ j : Fin d, Cb j * M) + ∑ j : Fin d, Cv j * Nf0 := by linarith
    exact mul_nonneg hS0 this
  intro σ hσ
  have hσIcc : σ ∈ Set.Icc (0 : ℝ) T := ⟨hσ.1.le, hσ.2.le⟩
  have hgmem : MemPhysHkEll K L (physProfile f0 F σ) := H.memPhysHkEll_physProfile hσIcc
  have hE : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      ‖bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j‖ := fun j =>
    H.summable_norm_bareFieldCoeff hKf hLf hCW hW hσIcc σ j
  -- the two integrable families
  have hb : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * dtBracket σ j (physProfile f0 F σ) p.1 p.2)
      (physProdMeasure d) := fun j =>
    integrable_physMoment_dtBracket hK hgmem hα hslack σ j
  have hv : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2
        * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) p.2
            (EuclideanSpace.single j (1 : ℝ))) (physProdMeasure d) := fun j =>
    integrable_physMoment_velocityDeriv (K := K) (L := L)
      (g := fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) hK hf0mem hα hslack j
  have hmaj : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      S * ((∑ j : Fin d, ‖CylinderFourier.velMonomial α p.2
              * dtBracket σ j (physProfile f0 F σ) p.1 p.2‖)
        + ∑ j : Fin d, ‖CylinderFourier.velMonomial α p.2
              * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) p.2
                  (EuclideanSpace.single j (1 : ℝ))‖)) (physProdMeasure d) :=
    (((integrable_finsetSum Finset.univ fun j _ => (hb j).norm)).add
      (integrable_finsetSum Finset.univ fun j _ => (hv j).norm)).const_mul _
  have hlhs : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2) (physProdMeasure d) :=
    H.integrable_physMoment_dsProfile hK hLd hσ hα hslack hE
  -- the pointwise bound
  have hpt : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      ‖CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2‖
        ≤ S * ((∑ j : Fin d, ‖CylinderFourier.velMonomial α p.2
                * dtBracket σ j (physProfile f0 F σ) p.1 p.2‖)
          + ∑ j : Fin d, ‖CylinderFourier.velMonomial α p.2
                * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) p.2
                    (EuclideanSpace.single j (1 : ℝ))‖) := by
    intro p
    have hsplit : CylinderFourier.velMonomial α p.2 * dsProfile f0 F σ p.1 p.2
        = -((∑ j : Fin d, CylinderFourier.velMonomial α p.2
              * (physicalField W (physCompetitorFamily (physProfile f0 F σ) 0) σ
                    (p.1 + σ • euclideanToX p.2) j
                  * dtBracket σ j (physProfile f0 F σ) p.1 p.2))
            + ∑ j : Fin d, CylinderFourier.velMonomial α p.2
              * (physicalField W (physCompetitorFamily (physProfile f0 F σ) 0) σ
                    (p.1 + σ • euclideanToX p.2) j
                  * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) p.2
                      (EuclideanSpace.single j (1 : ℝ)))) := by
      rw [dsProfile_eq_bracket_add_equilibrium H hLd hσ p.1 p.2, mul_neg, mul_add,
        Finset.mul_sum, Finset.mul_sum]
    rw [hsplit, norm_neg]
    refine le_trans (norm_add_le _ _) ?_
    rw [mul_add]
    refine add_le_add ?_ ?_
    · refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hS σ hσIcc σ j (p.1 + σ • euclideanToX p.2)) (norm_nonneg _)
    · refine le_trans (norm_sum_le _ _) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_left_comm, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hS σ hσIcc σ j (p.1 + σ • euclideanToX p.2)) (norm_nonneg _)
  refine (integral_mono hlhs.norm hmaj hpt).trans ?_
  -- integrate the majorant
  rw [MeasureTheory.integral_const_mul S, integral_add
    (integrable_finsetSum Finset.univ fun j _ => (hb j).norm)
    (integrable_finsetSum Finset.univ fun j _ => (hv j).norm),
    integral_finsetSum Finset.univ (fun j _ => (hb j).norm),
    integral_finsetSum Finset.univ (fun j _ => (hv j).norm)]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hS0
  · refine Finset.sum_le_sum fun j _ => ?_
    refine (hCb j (physProfile f0 F σ) hgmem σ hσIcc).trans ?_
    exact mul_le_mul_of_nonneg_left (hM σ hσIcc) (hCb0 j)
  · exact Finset.sum_le_sum fun j _ =>
      hCv j (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) hf0mem

end

end Limit

end LandauDamping
