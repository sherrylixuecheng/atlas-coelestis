import LandauDamping.Physical.CoeffFreqDeriv
import LandauDamping.Physical.CompetitorEquilibrium
import LandauDamping.Physical.ClassPositionDeriv
import LandauDamping.Limit.EpsilonLimit.HkmClass.Fold

/-!
# The competitor's family names its own velocity moments — `hvel`

`Limit.IsVelocityMomentFamilyOn S a` is the naming identity `∂_η^α a₀ = i^{|α|}a_α` on a finite
range of multi-indices.  This module proves it for the competitor's family, which is blueprint
item 19.29 and the `hvel` field of `Limit.UnregProfileSolutionOn`.

## Why the sign works out, and why that is not a coincidence

Differentiating `Limit.physCoeff` in the velocity frequency brings down `−i v_j`
(`Limit.coordDerivX_physCoeff_freq`), so `∂_η^α physCoeff u = (−i)^{|α|}physMomentCoeff u α`.  The
naming identity wants `+i^{|α|}`, and the gap is closed by the `(−1)^{|α|}` that
`Limit.physCompetitorFamily` already carries: `i^n(−1)^n = (−i)^n`.

Those two signs were fixed independently — the family's by
`MATH-R10-competitor-coefficient-convention`'s closure (which chose to absorb it competitor-side
rather than edit `Limit.physMomentCoeff`), this one by the transform — and they agree.  That
agreement is the content of this module.

## The fold is not redone

`Limit.iteratedCoordDerivX_of_step` turns the one-step equations into the multi-index identity,
by downward induction over `List.finRange d`, with no `ContDiff ℝ ∞` and no Clairaut.  It was
written for the `ε`-limit family, which is differentiable exactly as far as its retained moment
budget reaches; a physical competitor is in the same situation, for the same reason, so it is
reused verbatim.

## Regime

Every `d`, `K`, `L`, `n`, `k` with `n + 1 ≤ L` and the Cauchy–Schwarz slack
`d < 2(L − (n+1))`, and `1 ≤ K`; `u` in `H^K_L`.  The extra order — `n + 1` rather than `n` — is
what one velocity-frequency derivative of the top retained moment costs.  No smallness, no Gevrey,
no `ε`.

## Fidelity

Blueprint item 19.29 (`Limit.UnregProfileSolutionOn.hvel`); exact.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The budget, spelled once -/

/-- The two integrability facts a single velocity-frequency derivative of the `β`-th moment needs,
read off the class at the cost of one extra order. -/
theorem integrable_physMoment_pair_of_memPhysHkEll {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) {β : Fin d → ℕ}
    (hβ : (∑ i, β i) + 1 ≤ L) (hslack : d < 2 * (L - ((∑ i, β i) + 1))) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β p.2 * u p.1 p.2) (physProdMeasure d)
      ∧ Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (CylinderFourier.velocityBracket p.2 ^ (1 : ℕ) : ℝ)
          * ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖) (physProdMeasure d) := by
  classical
  refine ⟨integrable_physMoment_of_memPhysHkEll (by omega) (by omega) hu, ?_⟩
  have hmaj := integrable_velocityBracket_pow_mul_of_memPhysHkEll
    (K := K) (L := L) (n := (∑ i, β i) + 1) (by omega) (by omega) hu
  have hcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket p.2 ^ (1 : ℕ) : ℝ)
        * ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖) := by
    have hu' : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) :=
      hu.contDiff.continuous
    exact ((continuous_velocityBracket.comp continuous_snd).pow 1).mul
      (((continuous_velMonomial β).comp continuous_snd).mul hu').norm
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have hB0 : (0 : ℝ) ≤ CylinderFourier.velocityBracket p.2 :=
    (velocityBracket_pos p.2).le
  have hle : ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖
      ≤ CylinderFourier.velocityBracket p.2 ^ (∑ i, β i) * ‖u p.1 p.2‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_velMonomial_le_velocityBracket_pow β p.2) (norm_nonneg _)
  have hlhs0 : (0 : ℝ) ≤ CylinderFourier.velocityBracket p.2 ^ (1 : ℕ)
      * ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖ :=
    mul_nonneg (pow_nonneg hB0 1) (norm_nonneg _)
  rw [Real.norm_of_nonneg hlhs0]
  calc CylinderFourier.velocityBracket p.2 ^ (1 : ℕ)
        * ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖
      ≤ CylinderFourier.velocityBracket p.2 ^ (1 : ℕ)
          * (CylinderFourier.velocityBracket p.2 ^ (∑ i, β i) * ‖u p.1 p.2‖) :=
        mul_le_mul_of_nonneg_left hle (pow_nonneg hB0 1)
    _ = CylinderFourier.velocityBracket p.2 ^ ((∑ i, β i) + 1) * ‖u p.1 p.2‖ := by
        rw [← mul_assoc, ← pow_add]
        ring_nf

/-! ## The one step -/

/-- **The one-step naming equation at the competitor's family.**

    ∂_{η_i} (physCompetitorFamily u β) = i·(physCompetitorFamily u (β + e_i)) .

The `−i` of the transform meets the `(−1)^{|β|}` of the family, and what is left is `+i`.

Regime: every `d`, `K`, `L`, `β`, `i`, `k` with `|β| + 1 ≤ L` and `d < 2(L − (|β|+1))`. -/
theorem coordDerivX_physCompetitorFamily {K L : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysHkEll K L u) {β : Fin d → ℕ} (hβ : (∑ i, β i) + 1 ≤ L)
    (hslack : d < 2 * (L - ((∑ i, β i) + 1))) (k : LatticeVec d) (i : Fin d) :
    CoordSobolev.coordDerivX i
        (fun zeta : X d => physCompetitorFamily u β k (xToEuclidean zeta))
      = fun zeta : X d =>
        Complex.I * physCompetitorFamily u (β + Pi.single i 1) k (xToEuclidean zeta) := by
  classical
  obtain ⟨hint0, hint1⟩ := integrable_physMoment_pair_of_memPhysHkEll hu hβ hslack
  set c : ℂ := ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, β i) with hc
  -- the underlying `physCoeff` statement
  have hbase := coordDerivX_physCoeff_freq
    (u := fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
      CylinderFourier.velMonomial β v * u x v) hint0 hint1 k i
  -- the family is that, times a scalar
  have hfun : (fun zeta : X d => physCompetitorFamily u β k (xToEuclidean zeta))
      = fun zeta : X d =>
        c * physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k
          (xToEuclidean zeta) := by
    funext zeta
    rw [physCompetitorFamily_apply, hc]
    rfl
  have hdiff : Differentiable ℝ (fun zeta : X d =>
      physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k (xToEuclidean zeta)) := by
    have hnint : ∀ n : ℕ, n ≤ 1 → Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (CylinderFourier.velocityBracket p.2 ^ n : ℝ)
          * ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖) (physProdMeasure d) := by
      intro n hn
      interval_cases n
      · refine hint0.norm.congr (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [pow_zero, one_mul]
      · exact hint1
    have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun eta : EuclideanSpace ℝ (Fin d) =>
          physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k eta) :=
      contDiff_physCoeff_of_integrable (N := 1)
        (u := fun x v => CylinderFourier.velMonomial β v * u x v) hint0 hnint k
    exact (hcd.differentiable (by exact_mod_cast Nat.one_ne_zero)).comp
      ((piLpCLE d).symm.differentiable)
  rw [hfun, FieldTrace.coordDerivX_const_mul i c hdiff, hbase]
  funext zeta
  -- the moment index shifts, and the two signs combine
  have hshift : (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        (((v i : ℝ)) : ℂ) * (CylinderFourier.velMonomial β v * u x v))
      = fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial (β + (Pi.single i 1 : Fin d → ℕ)) v * u x v := by
    funext x v
    rw [velMonomial_add_single β i 1 v, pow_one]
    ring
  have hdeg : (∑ x, (β + (Pi.single i 1 : Fin d → ℕ)) x) = (∑ x, β x) + 1 := by
    rw [sum_add_pi_single]
  have hpm : physMomentCoeff u (β + (Pi.single i 1 : Fin d → ℕ)) k (xToEuclidean zeta)
      = physCoeff (fun x v =>
          CylinderFourier.velMonomial (β + (Pi.single i 1 : Fin d → ℕ)) v * u x v) k
        (xToEuclidean zeta) := rfl
  rw [hshift, physCompetitorFamily_apply, hdeg, pow_succ, hc, hpm]
  ring

/-! ## The naming identity -/

/-- **Blueprint item 19.29 — the `hvel` field.**

The competitor's velocity-moment family satisfies the naming identity on the retained range.

Regime: every `d`, `K`, `L`, `n` with `n + 1 ≤ L` and `d < 2(L − (n+1))`; `u` in `H^K_L`. -/
theorem isVelocityMomentFamilyOn_physCompetitorFamily {K L n : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) (hnL : n + 1 ≤ L)
    (hslack : d < 2 * (L - (n + 1))) :
    IsVelocityMomentFamilyOn (multiIndexLeDeg d n) (physCompetitorFamily u) := by
  classical
  intro γ hγ k
  have hγdeg : (∑ i, γ i) ≤ n := mem_multiIndexLeDeg.mp hγ
  refine iteratedCoordDerivX_of_step (m := n)
    (A := fun (β : Fin d → ℕ) (zeta : X d) => physCompetitorFamily u β k (xToEuclidean zeta))
    ?_ ?_ hγdeg
  · intro β hβn
    have hβ : (∑ i, β i) + 1 ≤ L := by omega
    have hsl : d < 2 * (L - ((∑ i, β i) + 1)) := by
      have hmono : (∑ i, β i) + 1 ≤ n + 1 := by omega
      omega
    obtain ⟨hint0, hint1⟩ := integrable_physMoment_pair_of_memPhysHkEll hu hβ hsl
    have hnint : ∀ m : ℕ, m ≤ 1 → Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (CylinderFourier.velocityBracket p.2 ^ m : ℝ)
          * ‖CylinderFourier.velMonomial β p.2 * u p.1 p.2‖) (physProdMeasure d) := by
      intro m hm
      interval_cases m
      · refine hint0.norm.congr (Filter.Eventually.of_forall fun p => ?_)
        dsimp only
        rw [pow_zero, one_mul]
      · exact hint1
    have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun eta : EuclideanSpace ℝ (Fin d) =>
          physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k eta) :=
      contDiff_physCoeff_of_integrable (N := 1)
        (u := fun x v => CylinderFourier.velMonomial β v * u x v) hint0 hnint k
    have hdiff : Differentiable ℝ (fun zeta : X d =>
        physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k
          (xToEuclidean zeta)) :=
      (hcd.differentiable (by exact_mod_cast Nat.one_ne_zero)).comp
        ((piLpCLE d).symm.differentiable)
    have hfun : (fun zeta : X d => physCompetitorFamily u β k (xToEuclidean zeta))
        = fun zeta : X d =>
          (((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, β i))
            * physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k
                (xToEuclidean zeta) := by
      funext zeta
      rw [physCompetitorFamily_apply]
      rfl
    change Differentiable ℝ (fun zeta : X d => physCompetitorFamily u β k (xToEuclidean zeta))
    rw [hfun]
    exact hdiff.const_mul _
  · intro β hβn i
    have hβ : (∑ i, β i) + 1 ≤ L := by omega
    have hsl : d < 2 * (L - ((∑ i, β i) + 1)) := by
      have hmono : (∑ i, β i) + 1 ≤ n + 1 := by omega
      omega
    exact coordDerivX_physCompetitorFamily hu hβ hsl k i

end

end Limit

end LandauDamping
