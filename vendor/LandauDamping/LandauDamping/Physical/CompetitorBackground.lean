import LandauDamping.Physical.CompetitorQuadratic
import LandauDamping.Physical.EquilibriumClass

/-!
# The background term at a competitor — the equilibrium's velocity gradient

The profile equation's first term is the field acting on the **equilibrium**'s velocity gradient,
`∑_j E(t, z + t·v)_j·∂_{v_j}f⁰(v)`.  On the coefficient side that is
`shearDot t (bareFieldCoeff W b t) (gradVCoeff f⁰-family α)`, and this module proves the
competitor's own family realizes it.

## Why the equilibrium needs no separate analysis

`Limit.memPhysHkEll_of_schwartz` puts a Schwartz velocity profile, constant in position, in
**every** class `H^K_L`.  So the equilibrium is a class member like any other, and the general
statement proved here — at an arbitrary member `g` — covers it with no Schwartz-specific
integrability work:

    physCompetitorFamily (∑_j E_j·∂_{v_j}g) α = shearDot t (bareFieldCoeff W b t)
                                                  (gradVCoeff (physCompetitorFamily g) α) .

Only the last step is equilibrium-specific, and it is a landed relabelling:
`Limit.physCompetitorFamily_schwartz` says the competitor's family of the literal `f⁰` **is**
`Limit.analyticMomentFamilyOfSchwartz (velocityDilate f⁰)`, the machinery's equilibrium family read
at the dilate.  Since `Limit.velocityDilate` is onto `𝓢(ℝ^d,ℂ)`
(`Limit.velocityDilate_surjective`), that is a relabelling of the equilibrium binder, not a
restriction of which equilibria are covered.

## Regime

Every `d`, `K`, `L`, `t`, `α`, `k`, `η` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`; the field's
coefficients `ℓ¹` in each component.  No periodicity is needed: this term never differentiates in
position.  No smallness, no Gevrey, no `ε`.

## Fidelity

Blueprint item 19.26 of `_formalization/r10_physical_uniqueness.blueprint.md`; helper, no source
`label:`.
-/

namespace LandauDamping

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

namespace Limit

variable {d : ℕ}

noncomputable section

/-- **The background term at an arbitrary class member** — the field, along the free-transport
characteristic, against one velocity gradient.

Regime: every `d`, `K`, `L`, `t`, `α`, `k`, `η` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`; `g`
in `H^K_L`; the field's coefficients `ℓ¹` in each component. -/
theorem physCompetitorFamily_fieldDot_fderiv_velocity {K L : ℕ} (hK : 2 ≤ K)
    {W : LatticeVec d → ℂ} {b : MixedCoeffField d d} (t : ℝ)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : MemPhysHkEll K L g) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i))
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily
        (fun z v => ∑ j : Fin d,
          physicalField W b t (z + t • euclideanToX v) j
            * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) α k eta
      = shearDot t (bareFieldCoeff W b t) (gradVCoeff (physCompetitorFamily g) α) k eta := by
  classical
  set c : ℂ := ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i) with hc
  have hfun : (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial α v * ∑ j : Fin d,
          physicalField W b t (z + t • euclideanToX v) j
            * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ)))
      = fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) => ∑ j : Fin d,
          physicalField W b t (z + t • euclideanToX v) j
            * (CylinderFourier.velMonomial α v
              * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) := by
    funext z v
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hshear := physCoeff_physicalField_shearDot (W := W) (b := b) t
    (U := fun (j : Fin d) (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
      CylinderFourier.velMonomial α v * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ)))
    hE (fun j => integrable_physMoment_velocityDeriv hK hg hα hslack j) k eta
  have hfam : (fun (j : Fin d) (kk : LatticeVec d) (etaa : EuclideanSpace ℝ (Fin d)) =>
        c * physCoeff (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial α v
            * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) kk etaa)
      = gradVCoeff (physCompetitorFamily g) α := by
    funext j kk etaa
    have hleft : c * physCoeff (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial α v
            * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) kk etaa
        = physCompetitorFamily
            (fun z v => fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) α kk etaa := by
      rw [physCompetitorFamily_apply, hc]
      rfl
    rw [hleft, physCompetitorFamily_fderiv_velocity hK hg hα hslack j kk etaa]
  have hlhs : physCompetitorFamily
      (fun z v => ∑ j : Fin d,
        physicalField W b t (z + t • euclideanToX v) j
          * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) α k eta
      = c * physCoeff (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
          CylinderFourier.velMonomial α v * ∑ j : Fin d,
            physicalField W b t (z + t • euclideanToX v) j
              * fderiv ℝ (g z) v (EuclideanSpace.single j (1 : ℝ))) k eta := by
    rw [physCompetitorFamily_apply, hc]
    rfl
  rw [hlhs, hfun, hshear, mul_shearDot, hfam]

/-- **The background term at the equilibrium** (blueprint item 19.26).

The equilibrium is a class member by `Limit.memPhysHkEll_of_schwartz`, so this is the previous
theorem plus the landed relabelling `Limit.physCompetitorFamily_schwartz`.

Regime: every `d`, `K`, `L` with `2 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`; every Schwartz `f⁰`, every
`t`, `k`, `η`; the field's coefficients `ℓ¹` in each component. -/
theorem physCompetitorFamily_fieldDot_gradEquilibrium {K L : ℕ} (hK : 2 ≤ K)
    {W : LatticeVec d → ℂ} {b : MixedCoeffField d d} (t : ℝ)
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, α i))
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖bareFieldCoeff W b t l j‖)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily
        (fun z v => ∑ j : Fin d,
          physicalField W b t (z + t • euclideanToX v) j
            * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v
                (EuclideanSpace.single j (1 : ℝ))) α k eta
      = shearDot t (bareFieldCoeff W b t)
          (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α) k eta := by
  have hmem : MemPhysHkEll K L (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) :=
    memPhysHkEll_of_schwartz K L f0
  have hgen := physCompetitorFamily_fieldDot_fderiv_velocity (W := W) (b := b) hK t hmem hα
    hslack hE k eta
  rwa [physCompetitorFamily_schwartz f0] at hgen

end

end Limit

end LandauDamping
