import LandauDamping.Physical.ProfileBracket
import LandauDamping.Physical.CompetitorProfileClass
import LandauDamping.Physical.CompetitorBackground

/-!
# The competitor's profile derivative, and what its coefficient family is

`Limit.hasDerivAt_physProfile_of_competitor_fderiv` says the competitor's profile satisfies a pure
time ODE whose right-hand side is the field against `∂_v F`.  This module names that right-hand
side as a function of `(z, v)` — `Limit.dsProfile` — and proves the one identity Layer D's
left-hand side is for:

    physCompetitorFamily (dsProfile f⁰ F s) α k η
      = −(shearDot s 𝓔(s) (gradVCoeff f̂⁰ α)) k η − unregQuad W s (a s) α k η ,

i.e. **the right-hand side of `eq:unreg-profile` at the competitor, in the competitor's own
vocabulary and with no coefficient-space hypothesis left over.**

## What the proof is

Three landed identifications and one new chain rule meet here, and nothing else happens:

* `Limit.physFieldOfDensity_competitor` — the competitor's own electric field **is** the
  coefficient machinery's `Limit.physicalField` at its own family;
* `Limit.dtBracket_physProfile` (`Physical/ProfileBracket.lean`) — the velocity gradient of `F`
  along the characteristic splits as `𝒟ₜ` of the profile plus the equilibrium's own gradient;
* `Limit.physCompetitorFamily_fieldDot_dtBracket_unregQuad` — the `𝒟ₜ` half is `Limit.unregQuad`;
* `Limit.physCompetitorFamily_fieldDot_gradEquilibrium` — the equilibrium half is the background
  `shearDot`, read at `Limit.velocityDilate f⁰` (amendment A10′).

The only bookkeeping is that `Limit.physCoeff` is additive **only** on jointly integrable profiles,
so both halves are exhibited as integrable before they are separated
(`Limit.integrable_tsum_latticeCharShear_mul` per component, then `integrable_finset_sum`).

## What this module does *not* do

It says nothing about `s ↦ a s α k η` being differentiable: `Limit.dsProfile` is the derivative of
the **profile**, fibre by fibre in `(z, v)`, and transporting that through the two integrals is the
FTC–Fubini step (`MATH-R10-time-derivative-route`), which lives downstream.  What is established
here is that *if* the coefficient's derivative is the coefficient of the profile's derivative, then
it is `eq:unreg-profile`'s right-hand side.

## Regime

Every `d`, `K`, `L`, `T`, `s ∈ (0, T)`, `α` with `2 ≤ K`, `|α| ≤ L`, the Cauchy–Schwarz slack
`d < 2(L − |α|)` and `d < 2L`; every `k`, `η`.  The field's coefficients are `ℓ¹` in each
component — discharged at the competitor by
`Limit.PhysicalCompetitor.summable_norm_bareFieldCoeff`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Blueprint items 19.24 and 19.30's algebraic half
(`_formalization/r10_physical_uniqueness.blueprint.md`); helpers, no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The profile's time derivative, as a profile -/

/-- **The time derivative of the competitor's profile**, as a function of `(z, v)` at a fixed time.

Total, like every derivative in this development: `deriv` is junk (`0`) off the open horizon, and
`Limit.hasDerivAt_physProfile_dsProfile` is what says it is the honest derivative there. -/
def dsProfile (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (s : ℝ) :
    X d → EuclideanSpace ℝ (Fin d) → ℂ :=
  fun z v => deriv (fun σ : ℝ => physProfile f0 F σ z v) s

theorem dsProfile_def (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ) (s : ℝ) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    dsProfile f0 F s z v = deriv (fun σ : ℝ => physProfile f0 F σ z v) s := rfl

/-- **`Limit.dsProfile` is the honest derivative on the open horizon.** -/
theorem hasDerivAt_physProfile_dsProfile {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun σ : ℝ => physProfile f0 F σ z v) (dsProfile f0 F s z v) s := by
  have h := hasDerivAt_physProfile_of_competitor_fderiv H hs z v
  rw [dsProfile_def, h.deriv]
  exact h

/-! ## The derivative, split along the equilibrium -/

/-- **The profile's time derivative, split into its two physical halves.**

    ∂_s g(s, z, v) = −∑_j E(s, z + s·v)_j·(𝒟ₛ g(s))_j(z, v)
                     − ∑_j E(s, z + s·v)_j·∂_{v_j}f⁰(v) ,

with `E` the competitor's own field rewritten as the machinery's `Limit.physicalField` at the
competitor's own coefficient family.  The split is the chain rule
`Limit.dtBracket_physProfile` applied inside the finite `j`-sum.

Regime: every `d`, `K`, `L`, `T`, `s ∈ (0, T)`, `z`, `v`; `d < 2L`. -/
theorem dsProfile_eq_bracket_add_equilibrium {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hL : d < 2 * L) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T) (z : X d)
    (v : EuclideanSpace ℝ (Fin d)) :
    dsProfile f0 F s z v
      = -((∑ j : Fin d,
            physicalField W (physCompetitorFamily (physProfile f0 F s) 0) s
                (z + s • euclideanToX v) j * dtBracket s j (physProfile f0 F s) z v)
          + ∑ j : Fin d,
            physicalField W (physCompetitorFamily (physProfile f0 F s) 0) s
                (z + s • euclideanToX v) j
              * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v
                  (EuclideanSpace.single j (1 : ℝ))) := by
  classical
  obtain ⟨Lf, hF, hderiv⟩ := hasDerivAt_physProfile_of_competitor H hs z v
  have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
  -- the field bridge
  have hfield : ∀ j : Fin d,
      physFieldOfDensity W (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F s y w) - n0)
          (z + s • euclideanToX v) j
        = physicalField W (physCompetitorFamily (physProfile f0 F s) 0) s
            (z + s • euclideanToX v) j := fun j =>
    physFieldOfDensity_competitor H hL hsIcc (z + s • euclideanToX v) j
  -- the chain rule
  have hchain : ∀ j : Fin d,
      Lf ((0 : ℝ), (0 : X d), EuclideanSpace.single j (1 : ℝ))
        = dtBracket s j (physProfile f0 F s) z v
          + fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v
              (EuclideanSpace.single j (1 : ℝ)) := by
    intro j
    have h := dtBracket_physProfile (F := F) (Lf := Lf) f0 hF j
    rw [h]
    ring
  rw [dsProfile_def, hderiv.deriv, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hfield j, hchain j]
  ring

/-! ## The coefficient of the derivative -/

/-- Each half of the split is jointly integrable, so `Limit.physCoeff` may be separated over it.
Stated for an arbitrary jointly integrable factor family, which is how both halves use it. -/
theorem integrable_physMoment_fieldDot {W : LatticeVec d → ℂ} {b : MixedCoeffField d d} (s : ℝ)
    {α : Fin d → ℕ} {U : Fin d → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖bareFieldCoeff W b s l j‖)
    (hU : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * U j p.1 p.2) (physProdMeasure d)) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * ∑ j : Fin d,
        physicalField W b s (p.1 + s • euclideanToX p.2) j * U j p.1 p.2)
      (physProdMeasure d) := by
  classical
  have hpiece : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      physicalField W b s (p.1 + s • euclideanToX p.2) j
        * (CylinderFourier.velMonomial α p.2 * U j p.1 p.2)) (physProdMeasure d) := by
    intro j
    have hfield : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          physicalField W b s (p.1 + s • euclideanToX p.2) j
            * (CylinderFourier.velMonomial α p.2 * U j p.1 p.2))
        = fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (∑' l : LatticeVec d,
            bareFieldCoeff W b s l j * latticeChar l (p.1 + s • euclideanToX p.2))
              * (CylinderFourier.velMonomial α p.2 * U j p.1 p.2) := rfl
    rw [hfield]
    exact integrable_tsum_latticeCharShear_mul
      (u := fun z v => CylinderFourier.velMonomial α v * U j z v) s (hE j) (hU j)
  have hsum : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ∑ j : Fin d, physicalField W b s (p.1 + s • euclideanToX p.2) j
        * (CylinderFourier.velMonomial α p.2 * U j p.1 p.2)) (physProdMeasure d) :=
    integrable_finsetSum Finset.univ fun j _ => hpiece j
  refine hsum.congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The abstract split.**  At an arbitrary class member `g`, an arbitrary field coefficient `b`
and an arbitrary profile `D` that is *pointwise* the negative of the two field terms, the
competitor's family of `D` is `eq:unreg-profile`'s right-hand side.

Stated at genuinely abstract `g`, `b`, `D` rather than at the competitor's own objects: the two
landed identifications it chains are each stated that way, and keeping the hypothesis pointwise
(`hD`) is what lets the caller supply
`Limit.dsProfile_eq_bracket_add_equilibrium` without any unfolding.

Regime: every `d`, `K`, `L`, `s`, `α` with `2 ≤ K`, `|α| ≤ L`, `d < 2(L − |α|)`; `g` `2π`-periodic
in position and in `H^K_L`; `b`'s field coefficients `ℓ¹` in each component. -/
theorem physCompetitorFamily_of_fieldDot_split {K L : ℕ} (hK : 2 ≤ K)
    {W : LatticeVec d → ℂ} {b : MixedCoeffField d d} (s : ℝ)
    {g : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => g x v)
    (hg : MemPhysHkEll K L g) (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖bareFieldCoeff W b s l j‖)
    {D : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hD : ∀ (z : X d) (v : EuclideanSpace ℝ (Fin d)), D z v
      = -((∑ j : Fin d,
            physicalField W b s (z + s • euclideanToX v) j * dtBracket s j g z v)
          + ∑ j : Fin d, physicalField W b s (z + s • euclideanToX v) j
              * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v
                  (EuclideanSpace.single j (1 : ℝ))))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily D α k eta
      = -(shearDot s (bareFieldCoeff W b s)
            (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α)) k eta
        - shearDot s (bareFieldCoeff W b s) (dtMoment s (physCompetitorFamily g) α) k eta := by
  classical
  have hf0mem : MemPhysHkEll K L (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) :=
    memPhysHkEll_of_schwartz K L f0
  -- both halves are integrable against the velocity weight
  have hAint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * ∑ j : Fin d,
        physicalField W b s (p.1 + s • euclideanToX p.2) j * dtBracket s j g p.1 p.2)
      (physProdMeasure d) :=
    integrable_physMoment_fieldDot (U := fun (j : Fin d) => dtBracket s j g) s hE
      (fun j => integrable_physMoment_dtBracket hK hg hα hslack s j)
  have hBint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * ∑ j : Fin d,
        physicalField W b s (p.1 + s • euclideanToX p.2) j
          * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) p.2
              (EuclideanSpace.single j (1 : ℝ))) (physProdMeasure d) := by
    refine integrable_physMoment_fieldDot
      (U := fun (j : Fin d) (_ : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v (EuclideanSpace.single j (1 : ℝ)))
      s hE (fun j => ?_)
    exact integrable_physMoment_velocityDeriv (K := K) (L := L)
      (g := fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v) hK hf0mem hα hslack j
  -- the pointwise split, moved under the velocity weight
  have hfun : (fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial α v * D z v)
      = fun (z : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        (-1 : ℂ) * ((CylinderFourier.velMonomial α v * ∑ j : Fin d,
              physicalField W b s (z + s • euclideanToX v) j * dtBracket s j g z v)
          + CylinderFourier.velMonomial α v * ∑ j : Fin d,
              physicalField W b s (z + s • euclideanToX v) j
                * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v
                    (EuclideanSpace.single j (1 : ℝ))) := by
    funext z v
    rw [hD z v]
    ring
  have hcoeff : physMomentCoeff D α k eta
      = (-1 : ℂ) * (physMomentCoeff (fun z v => ∑ j : Fin d,
              physicalField W b s (z + s • euclideanToX v) j * dtBracket s j g z v) α k eta
          + physMomentCoeff (fun z v => ∑ j : Fin d,
              physicalField W b s (z + s • euclideanToX v) j
                * fderiv ℝ (fun w : EuclideanSpace ℝ (Fin d) => f0 w) v
                    (EuclideanSpace.single j (1 : ℝ))) α k eta) := by
    rw [physMomentCoeff, physMomentCoeff, physMomentCoeff, hfun, physCoeff_const_mul,
      physCoeff_add hAint hBint]
  -- the two landed identifications
  have hAfam := physCompetitorFamily_fieldDot_dtBracket (K := K) (L := L) hK (W := W) (b := b) s
    hper hg hα hslack hE k eta
  have hBfam := physCompetitorFamily_fieldDot_gradEquilibrium (K := K) (L := L) hK (W := W)
    (b := b) s f0 hα hslack hE k eta
  rw [physCompetitorFamily_apply] at hAfam hBfam ⊢
  rw [hcoeff]
  linear_combination -hAfam - hBfam

/-- **The competitor's family of the profile's time derivative is `eq:unreg-profile`'s right-hand
side** — blueprint items 19.24/19.30's algebraic half.

    physCompetitorFamily (dsProfile f⁰ F s) α k η
      = −(shearDot s 𝓔(s) (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f⁰)) α)) k η
        − unregQuad W s (physCompetitorFamily (physProfile f⁰ F s)) α k η .

Regime: every `d`, `K`, `L`, `T`, `s ∈ (0, T)`, `k`, `η`, and `α` with `2 ≤ K`, `|α| ≤ L`,
`d < 2(L − |α|)` and `d < 2L`; the field's coefficients `ℓ¹` in each component. -/
theorem physCompetitorFamily_dsProfile {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hLd : d < 2 * L) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) T)
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (hE : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      ‖bareFieldCoeff W (physCompetitorFamily (physProfile f0 F s) 0) s l j‖)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily (dsProfile f0 F s) α k eta
      = -(shearDot s (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F s) 0) s)
            (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α)) k eta
        - unregQuad W s (physCompetitorFamily (physProfile f0 F s)) α k eta := by
  have hsIcc : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le⟩
  exact physCompetitorFamily_of_fieldDot_split (K := K) (L := L) hK s
    (H.periodicX2pi_physProfile s) (H.memPhysHkEll_physProfile hsIcc) f0 hα hslack hE
    (fun z v => dsProfile_eq_bracket_add_equilibrium H hLd hs z v) k eta

end

end Limit

end LandauDamping
