import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentRep
import LandauDamping.Physical.CompetitorBracket
import LandauDamping.Physical.CompetitorFibre
import LandauDamping.Physical.CompetitorProfileClass
import LandauDamping.Physical.EquilibriumDilation

/-!
# Item 20.3 — the source's "with this initial datum" hypothesis, made physical

`Limit.EpsilonLimitEquationSetup.unique_against_unregClassOn_reduced` asks for its two coefficient
families to agree **at time zero**, as an equality of `Limit.MixedCoeffField`s.  A physical
competitor knows no such thing: what `cleanLD.tex` gives is that the two *functions* agree at time
zero, at every phase-space point.  This module turns the second into the first.

## The argument, and why it costs nothing

Write `g'(0) := Limit.physProfile f⁰ F 0` for the competitor's own profile at time zero.  From
`F 0 = D.classicalSolution 0` and the equilibrium's evaluated inversion
(`Limit.profileReconstruction_velocityDilate`, which carries exactly the `ν_d` that cancels
`Limit.EpsilonLimitEquationSetup.classicalSolution`'s `ν_d⁻¹`):

    g'(0)(z)(v) = ν_d⁻¹ · profileReconstruction (limitCoeffRep 0) z v .

Applying the analysis map to both sides and using item 19.10
(`Limit.physCoeff_profileReconstruction`) on the right gives the coefficient identity outright.

**The one hypothesis item 19.10 carries beyond Gevrey decay — `hsyn`, velocity-integrability of
the reconstructed fibres — is supplied by the competitor itself**, through the displayed identity:
`g'(0)` is a member of `Limit.MemPhysHkEll`, so each of its velocity fibres is integrable
(`Limit.integrable_fibre_of_memPhysHkEll`, at *every* position), and the identity transports that
to the reconstruction.  So `MATH-R8-velocity-integrability` is not invoked here and no new
deferral is incurred: the competitor pays for the constructed side's integrability.

## Main results

* `eq_of_isVelocityMomentFamilyOn_of_zero_eq` — two velocity-moment families with the same zeroth
  member agree on the whole retained range.  Elementary, and the reason the higher `α` cost no
  analysis.
* `PhysicalCompetitor.limitCoeffRep_zero_eq` — the `α = 0` identity.
* `PhysicalCompetitor.initial_coefficients_eq_of_physical_eq` — **item 20.3**, at every retained
  `α`.

## Interval and regime

Every `d`, `K`, `L` at the class floors, every `T ≥ 0`, every `D.T ≥ 0`, and every `q` with
`d < 2q ≤ 2⌊P.m⌋`; time zero only — the competitor's horizon and the setup's are unrelated
here.  No smallness and no Gevrey radius on the competitor side — the Gevrey decay used is
the `ε`-limit's own, which is landed.

## Fidelity

Helper; no source label.  Blueprint item 20.3 of
`_formalization/r10_physical_uniqueness.blueprint.md`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Velocity-moment families are determined by their zeroth member -/

/-- **A velocity-moment family is determined by its zeroth member**, on the range where the naming
identity holds.

`Limit.IsVelocityMomentFamilyOn` says `∂_ζ^α (a 0 k ∘ xToEuclidean) = i^{|α|}·(a α k ∘
xToEuclidean)`; two families with the same zeroth member therefore have the same left-hand side at
every `α`, and `i^{|α|} ≠ 0` cancels.  `Limit.xToEuclidean` is a bijection, so the conclusion is an
equality of coefficient fields rather than of their restrictions.

Regime: every `d`, every retained range; no analysis. -/
theorem eq_of_isVelocityMomentFamilyOn_of_zero_eq {S : Finset (Fin d → ℕ)}
    {a b : (Fin d → ℕ) → MixedCoeffField d d}
    (ha : IsVelocityMomentFamilyOn S a) (hb : IsVelocityMomentFamilyOn S b)
    (h0 : a 0 = b 0) {α : Fin d → ℕ} (hα : α ∈ S) :
    a α = b α := by
  classical
  funext k eta
  have hA := ha α hα k
  have hB := hb α hα k
  have hzero : (fun ζ : X d => a 0 k (xToEuclidean ζ))
      = fun ζ : X d => b 0 k (xToEuclidean ζ) := by
    rw [h0]
  rw [hzero] at hA
  have hfun : (fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i) * b α k (xToEuclidean ζ) := by
    rw [← hA, hB]
  have hpt := congrFun hfun (euclideanToX eta)
  rw [xToEuclidean_euclideanToX] at hpt
  have hI : (Complex.I : ℂ) ^ (∑ i, α i) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  exact mul_left_cancel₀ hI hpt

/-! ## The reconstruction identity at time zero -/

/-- **The competitor's profile at time zero is the `ε`-limit's reconstruction, rescaled.**

    physProfile f⁰ F 0 z v = ν_d⁻¹ · profileReconstruction (limitCoeffRep 0) z v .

The free-transport shift is trivial at `t = 0`, and the equilibrium summand cancels exactly:
`Limit.EpsilonLimitEquationSetup.classicalSolution` carries `ν_d⁻¹` and
`Limit.profileReconstruction_velocityDilate` carries `ν_d`.  **That cancellation is the whole
content of instantiating the public assembly at `Limit.velocityDilate f⁰`** rather than at `f⁰`.

Regime: every `d`, every `z`, `v`; only `hF0` and the equilibrium identification are used. -/
theorem physProfile_zero_eq_profileReconstruction {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P)
    {g0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hDf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz (velocityDilate g0))
    (hF0 : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)), F 0 x v = D.classicalSolution 0 x v)
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    physProfile g0 F 0 z v
      = ((fourierModeNormalization d : ℂ))⁻¹
          * profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep 0) z v := by
  have hnu : (fourierModeNormalization d : ℂ) ≠ 0 := fourierModeNormalization_ne_zero_complex d
  have hshift : (0 : ℝ) • euclideanToX v = (0 : X d) := zero_smul _ _
  have hlhs : physProfile g0 F 0 z v = F 0 z v - g0 v := by
    rw [physProfile_def, hshift, add_zero]
  have hequil : profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) v
      = (fourierModeNormalization d : ℂ) * g0 v := by
    rw [hDf0]
    exact profileReconstruction_velocityDilate g0 (0 : X d) v
  have hrhs : D.classicalSolution 0 z v
      = g0 v + ((fourierModeNormalization d : ℂ))⁻¹
          * profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep 0) z v := by
    rw [EpsilonLimitEquationSetup.classicalSolution, hshift, sub_zero, hequil, mul_add,
      ← mul_assoc, inv_mul_cancel₀ hnu, one_mul]
  rw [hlhs, hF0 z v, hrhs]
  ring

/-! ## The coefficient identity at time zero -/

/-- **The zeroth coefficient of the `ε`-limit is the competitor's own**, at time zero.

Item 19.10 (`Limit.physCoeff_profileReconstruction`) inverts the constructed side; its `hsyn`
hypothesis is discharged from the competitor's class membership through the identity of
`Limit.physProfile_zero_eq_profileReconstruction`, so the register entry
`MATH-R8-velocity-integrability` is **not** invoked.

Regime: every `d`, `K`, `L` at the class floors, `0 ≤ T`, `0 ≤ D.T`.  The two horizons are
independent: only time zero is read on either side. -/
theorem PhysicalCompetitor.limitCoeffRep_zero_eq {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {g0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (H : PhysicalCompetitor W T K L n0 g0 F)
    (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) (hT0 : 0 ≤ T)
    (hDT0 : 0 ≤ D.toEpsilonLimitSetup.T)
    (hDf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz (velocityDilate g0))
    (hF0 : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)), F 0 x v = D.classicalSolution 0 x v) :
    D.toEpsilonLimitSetup.limitCoeffRep 0 = physCompetitorFamily (physProfile g0 F 0) 0 := by
  classical
  have hK : 5 * d + 6 ≤ K := by rwa [physClassFloorK] at hKf
  have hLnat : 2 * d + 4 ≤ L := by rwa [physClassFloorL] at hLf
  have hnu : (fourierModeNormalization d : ℂ) ≠ 0 := fourierModeNormalization_ne_zero_complex d
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := ⟨le_rfl, hDT0⟩
  have htIcc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT0⟩
  -- the competitor's profile is in the class, and periodic
  have hclass : MemPhysHkEll K L (physProfile g0 F 0) := H.memPhysHkEll_physProfile htIcc
  have hper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun x : X d => physProfile g0 F 0 x v := H.periodicX2pi_physProfile 0
  -- the reconstruction identity
  have hkey := physProfile_zero_eq_profileReconstruction D hDf0 hF0
  -- `hsyn` for the constructed side, from the competitor's own fibre integrability
  have hsyn : ∀ z : X d, Integrable
      (velocitySynthesis (latticeProfile (D.toEpsilonLimitSetup.limitCoeffRep 0) z)) volume := by
    intro z
    have hfib : Integrable (physProfile g0 F 0 z) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      integrable_fibre_of_memPhysHkEll (d + 1) (by omega) (by omega) (by omega) (by omega)
        hper hclass z
    have hfun : (fun v : EuclideanSpace ℝ (Fin d) =>
          velocitySynthesis (latticeProfile (D.toEpsilonLimitSetup.limitCoeffRep 0) z) v)
        = fun v : EuclideanSpace ℝ (Fin d) =>
            (fourierModeNormalization d : ℂ) * physProfile g0 F 0 z v := by
      funext v
      rw [← profileReconstruction_def, hkey z v, ← mul_assoc, mul_inv_cancel₀ hnu, one_mul]
    rw [show (velocitySynthesis (latticeProfile (D.toEpsilonLimitSetup.limitCoeffRep 0) z))
        = fun v : EuclideanSpace ℝ (Fin d) =>
            (fourierModeNormalization d : ℂ) * physProfile g0 F 0 z v from hfun]
    exact hfib.const_mul _
  -- item 19.10 on the constructed side
  have hgev := D.toEpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep ht0
  have hinv : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      physCoeff (profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep 0)) k eta
        = D.toEpsilonLimitSetup.limitCoeffRep 0 k eta := fun k eta =>
    physCoeff_profileReconstruction hgev hsyn k eta
  -- the analysis map of the competitor's profile
  have hcoeff : ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      physCoeff (physProfile g0 F 0) k eta
        = ((fourierModeNormalization d : ℂ))⁻¹ * D.toEpsilonLimitSetup.limitCoeffRep 0 k eta := by
    intro k eta
    have hfun : physProfile g0 F 0
        = fun z v => ((fourierModeNormalization d : ℂ))⁻¹
            * profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep 0) z v := by
      funext z v
      exact hkey z v
    rw [hfun, physCoeff_const_mul, hinv k eta]
  funext k eta
  rw [physCompetitorFamily_zero]
  show D.toEpsilonLimitSetup.limitCoeffRep 0 k eta
      = ((fourierModeNormalization d : ℝ) : ℂ) * physCoeff (physProfile g0 F 0) k eta
  rw [hcoeff k eta, ← mul_assoc, mul_inv_cancel₀ hnu, one_mul]

/-- **Item 20.3 — the source's initial-datum hypothesis becomes the assembly's.**

From `F(0) = D.classicalSolution(0)` at every phase-space point, the two coefficient families agree
at time zero on the whole retained moment range.  The `α = 0` case is the analysis map applied to
both sides; the higher `α` follow from the two naming identities
(`Limit.isVelocityMomentFamilyOn_physCompetitorFamily` on the competitor's side, the `ε`-limit's
own on the other) with **no further analysis**, by
`Limit.eq_of_isVelocityMomentFamilyOn_of_zero_eq`.

Regime: every `d`, `K`, `L` at the class floors, `0 ≤ T`, `0 ≤ D.T`, `d < 2q ≤ 2⌊P.m⌋`, every
retained `α`. -/
theorem PhysicalCompetitor.initial_coefficients_eq_of_physical_eq {P : LDParameters d}
    (D : EpsilonLimitEquationSetup P) {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ} {n q : ℕ}
    {g0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (H : PhysicalCompetitor W T K L n0 g0 F)
    (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) (hT0 : 0 ≤ T)
    (hDT0 : 0 ≤ D.toEpsilonLimitSetup.T)
    (hDf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz (velocityDilate g0))
    (hF0 : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)), F 0 x v = D.classicalSolution 0 x v)
    (hq : d < 2 * q) (hq0 : q ≤ Nat.floor P.m)
    (hvelD : IsVelocityMomentFamilyOn (multiIndexLeDeg d n)
      (fun alpha => D.toEpsilonLimitSetup.limitMomentRep alpha 0))
    (hvelV : IsVelocityMomentFamilyOn (multiIndexLeDeg d n)
      (physCompetitorFamily (physProfile g0 F 0))) :
    ∀ alpha ∈ multiIndexLeDeg d n,
      D.toEpsilonLimitSetup.limitMomentRep alpha 0
        = physCompetitorFamily (physProfile g0 F 0) alpha := by
  intro alpha halpha
  have ht0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := ⟨le_rfl, hDT0⟩
  have hzero : D.toEpsilonLimitSetup.limitMomentRep 0 0
      = physCompetitorFamily (physProfile g0 F 0) 0 := by
    rw [D.toEpsilonLimitSetup.limitMomentRep_zero hq hq0 ht0]
    exact H.limitCoeffRep_zero_eq D hKf hLf hT0 hDT0 hDf0 hF0
  exact eq_of_isVelocityMomentFamilyOn_of_zero_eq hvelD hvelV hzero halpha

end

end Limit

end LandauDamping
