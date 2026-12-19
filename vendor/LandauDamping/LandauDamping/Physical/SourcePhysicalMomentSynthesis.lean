import LandauDamping.Book.Independent.SourceSynthesisShear
import LandauDamping.Book.Independent.ScatteringMoments
import LandauDamping.Limit.SourceApproximation.PhysicalMoments
import LandauDamping.Physical.IndependentEquilibriumInput

/-! # Physical moment synthesis for the constructed global solution -/

namespace LandauDamping

open CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox
open MeasureTheory

noncomputable section

variable {d : ℕ}

/-- A velocity synthesis lifts to mixed synthesis when its coefficient is supported at spatial
mode zero. -/
theorem IndepMV.isMixedSynthesis_of_zeroMode
    (a : MixedCoeffField d d) (g u : EuclideanSpace ℝ (Fin d) → ℂ)
    (hzero : ∀ k : LatticeVec d, k ≠ 0 → ∀ eta, a k eta = 0)
    (h0 : a 0 = g) (hsynth : IndepMV.IsVelSynthesis g u) :
    IndepMV.IsMixedSynthesis a (fun _ v => u v) := by
  intro x v
  change u v = _
  rw [hsynth v]
  rw [tsum_eq_single (0 : LatticeVec d)]
  · rw [h0]
    simp [posChar]
  · intro k hk
    have ha : (fun eta => a k eta * velChar eta v) =
        (0 : EuclideanSpace ℝ (Fin d) → ℂ) := by
      funext eta
      simp [hzero k hk eta]
    simp [ha]

namespace Limit

/-- The internal full-solution moment field: the equilibrium zero-mode family plus the global
profile moment pulled through the free-transport shear. -/
def SourceConstruction.fullInternalMomentCoeff {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W f0 EC KF epsStar u) (t : ℝ)
    (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  fun k eta => analyticMomentFamilyOfSchwartz f0 alpha k eta +
    R.H.globalMomentRep alpha t k (eta + t • latticeToEuclidean k)

/-- The independent source coefficient of a physical moment of the full solution.  The degree
sign converts the construction's internal derivative convention to source inverse synthesis. -/
def SourceConstruction.fullPhysicalMomentCoeff {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W f0 EC KF epsStar u) (t : ℝ)
    (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  IndepMV.physicalMomentCoeff (R.fullInternalMomentCoeff t) alpha

theorem SourceConstruction.fullPhysicalMomentCoeff_apply {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W f0 EC KF epsStar u) (t : ℝ)
    (alpha : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    R.fullPhysicalMomentCoeff t alpha k eta =
      (-1 : ℂ) ^ (∑ i, alpha i) *
        (analyticMomentFamilyOfSchwartz f0 alpha k eta +
          R.H.globalMomentRep alpha t k (eta + t • latticeToEuclidean k)) := rfl

/-- At degree zero the full physical family uses the exact pointwise coefficient representative
read by the PDE and field, rather than merely an a.e.-equal `L²` representative. -/
theorem SourceConstruction.fullPhysicalMomentCoeff_zero {P : LDParameters d}
    {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz f0)}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W f0 EC KF epsStar u) (t : ℝ) :
    R.fullPhysicalMomentCoeff t 0 = fun k eta =>
      analyticMomentFamilyOfSchwartz f0 0 k eta +
        R.H.globalCoeff t k (eta + t • latticeToEuclidean k) := by
  funext k eta
  simp [SourceConstruction.fullPhysicalMomentCoeff,
    SourceConstruction.fullInternalMomentCoeff, IndepMV.physicalMomentCoeff,
    GlobalEquationFamily.globalCoeff]

end Limit

end

end LandauDamping
