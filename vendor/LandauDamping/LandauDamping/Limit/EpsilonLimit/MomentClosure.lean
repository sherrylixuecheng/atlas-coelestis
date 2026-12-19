import LandauDamping.Limit.EpsilonLimit.Family

/-!
# P15 Layer E — closed retained velocity-moment relation

At the top retained order, convergence is in weighted `L²`; it does not justify applying Lean's
pointwise `fderiv` to an arbitrary representative.  The correct completed relation is therefore
the norm closure of the smooth retained moment families.  This is the Sobolev closure of the
classical identities, expressed directly on the complete carrier and without choosing pointwise
values of top-order derivatives.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Filter MeasureTheory MultiIndex Set
open scoped Topology

noncomputable section

variable {d : ℕ}

/-- Carrier points represented by a classically named retained velocity-moment family. -/
def NamedRetainedXlow (P : LDParameters d) (q : ℝ) : Set (XlowLp P) :=
  {u | ∃ (a : (Fin d → ℕ) → MixedCoeffField d d)
      (hmeas : ∀ alpha,
        AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
      (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a alpha)) ≠ ⊤),
      IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) a ∧
        u = xlowLpOf P q a hmeas hfin}

/-- The completed finite velocity-moment naming relation. -/
def IsClosedVelocityMomentFamily (P : LDParameters d) (q : ℝ) (u : XlowLp P) : Prop :=
  u ∈ closure (NamedRetainedXlow P q)

/-- A classical retained moment family belongs to the completed naming relation. -/
theorem isClosedVelocityMomentFamily_of_classical (P : LDParameters d) (q : ℝ)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (a alpha)) (coeffMeasure d d))
    (hfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (a alpha)) ≠ ⊤)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) a) :
    IsClosedVelocityMomentFamily P q (xlowLpOf P q a hmeas hfin) := by
  exact subset_closure ⟨a, hmeas, hfin, hvel, rfl⟩

/-- The canonical epsilon limit satisfies the completed retained velocity-moment relation. -/
theorem EpsilonLimitSetup.limitCurve_isClosedVelocityMomentFamily {P : LDParameters d}
    (D : EpsilonLimitSetup P) (t : Set.Icc (0 : ℝ) D.T) :
    IsClosedVelocityMomentFamily P D.q0 (D.limitCurve t) := by
  apply mem_closure_of_tendsto
    (regXlowPoint_tendsto_limit P D.S D.C D.L D.hf0 D.henergy D.hT0 D.hconst D.hdata t)
  filter_upwards [self_mem_nhdsWithin] with eps heps
  refine ⟨(D.S eps).a t, (D.S eps).hmeas t,
    (fun alpha halpha => (D.C eps heps).hfinXlow t.property halpha),
    (D.S eps).hvel t, ?_⟩
  exact regXlowPoint_of_pos P D.S D.C t t.property heps

end

end Limit

end LandauDamping
