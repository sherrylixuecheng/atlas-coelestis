import LandauDamping.Limit.Profile.Unreg

/-!
# Finite-moment unregularized profile solutions

This is the solution interface selected for the P15 epsilon limit.  It mirrors
`RegProfileSolution`: coefficient fields remain available as a total Lean function for convenient
algebra, but the velocity-moment naming identities and evolution equation are asserted only on the
finite range `|alpha| <= floor P.m` controlled by the estimates.

The truncation concerns the velocity-moment hierarchy, not spatial regularity.  In particular it
does not describe the resulting solution as distributional or nonsmooth in space.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- An unregularized profile solution with the finite velocity-moment hierarchy controlled by
`P.m`. -/
structure FiniteMomentUnregProfileSolution (P : LDParameters d) (W : LatticeVec d → ℂ) where
  /-- The coefficient family; only the retained moments carry semantic obligations. -/
  a : ℝ → (Fin d → ℕ) → MixedCoeffField d d
  /-- The spatially homogeneous equilibrium moments. -/
  f0 : (Fin d → ℕ) → MixedCoeffField d d
  /-- The equilibrium has its full, fixed velocity-moment interpretation. -/
  hf0vel : IsVelocityMomentFamily f0
  /-- Spatial homogeneity of the equilibrium. -/
  hf0hom : ∀ (alpha : Fin d → ℕ) (k : LatticeVec d), k ≠ 0 → ∀ eta, f0 alpha k eta = 0
  /-- The solution moments are named on the retained finite range. -/
  hvel : ∀ t : ℝ,
    IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) (a t)
  /-- Measurability of every retained coefficient; the total family is kept measurable to make
  zero extension outside the retained range harmless. -/
  hmeas : ∀ (t : ℝ) (alpha : Fin d → ℕ),
    AEStronglyMeasurable (mixedCoeffUncurry (a t alpha)) (coeffMeasure d d)
  /-- The unregularized moment equation on the retained finite range. -/
  heqn : ∀ t : ℝ, 0 ≤ t → ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
    HasDerivAt (fun s => a s alpha k eta)
      (-(shearDot t (bareFieldCoeff W (a t 0) t) (gradVCoeff f0 alpha)) k eta
        - unregQuad W t (a t) alpha k eta) t

/-- Every all-moment unregularized solution restricts to the finite-moment interface. -/
def UnregProfileSolution.toFiniteMoment (P : LDParameters d) (W : LatticeVec d → ℂ)
    (U : UnregProfileSolution P W) : FiniteMomentUnregProfileSolution P W where
  a := U.a
  f0 := U.f0
  hf0vel := U.hf0vel
  hf0hom := U.hf0hom
  hvel := fun t => isVelocityMomentFamilyOn_of_full _ (U.hvel t)
  hmeas := U.hmeas
  heqn := fun t ht alpha _halpha k eta => U.heqn t ht alpha k eta

end

end Limit

end LandauDamping
