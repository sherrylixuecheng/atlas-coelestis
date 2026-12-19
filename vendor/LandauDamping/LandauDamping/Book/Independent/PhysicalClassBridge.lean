import LandauDamping.Book.Independent.PhysicalCompetitor
import LandauDamping.Physical.MomentSobolev

/-!
# Bridge from the independent physical class to the project class

The two sides use the same box, moments, derivative orders, and `L²` norms.  The only syntactic
difference is how the finite multi-index set is constructed; extensionality identifies it.
-/

namespace LandauDamping

open MeasureTheory

namespace IndepMV

variable {d : ℕ}

theorem multiIdx_eq_multiIndexLeDeg (d L : ℕ) :
    multiIdx d L = MultiIndex.multiIndexLeDeg d L := by
  classical
  ext alpha
  simp [MultiIndex.mem_multiIndexLeDeg]

theorem physicalMeasure_eq_physProdMeasure (d : ℕ) :
    physicalMeasure d = Limit.physProdMeasure d := by
  rfl

theorem physicalMoment_eq_physMoment (alpha : Fin d → ℕ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    physicalMoment alpha u = Limit.physMoment alpha u := by
  funext p
  simp only [physicalMoment, Limit.physMoment, velMonomial, CylinderFourier.velMonomial]
  push_cast
  rfl

theorem memPhysicalHkEll_iff (K L : ℕ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    MemPhysicalHkEll K L u ↔ Limit.MemPhysHkEll K L u := by
  rw [MemPhysicalHkEll, Limit.MemPhysHkEll, multiIdx_eq_multiIndexLeDeg]
  simp only [physicalMeasure_eq_physProdMeasure, physicalMoment_eq_physMoment]

theorem physicalHkEllNorm_eq_physHkEllNorm (K L : ℕ)
    (u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    physicalHkEllNorm K L u = Limit.physHkEllNorm K L u := by
  rw [physicalHkEllNorm, Limit.physHkEllNorm, multiIdx_eq_multiIndexLeDeg]
  simp only [physicalMeasure_eq_physProdMeasure, physicalMoment_eq_physMoment]

/-- Independent trajectory membership is exactly the project's physical-class licence. -/
theorem PhysicalHkEllTrajectory.limit_mem_class {K L : ℕ} {I : Set ℝ}
    (H : PhysicalHkEllTrajectory (d := d) K L I) {t : ℝ} (ht : t ∈ I) :
    Limit.MemPhysHkEll K L (H.toFun t) :=
  (memPhysicalHkEll_iff K L (H.toFun t)).1 (H.continuous_class.1 t ht)

/-- The independently derived scalar continuity transports to the project's displayed norm. -/
theorem PhysicalHkEllTrajectory.limit_norm_continuous {K L : ℕ} {I : Set ℝ}
    (H : PhysicalHkEllTrajectory (d := d) K L I) :
    ContinuousOn (fun t => Limit.physHkEllNorm K L (H.toFun t)) I := by
  simpa only [← physicalHkEllNorm_eq_physHkEllNorm] using
    H.continuous_class.norm_continuous

end IndepMV

end LandauDamping
