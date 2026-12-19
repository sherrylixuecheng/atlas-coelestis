import LandauDamping.Book.Independent.PhysicalClass

/-! # Differences in the independent physical class -/

namespace LandauDamping.IndepMV

open MeasureTheory
open scoped ContDiff

variable {d : ℕ}

/-- Velocity moments preserve finite smoothness. -/
theorem contDiff_physicalMoment {K : ℕ}
    {u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞) (Function.uncurry u))
    (alpha : Fin d → ℕ) : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞) (physicalMoment alpha u) := by
  have hp : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) =>
        ((velMonomial alpha p.2 : ℝ) : ℂ)) := by
    have hr : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
        (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) => velMonomial alpha p.2) := by
      unfold velMonomial
      fun_prop
    exact Complex.ofRealCLM.contDiff.comp hr
  exact hp.mul hu

/-- Taking a physical velocity moment is linear under subtraction. -/
theorem physicalMoment_sub (alpha : Fin d → ℕ)
    (u w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    physicalMoment alpha (fun x v => u x v - w x v) =
      physicalMoment alpha u - physicalMoment alpha w := by
  funext p
  simp only [physicalMoment, Pi.sub_apply, mul_sub]

/-- Derivatives of moment differences are the differences of moment derivatives. -/
theorem iteratedFDeriv_physicalMoment_sub {K L j : ℕ}
    {u w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysicalHkEll K L u) (hw : MemPhysicalHkEll K L w)
    (hj : j ≤ K) (alpha : Fin d → ℕ) :
    iteratedFDeriv ℝ j (physicalMoment alpha (fun x v => u x v - w x v)) =
      iteratedFDeriv ℝ j (physicalMoment alpha u) -
        iteratedFDeriv ℝ j (physicalMoment alpha w) := by
  rw [physicalMoment_sub]
  exact iteratedFDeriv_sub
    ((contDiff_physicalMoment hu.1 alpha).of_le (by exact_mod_cast hj))
    ((contDiff_physicalMoment hw.1 alpha).of_le (by exact_mod_cast hj))

/-- The physical class is closed under differences. -/
theorem MemPhysicalHkEll.sub {K L : ℕ}
    {u w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysicalHkEll K L u) (hw : MemPhysicalHkEll K L w) :
    MemPhysicalHkEll K L (fun x v => u x v - w x v) := by
  refine ⟨hu.1.sub hw.1, ?_⟩
  intro alpha halpha j hj
  rw [iteratedFDeriv_physicalMoment_sub hu hw hj]
  exact (hu.2 alpha halpha j hj).sub (hw.2 alpha halpha j hj)

/-- The physical distance is exactly the physical norm of the difference on class members. -/
theorem physicalHkEllNorm_sub_eq_distance {K L : ℕ}
    {u w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysicalHkEll K L u) (hw : MemPhysicalHkEll K L w) :
    physicalHkEllNorm K L (fun x v => u x v - w x v) =
      physicalHkEllDistance K L u w := by
  classical
  unfold physicalHkEllNorm physicalHkEllDistance
  apply Finset.sum_congr rfl
  intro alpha halpha
  apply Finset.sum_congr rfl
  intro j hj
  rw [iteratedFDeriv_physicalMoment_sub hu hw (by
    have := Finset.mem_range.mp hj
    omega)]

end LandauDamping.IndepMV
