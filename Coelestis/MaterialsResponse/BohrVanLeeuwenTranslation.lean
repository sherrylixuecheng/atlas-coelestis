import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic

/-!
# Bohr–van Leeuwen momentum translation (MR-18)

At fixed configuration the magnetic vector potential shifts the full
canonical momentum. Lebesgue translation invariance makes the momentum
integral independent of the shift. An arbitrary outer configuration measure
then gives the same canonical partition at every field; the field derivative
of its logarithm vanishes. The model assumes full Euclidean canonical
momentum with no momentum-dependent interactions other than the shift.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.MaterialsResponse

/-- Classical magnetic momentum shifts leave the partition function and its derivative invariant. -/
theorem shifted_momentum_partition {Q P : Type*} [MeasurableSpace Q]
    [AddCommGroup P] [MeasurableSpace P] [MeasurableAdd P]
    (config : Measure Q) (momentum : Measure P) [Measure.IsAddRightInvariant momentum]
    (kinetic : P → ℝ) (potential : Q → ℝ) (shift : ℝ → Q → P) (β b : ℝ) :
    let partition := fun field : ℝ =>
      ∫ q, (∫ p, Real.exp (-β * (kinetic (p - shift field q) + potential q)) ∂momentum) ∂config
    partition b = (∫ q, (∫ p, Real.exp (-β * (kinetic p + potential q)) ∂momentum) ∂config) ∧
    deriv (fun field => Real.log (partition field)) b = 0 := by
  dsimp
  have hIndependent (field : ℝ) :
      (∫ q, (∫ p, Real.exp (-β * (kinetic (p - shift field q) + potential q)) ∂momentum) ∂config) =
      (∫ q, (∫ p, Real.exp (-β * (kinetic p + potential q)) ∂momentum) ∂config) := by
    congr 1
    funext q
    exact integral_sub_right_eq_self
      (μ := momentum) (fun p => Real.exp (-β * (kinetic p + potential q))) (shift field q)
  refine ⟨hIndependent b, ?_⟩
  simp_rw [hIndependent]
  exact deriv_const _ _

end Coelestis.MaterialsResponse
