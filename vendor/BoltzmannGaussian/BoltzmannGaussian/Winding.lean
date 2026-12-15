import BoltzmannGaussian.TorusTransport
import Mathlib.GroupTheory.QuotientGroup.ModEq
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# Exact torus winding

The integer winding is verified both before quotienting and on the unit additive circle.
-/

namespace BoltzmannGaussian

/-- Exact winding displacement before reduction modulo the unit period. -/
theorem windingIdentity {ε θ δ : ℝ} (m : ℕ) (hε : ε ≠ 0) (hθ : θ ≠ 0) :
    ε * θ * (((m : ℝ) + δ) / (ε * θ)) = (m : ℝ) + δ := by
  field_simp

/-- The integer winding number disappears on the unit torus. -/
theorem windingOnUnitTorus {ε θ δ : ℝ} (m : ℕ) (hε : ε ≠ 0) (hθ : θ ≠ 0) :
    (((ε * θ * (((m : ℝ) + δ) / (ε * θ))) : ℝ) : AddCircle (1 : ℝ)) =
      ((δ : ℝ) : AddCircle (1 : ℝ)) := by
  rw [windingIdentity m hε hθ]
  change ((m : ℝ) + δ : AddCircle (1 : ℝ)) = (δ : AddCircle (1 : ℝ))
  have hmzero : (((m : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.eq_zero_iff]
    rw [AddSubgroup.mem_zmultiples_iff]
    exact ⟨(m : ℤ), by simp⟩
  rw [hmzero, zero_add]

end BoltzmannGaussian
