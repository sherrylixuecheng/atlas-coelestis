import Coelestis.QuantumFieldTheory.CasimirTransverseSpectrum
import Coelestis.QuantumFieldTheory.DirichletPlateCasimir

/-!
# QF-26 · Pressure from the renormalized electromagnetic mode energy

Differentiate the finite interaction energy after the common exponential
cutoff has been removed. No interchange of differentiation with the
mode series or its regulator limit is used. The two-polarization answer
agrees with twice the scalar relative-determinant result in natural units.
The separated oscillator spectrum of parallel ideal conducting plates is assumed.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.QuantumFieldTheory

noncomputable def plateInteractionPerArea (ℏ c a : ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (plateTransverseRelativeEnergy ℏ c 1 a)

/-- The unit-area limit agrees with the scalar relative determinant,
counted twice with the physical units restored. -/
theorem plate_interaction_per_area (ℏ c a : ℝ) (ha : 0 < a) :
    plateInteractionPerArea ℏ c a = -Real.pi^2 * ℏ * c / (720 * a^3) ∧
    plateInteractionPerArea ℏ c a = 2 * ℏ * c * dirichletPlateEnergy a := by
  have e := (plate_transverse_regulator_limit ℏ c 1 a ha).limUnder_eq
  rw [mul_one] at e
  refine ⟨e, ?_⟩
  rw [plateInteractionPerArea, e, dirichlet_plate_energy a ha]
  field_simp [ha.ne'] <;> ring

/-- The negative separation derivative gives an attractive pressure. -/
theorem plate_electromagnetic_pressure (ℏ c a : ℝ) (hh : 0 < ℏ) (hc : 0 < c) (ha : 0 < a) :
    -deriv (plateInteractionPerArea ℏ c) a = -Real.pi^2 * ℏ * c / (240 * a^4) ∧
    -deriv (plateInteractionPerArea ℏ c) a < 0 := by
  have h := (hasDerivAt_const a (-Real.pi^2 * ℏ * c)).div
    ((hasDerivAt_pow 3 a).const_mul 720) (by positivity)
  have H := h.congr_of_eventuallyEq (f₁ := plateInteractionPerArea ℏ c) <| by
    filter_upwards [Ioi_mem_nhds ha] with x hx
    exact (plate_interaction_per_area ℏ c x hx).1
  have eq : -deriv (plateInteractionPerArea ℏ c) a = -Real.pi^2 * ℏ * c / (240 * a^4) := by
    rw [H.deriv]
    field_simp [ha.ne'] <;> ring
  refine ⟨eq, ?_⟩
  rw [eq, neg_mul, neg_mul, neg_div]
  exact neg_neg_of_pos (by positivity)

end Coelestis.QuantumFieldTheory
