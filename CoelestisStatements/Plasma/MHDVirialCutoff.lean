import CoelestisStatements.Plasma.MHDClassicalWeakBalance
import CoelestisStatements.Plasma.MHDVirialExhaustion

/-!
# PL-14 · Virial exhaustion of a classical magnetostatic equilibrium

Rescale the smooth test x ↦ χ(x)x, where χ is a bump equal to one in the
unit ball and zero outside the ball of radius two. Its derivative has
compact support, and the spatial scaling cancels the amplitude scaling
in the derivative. This provides a uniform stress-contraction bound
and an exact identity derivative in the expanding inner ball. Apply
the box divergence identity and dominated convergence to a classical
divergence-free magnetic stress with integrable components.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Set Filter
open scoped Topology

/-- Unit-scale virial test, with the Cartesian sup norm. -/
noncomputable def mhdVirialBump : ContDiffBump (0 : Fin 3 → ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- Test field at radius `R`, obtained by scaling the unit test. -/
noncomputable def mhdVirialTest (R : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  R • (mhdVirialBump (R⁻¹ • x) • (R⁻¹ • x))

theorem mhd_virial_test_eq_zero (R : ℝ) (hR : 0 < R)
    (x : Fin 3 → ℝ) (hx : 2 * R ≤ ‖x‖) : mhdVirialTest R x = 0 := by
  sorry

theorem mhd_virial_test_contDiff (R : ℝ) : ContDiff ℝ 2 (mhdVirialTest R) := by
  sorry

/-- The rescaled derivative is the identity in the inner ball and admits
a common operator-norm bound at every positive radius. -/
theorem mhd_virial_test_derivative_bounds :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → ∀ x : Fin 3 → ℝ,
      ‖fderiv ℝ (mhdVirialTest R) x‖ ≤ C ∧
      (‖x‖ < R → fderiv ℝ (mhdVirialTest R) x = ContinuousLinearMap.id ℝ _) := by
  sorry

/-- No isolated classical equilibrium with nonnegative pressure and finite
integrated stress. The row divergence equation is the static momentum law. -/
theorem mhd_no_confinement_of_classical_integrable_stress
    (μ : ℝ) (p : (Fin 3 → ℝ) → ℝ) (B : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hμ : 0 < μ) (hp : 0 ≤ᵐ[volume] p)
    (hT : ∀ i j, Differentiable ℝ (fun x => mhdStress μ (p x) (B x) i j))
    (hInt : ∀ i j, Integrable (fun x => mhdStress μ (p x) (B x) i j))
    (hEq : ∀ x i, ∑ j, fderiv ℝ (fun y => mhdStress μ (p y) (B y) i j)
      x (Pi.single j 1) = 0) :
    ∀ᵐ x ∂volume, p x = 0 ∧ ∀ i, B x i = 0 := by
  sorry

end Coelestis.Plasma
