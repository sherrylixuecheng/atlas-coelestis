import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Nonconfinement from the scalar MHD virial identity (PL-32)

In three spatial dimensions the trace of the magnetostatic stress
(p + |B|²/(2μ))Id − B⊗B/μ is 3p + |B|²/(2μ). Given zero integrated trace,
as follows from a vanishing boundary virial for solenoidal stress, the
nonnegative pressure and magnetic terms vanish almost everywhere. The
boundary virial identity and its passage to an unbounded domain are
assumptions of this implication.
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory

namespace Coelestis.Plasma

/-- The isotropic magnetostatic stress in Cartesian coordinates. -/
noncomputable def mhdStress (μ p : ℝ) (B : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  (if i = j then p + (∑ k, B k ^ 2) / (2 * μ) else 0) - B i * B j / μ

/-- The trace of the three-dimensional stress. -/
theorem mhdStress_trace (μ p : ℝ) (B : Fin 3 → ℝ) (hμ : 0 < μ) :
    (∑ i, mhdStress μ p B i i) = 3 * p + (∑ i, B i ^ 2) / (2 * μ) := by
  sorry

/-- A zero virial boundary term rules out nonzero nonnegative pressure and
magnetic field, provided the integrated trace identity holds. -/
theorem mhd_ae_zero_of_zero_virial {X : Type*} [MeasurableSpace X]
    (volume : Measure X) (μ : ℝ) (p : X → ℝ) (B : X → Fin 3 → ℝ)
    (hμ : 0 < μ) (hp : 0 ≤ᵐ[volume] p)
    (hIntegrable : Integrable (fun x ↦ ∑ i, mhdStress μ (p x) (B x) i i) volume)
    (hVirial : (∫ x, ∑ i, mhdStress μ (p x) (B x) i i ∂volume) = 0) :
    ∀ᵐ x ∂volume, p x = 0 ∧ ∀ i, B x i = 0 := by
  sorry

end Coelestis.Plasma
