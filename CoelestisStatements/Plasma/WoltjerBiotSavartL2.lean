import CoelestisStatements.Plasma.WoltjerBiotSavartKernel
import CoelestisStatements.Plasma.WoltjerContinuousIntegral

/-!
# PL-12 · Bounded-domain Biot–Savart on (L^2)

Restrict volume to a measurable subset of a radius-(R) ball.
Any two points in the domain have separation less than (2R).
The exact inverse-square ball mass controls both rows and columns, so
the vector Schur bound realizes the Biot–Savart integral as a bounded
operator on this (L^2) space. The integrands are Bochner integrable
for almost every observation point.

Reference: Cantarella, DeTurck and Gluck, J. Math. Phys. 42, 876–905 (2001),
§VII, doi:10.1063/1.1329659. Catalogue parent: PL-12.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix MeasureTheory Metric Set Space
open scoped ENNReal NNReal RealInnerProductSpace

namespace Coelestis.Plasma

local notation "Point" => (Space 3)
local notation "Vector" => (EuclideanSpace ℝ (Fin 3))
local notation "L2On[" Ω "]" => (Lp Vector 2 (volume.restrict Ω))

/-- The Biot–Savart kernel with the denominator radius clamped below by `r`. -/
noncomputable def woltjerBiotSavartCutoff (r : ℝ) (z : Point) (v : Vector) : Vector :=
  ((1 / (4 * Real.pi)) * ((max r ‖z‖) ^ 3)⁻¹) • WithLp.toLp 2 (v.ofLp ⨯₃ z.val)

/-- The unit-permeability Biot–Savart integral defines a bounded (L^2)
operator on any measurable subset of a bounded ball. -/
theorem woltjer_biotSavart_bounded_l2 (Ω : Set Point) (hΩ : MeasurableSet Ω)
    (R : ℝ≥0) (hSub : Ω ⊆ ball (0 : Point) R) :
    ∃ T : L2On[Ω] →L[ℝ] L2On[Ω], ‖T‖ ≤ 2 * (R : ℝ) ∧
      ∀ f : L2On[Ω], (∀ᵐ x ∂volume.restrict Ω,
          IntegrableOn (fun y => Coelestis.Electromagnetism.biotSavartKernel 1 (f y) (x - y)) Ω) ∧
        (T f : Point → Vector) =ᵐ[volume.restrict Ω] fun x =>
          Coelestis.Electromagnetism.biotSavartField 1 Ω (f : Point → Vector) x := by
  sorry

/-- Clamping the denominator below a positive radius costs at most that
radius in operator norm. -/
theorem woltjer_biotSavart_cutoff_operator_norm (Ω : Set Point)
    (T : L2On[Ω] →L[ℝ] L2On[Ω])
    (hRealizes : ∀ f : L2On[Ω], (∀ᵐ x ∂volume.restrict Ω,
        IntegrableOn (fun y => Coelestis.Electromagnetism.biotSavartKernel 1 (f y) (x - y)) Ω) ∧
      (T f : Point → Vector) =ᵐ[volume.restrict Ω] fun x =>
        Coelestis.Electromagnetism.biotSavartField 1 Ω (f : Point → Vector) x)
    (r : ℝ≥0) (hr : 0 < r) :
    ∃ C : L2On[Ω] →L[ℝ] L2On[Ω], ‖T - C‖ ≤ (r : ℝ) ∧
      ∀ f : L2On[Ω], (C f : Point → Vector) =ᵐ[volume.restrict Ω]
        fun x => ∫ y in Ω, woltjerBiotSavartCutoff r (x - y) (f y) := by
  sorry

/-- The bounded-domain Biot–Savart operator is compact and symmetric, as an
operator-norm limit of continuous reciprocal cutoff operators. -/
theorem woltjer_biotSavart_compact_l2 (Ω : Set Point) (hΩ : MeasurableSet Ω)
    (R : ℝ≥0) (hSub : Ω ⊆ ball (0 : Point) R) :
    ∃ T : L2On[Ω] →L[ℝ] L2On[Ω], IsCompactOperator T ∧
      (∀ f g, ⟪T f, g⟫ = ⟪f, T g⟫) ∧ ‖T‖ ≤ 2 * (R : ℝ) ∧
      ∀ f : L2On[Ω], (∀ᵐ x ∂volume.restrict Ω,
          IntegrableOn (fun y => Coelestis.Electromagnetism.biotSavartKernel 1 (f y) (x - y)) Ω) ∧
        (T f : Point → Vector) =ᵐ[volume.restrict Ω] fun x =>
          Coelestis.Electromagnetism.biotSavartField 1 Ω (f : Point → Vector) x := by
  sorry

end Coelestis.Plasma
