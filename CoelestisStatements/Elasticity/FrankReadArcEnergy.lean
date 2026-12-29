import CoelestisStatements.Elasticity.FrankRead
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# EA-12 · The first variation of a pinned Frank–Read arc

A planar circular dislocation segment spans two pins a distance L apart.
With half-angle θ in (0,π), the line-tension contribution is T times the
actual arc length and the work of a constant resolved glide force is
τ b times the swept area. Differentiating the resulting energy gives the
line-force balance, reproduces the static critical stress and distinguishes
the second variations of the minor and major arcs. The line tension is a
constant model parameter; this covers variations within the circular family.
-/

namespace Coelestis.Elasticity

open Set Filter MeasureTheory
open scoped Topology

/-- Circle radius of the arc subtending half-angle θ and chord length L. -/
noncomputable def frankReadArcRadius (L θ : ℝ) : ℝ :=
  L / (2 * Real.sin θ)

/-- Horizontal coordinate of the arc from angle −θ to θ. -/
noncomputable def frankReadArcX (L θ t : ℝ) : ℝ :=
  frankReadArcRadius L θ * Real.sin t

/-- Vertical coordinate of the arc on the lower side of the pinned chord. -/
noncomputable def frankReadArcY (L θ t : ℝ) : ℝ :=
  frankReadArcRadius L θ * (Real.cos θ - Real.cos t)

/-- The arc length obtained by integrating the actual Euclidean speed. -/
noncomputable def frankReadArcLength (L θ : ℝ) : ℝ :=
  ∫ t in -θ..θ, Real.sqrt ((deriv (frankReadArcX L θ) t) ^ 2 +
    (deriv (frankReadArcY L θ) t) ^ 2)

/-- The oriented swept area by the planar Green integral. The horizontal closing
chord contributes zero. -/
noncomputable def frankReadSweptArea (L θ : ℝ) : ℝ :=
  (∫ t in -θ..θ, frankReadArcX L θ t * deriv (frankReadArcY L θ) t -
    frankReadArcY L θ t * deriv (frankReadArcX L θ) t) / 2

/-- Line energy minus the work of the constant glide force. -/
noncomputable def frankReadArcEnergy (T τ b L θ : ℝ) : ℝ :=
  T * frankReadArcLength L θ - τ * b * frankReadSweptArea L θ

/-- The actual pinned arc reaches both pins and its arc length and swept area
are the classical circular-segment expressions. -/
theorem frankRead_arc_geometry (L θ : ℝ) (hL : 0 < L) (hθ : θ ∈ Ioo 0 Real.pi) :
    frankReadArcX L θ (-θ) = -(L / 2) ∧ frankReadArcY L θ (-θ) = 0 ∧
    frankReadArcX L θ θ = L / 2 ∧ frankReadArcY L θ θ = 0 ∧
    frankReadArcLength L θ = 2 * frankReadArcRadius L θ * θ ∧
    frankReadSweptArea L θ = (frankReadArcRadius L θ) ^ 2 *
      (θ - Real.sin θ * Real.cos θ) := by
  sorry

/-- First variation of the actual line-length minus swept-area energy. -/
theorem frankRead_arc_energy_first_variation (T τ b L θ : ℝ)
    (hL : 0 < L) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (frankReadArcEnergy T τ b L)
      (L * (Real.sin θ - θ * Real.cos θ) / Real.sin θ ^ 3 *
        (T * Real.sin θ - τ * b * (L / 2))) θ := by
  sorry

/-- In this family the energy is stationary exactly when the native Frank–Read
force balance holds at the actual radius. -/
theorem frankRead_arc_stationary_iff_balance (T τ b L θ : ℝ)
    (hL : 0 < L) (hθ : θ ∈ Ioo 0 Real.pi) :
    deriv (frankReadArcEnergy T τ b L) θ = 0 ↔ τ * b * frankReadArcRadius L θ = T := by
  sorry

/-- A stationary pinned arc exists precisely up to the native critical stress. -/
theorem frankRead_arc_stationary_iff_critical (T τ b L : ℝ)
    (hT : 0 < T) (hτ : 0 < τ) (hb : 0 < b) (hL : 0 < L) :
    (∃ θ ∈ Ioo 0 Real.pi, deriv (frankReadArcEnergy T τ b L) θ = 0) ↔
      τ ≤ criticalStress T b L := by
  sorry

/-- Below the critical stress, the two stationary branches have opposite
nonzero second variations in the circular-arc parameter. -/
theorem frankRead_arc_subcritical_second_variations (T τ b L : ℝ)
    (hT : 0 < T) (hτ : 0 < τ) (hb : 0 < b) (hL : 0 < L)
    (hSubcritical : τ < criticalStress T b L) :
    let θlo := Real.arcsin (τ / criticalStress T b L)
    let θhi := Real.pi - θlo
    0 < θlo ∧ θlo < Real.pi / 2 ∧ Real.pi / 2 < θhi ∧ θhi < Real.pi ∧
    (∀ θ ∈ Ioo 0 Real.pi, deriv (frankReadArcEnergy T τ b L) θ = 0 ↔
      θ = θlo ∨ θ = θhi) ∧
    0 < deriv (deriv (frankReadArcEnergy T τ b L)) θlo ∧
    deriv (deriv (frankReadArcEnergy T τ b L)) θhi < 0 := by
  sorry

end Coelestis.Elasticity
