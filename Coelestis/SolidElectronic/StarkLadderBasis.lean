import Coelestis.SolidElectronic.StarkLadderOrthogonal
import CoelestisShared.StarkBasis
import Mathlib.Analysis.Analytic.Order

/-!
# BS-45 · Completeness of the translated Bessel ladder (part of BS-17)

The common norm of the translated rungs is positive, since simultaneous
vanishing of all integer-order Bessel functions at one point would force
every derivative of the entire function J₀ to vanish there. Normalizing
the rungs gives orthonormal columns. The change of index n ↦ -n turns
their row overlaps into column overlaps at the negative site indices.
Absolute summability of each row then expands every site vector in the
ladder, so the normalized rungs are a Hilbert basis.
-/

set_option autoImplicit false
open Complex Filter
open scoped ComplexConjugate InnerProductSpace Topology

namespace Coelestis.SolidElectronic

/-- Integer-order Bessel functions cannot all vanish at one point. -/
theorem bessel_integer_family_nonzero (z : ℂ) : ∃ n : ℤ, besselJ (n : ℂ) z ≠ 0 :=
  CoelestisShared.StarkBasis.bessel_integer_family_nonzero z

/-- Each rung divided by the common positive norm. -/
noncomputable def starkUnitState (t Δ : ℝ) (n : ℤ) : lp (fun _ : ℤ => ℂ) 2 :=
  ((‖starkL2State t Δ 0‖⁻¹ : ℝ) : ℂ) • starkL2State t Δ n

/-- The normalized ladder is orthonormal. -/
theorem stark_unit_orthonormal (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    Orthonormal ℂ (starkUnitState t Δ) :=
  CoelestisShared.StarkBasis.stark_unit_orthonormal t Δ hΔ

/-- Each site vector lies in the closed linear span of the normalized
Bessel ladder. Hence that span is the entire lattice Hilbert space. -/
theorem stark_unit_closed_span (t Δ : ℝ) (hΔ : Δ ≠ 0) :
    ⊤ ≤ (Submodule.span ℂ (Set.range (starkUnitState t Δ))).topologicalClosure :=
  CoelestisShared.StarkBasis.stark_unit_closed_span t Δ hΔ

end Coelestis.SolidElectronic
