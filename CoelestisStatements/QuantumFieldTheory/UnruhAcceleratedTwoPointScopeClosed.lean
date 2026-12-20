import CoelestisStatements.QuantumFieldTheory.UnruhRapidityPoleSubtraction

/-!
# QF-24 · Scope-closed accelerated two-point strip and pole subtraction

Assembly of the prescribed accelerated trajectory, rapidity regulator, and
local pole subtraction.  Full Minkowski-to-Rindler KMS thermality is outside
this module.
-/
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

theorem unruh_accelerated_scope_closed (a u ε : ℝ) (ha : 0 < a) (hε : 0 < ε)
    (hDepth : ε < 2 * Real.pi) :
    DifferentiableOn ℂ (fun z : ℂ => unruhRapidityKernel ((a : ℂ) * z))
        {z : ℂ | -(2 * Real.pi / a) < z.im ∧ z.im < 0} ∧
      unruhRapidityKernel ((u : ℂ) - (2 * (Real.pi : ℂ) - ε) * Complex.I) =
        unruhRapidityKernel (-(u : ℂ) - (ε : ℂ) * Complex.I) ∧
      ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧
        ∀ᶠ z in Filter.nhds (0 : ℂ), z ≠ 0 →
          unruhRapidityKernel z = 1 / z ^ 2 + R z := by
  exact ⟨unruh_accelerated_strip a ha,
    unruh_accelerated_reversed_regulator u ε hε hDepth,
    unruh_rapidity_holomorphic_remainder⟩

end Coelestis.QuantumFieldTheory
