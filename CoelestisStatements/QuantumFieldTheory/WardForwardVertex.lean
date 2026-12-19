import Mathlib

/-!
# QF-33 · Forward Ward vertex and common multiplicative normalization

At nonzero momentum transfer along a fixed direction, the contracted
Ward–Takahashi identity makes the vertex a difference quotient of the
inverse propagator. Differentiability and continuity then identify the
forward vertex with the directional propagator derivative. If a separate
renormalized pair satisfies the same equation and both forward quantities
are obtained by multiplicative normalizations of a nonzero bare forward
quantity, the constants agree. A continuum regulator or the exact
interacting Ward identity itself is outside these implications.
-/

open Filter Set
open scoped Topology

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- Forward vertex in a fixed momentum direction. -/
theorem ward_forward_vertex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K Γ : ℝ → V) (dK : V) (hd : HasDerivAt K dK 0)
    (hΓ : ContinuousAt Γ 0)
    (hWard : ∀ t : ℝ, t ≠ 0 → t • Γ t = K t - K 0) :
    Γ 0 = dK := by
  sorry

/-- Common normalization forced by the bare and renormalized forward
identities when the bare current is nonzero in the selected direction. -/
theorem ward_equal_forward_normalizations {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V]
    (K Γ KR ΓR : ℝ → V) (dK : V) (hK : HasDerivAt K dK 0)
    (hΓ : ContinuousAt Γ 0) (hΓR : ContinuousAt ΓR 0)
    (hWard : ∀ t : ℝ, t ≠ 0 → t • Γ t = K t - K 0)
    (hWardR : ∀ t : ℝ, t ≠ 0 → t • ΓR t = KR t - KR 0)
    (zVertex zInverse : ℝ) (hR : HasDerivAt KR (zInverse • dK) 0)
    (hRV : ΓR 0 = zVertex • Γ 0) (hNonzero : Γ 0 ≠ 0) :
    zVertex = zInverse := by
  sorry

end Coelestis.QuantumFieldTheory
