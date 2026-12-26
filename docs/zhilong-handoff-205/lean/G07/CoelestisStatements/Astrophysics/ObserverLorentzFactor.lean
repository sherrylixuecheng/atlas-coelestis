import BGV.General

import Mathlib.Topology.Order.IntermediateValue

import Mathlib.Tactic

/-!
# The Lorentz factor hypothesis in the Borde–Guth–Vilenkin chart model (AC-12)

AC-12.2 assumes `γ > 1` along the geodesic. In an orthonormal frame, two unit timelike vectors
satisfy `|γ| ≥ 1`; if both are future directed, `γ = 1` holds exactly when the vectors agree. Along
a curve on which `γ` is continuous and `|γ| ≥ 1`, one time with `γ > 0` gives `γ ≥ 1` throughout.
So `γ > 1` is the statement that the geodesic is future directed at one time and differs from the
observer velocity at every time.

Setting: Minkowski frame `ℝ × F` with `F` a real inner product space, `γ = u₀ v₀ - ⟪U, V⟫`.
Proof sketch: Cauchy–Schwarz and the intermediate value theorem.
Not covered: charts, manifolds and the comoving case, where the averaged expansion is `0/0`.
Catalogue id: AC-12. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.Astrophysics

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The Lorentz factor of two future unit timelike vectors is one only if they coincide. -/
theorem lorentzFactor_eq_one_iff {u₀ v₀ : ℝ} {U V : F} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hu : -u₀ ^ 2 + ‖U‖ ^ 2 = -1) (hv : -v₀ ^ 2 + ‖V‖ ^ 2 = -1) :
    u₀ * v₀ - ⟪U, V⟫_ℝ = 1 ↔ u₀ = v₀ ∧ U = V := by
  sorry

/-- A geodesic velocity that differs from the observer velocity has Lorentz factor above one. -/
theorem one_lt_lorentzFactor_of_ne {u₀ v₀ : ℝ} {U V : F} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hu : -u₀ ^ 2 + ‖U‖ ^ 2 = -1) (hv : -v₀ ^ 2 + ‖V‖ ^ 2 = -1)
    (hNoncomoving : (u₀, U) ≠ (v₀, V)) : 1 < u₀ * v₀ - ⟪U, V⟫_ℝ := by
  sorry

/-- A continuous Lorentz factor with `|γ| ≥ 1` and one positive value is at least one. -/
theorem one_le_lorentzFactor_of_continuous {γ : ℝ → ℝ} (hCont : Continuous γ)
    (hAbs : ∀ τ, 1 ≤ |γ τ|) {τ₀ : ℝ} (hFuture : 0 < γ τ₀) (τ : ℝ) : 1 ≤ γ τ := by
  sorry

end Coelestis.Astrophysics
