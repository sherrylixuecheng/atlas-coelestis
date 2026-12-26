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
  constructor
  · intro hOne
    have hInner : u₀ * v₀ = 1 + ⟪U, V⟫_ℝ := by linarith
    have hProduct : (1 + ⟪U, V⟫_ℝ) ^ 2 = (1 + ‖U‖ ^ 2) * (1 + ‖V‖ ^ 2) := by
      rw [← hInner, mul_pow]
      rw [show u₀ ^ 2 = 1 + ‖U‖ ^ 2 by linarith, show v₀ ^ 2 = 1 + ‖V‖ ^ 2 by linarith]
    have hCauchy : ⟪U, V⟫_ℝ ^ 2 ≤ ‖U‖ ^ 2 * ‖V‖ ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm U V) 2
      rwa [sq_abs, mul_pow] at h
    have hDistance : ‖U - V‖ ^ 2 ≤ 0 := by
      rw [norm_sub_sq_real]
      nlinarith
    have hZero : ‖U - V‖ = 0 := by
      have := norm_nonneg (U - V)
      nlinarith
    have hVectors : U = V := sub_eq_zero.mp (norm_eq_zero.mp hZero)
    refine ⟨?_, hVectors⟩
    rw [hVectors] at hu
    have hSquares : u₀ ^ 2 = v₀ ^ 2 := by linarith
    exact (pow_left_inj₀ hu₀.le hv₀.le two_ne_zero).mp hSquares
  · rintro ⟨rfl, rfl⟩
    rw [real_inner_self_eq_norm_sq]
    linarith

/-- A geodesic velocity that differs from the observer velocity has Lorentz factor above one. -/
theorem one_lt_lorentzFactor_of_ne {u₀ v₀ : ℝ} {U V : F} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hu : -u₀ ^ 2 + ‖U‖ ^ 2 = -1) (hv : -v₀ ^ 2 + ‖V‖ ^ 2 = -1)
    (hNoncomoving : (u₀, U) ≠ (v₀, V)) : 1 < u₀ * v₀ - ⟪U, V⟫_ℝ := by
  refine lt_of_le_of_ne (BGV.reverse_cauchy_schwarz u₀ v₀ U V hu₀ hv₀ hu hv) fun hEq => ?_
  obtain ⟨h₀, h₁⟩ := (lorentzFactor_eq_one_iff hu₀ hv₀ hu hv).mp hEq.symm
  exact hNoncomoving (Prod.ext h₀ h₁)

/-- A continuous Lorentz factor with `|γ| ≥ 1` and one positive value is at least one. -/
theorem one_le_lorentzFactor_of_continuous {γ : ℝ → ℝ} (hCont : Continuous γ)
    (hAbs : ∀ τ, 1 ≤ |γ τ|) {τ₀ : ℝ} (hFuture : 0 < γ τ₀) (τ : ℝ) : 1 ≤ γ τ := by
  by_contra! hLow
  have hNegative : γ τ ≤ 0 := by
    by_contra! hPositive
    have h := hAbs τ
    rw [abs_of_pos hPositive] at h
    linarith
  obtain ⟨σ, hσ⟩ := mem_range_of_exists_le_of_exists_ge hCont ⟨τ, hNegative⟩ ⟨τ₀, hFuture.le⟩
  have h := hAbs σ
  rw [hσ, abs_zero] at h
  linarith

end Coelestis.Astrophysics
