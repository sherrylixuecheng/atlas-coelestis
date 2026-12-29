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
Catalogue id: AC-12. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace Coelestis.Astrophysics

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

omit [InnerProductSpace ℝ F] in
private theorem timelike_product_gap {u₀ v₀ : ℝ} {U V : F}
    (hu : -u₀ ^ 2 + ‖U‖ ^ 2 = -1) (hv : -v₀ ^ 2 + ‖V‖ ^ 2 = -1) :
    (u₀ * v₀) ^ 2 - (1 + ‖U‖ * ‖V‖) ^ 2 = (‖U‖ - ‖V‖) ^ 2 := by
  have hu' : u₀ ^ 2 = 1 + ‖U‖ ^ 2 := by linarith
  have hv' : v₀ ^ 2 = 1 + ‖V‖ ^ 2 := by linarith
  rw [mul_pow, hu', hv']
  ring

omit [InnerProductSpace ℝ F] in
private theorem timelike_product_le {u₀ v₀ : ℝ} {U V : F}
    (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hu : -u₀ ^ 2 + ‖U‖ ^ 2 = -1) (hv : -v₀ ^ 2 + ‖V‖ ^ 2 = -1) :
    1 + ‖U‖ * ‖V‖ ≤ u₀ * v₀ := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  linarith only [timelike_product_gap hu hv, sq_nonneg (‖U‖ - ‖V‖)]

/-- The Lorentz factor of two future unit timelike vectors is one only if they coincide. -/
theorem lorentzFactor_eq_one_iff {u₀ v₀ : ℝ} {U V : F} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hu : -u₀ ^ 2 + ‖U‖ ^ 2 = -1) (hv : -v₀ ^ 2 + ‖V‖ ^ 2 = -1) :
    u₀ * v₀ - ⟪U, V⟫_ℝ = 1 ↔ u₀ = v₀ ∧ U = V := by
  constructor
  · intro hγ
    have hProduct := timelike_product_le hu₀ hv₀ hu hv
    have hInner := real_inner_le_norm U V
    have hBoundary : u₀ * v₀ = 1 + ‖U‖ * ‖V‖ := by linarith
    have hNormSq := timelike_product_gap hu hv
    rw [hBoundary, sub_self] at hNormSq
    have hNorm : ‖U‖ = ‖V‖ := sub_eq_zero.mp (sq_eq_zero_iff.mp hNormSq.symm)
    have hTimeSq : u₀ ^ 2 = v₀ ^ 2 := by
      rw [hNorm] at hu
      linarith only [hu, hv]
    have hTime : u₀ = v₀ :=
      le_antisymm ((sq_le_sq₀ hu₀.le hv₀.le).mp hTimeSq.le)
        ((sq_le_sq₀ hv₀.le hu₀.le).mp hTimeSq.ge)
    have hSpatialSq : ‖U - V‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hNorm]
      rw [hNorm] at hBoundary
      nlinarith only [hBoundary, hγ]
    exact ⟨hTime, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hSpatialSq))⟩
  · rintro ⟨rfl, rfl⟩
    rw [real_inner_self_eq_norm_sq]
    nlinarith only [hu]

/-- A geodesic velocity that differs from the observer velocity has Lorentz factor above one. -/
theorem one_lt_lorentzFactor_of_ne {u₀ v₀ : ℝ} {U V : F} (hu₀ : 0 < u₀) (hv₀ : 0 < v₀)
    (hu : -u₀ ^ 2 + ‖U‖ ^ 2 = -1) (hv : -v₀ ^ 2 + ‖V‖ ^ 2 = -1)
    (hNoncomoving : (u₀, U) ≠ (v₀, V)) : 1 < u₀ * v₀ - ⟪U, V⟫_ℝ := by
  have hProduct := timelike_product_le hu₀ hv₀ hu hv
  have hInner := real_inner_le_norm U V
  apply lt_of_le_of_ne (by linarith : 1 ≤ u₀ * v₀ - ⟪U, V⟫_ℝ)
  intro h
  obtain ⟨hTime, hSpatial⟩ := (lorentzFactor_eq_one_iff hu₀ hv₀ hu hv).mp h.symm
  exact hNoncomoving (Prod.ext hTime hSpatial)

/-- A continuous Lorentz factor with `|γ| ≥ 1` and one positive value is at least one. -/
theorem one_le_lorentzFactor_of_continuous {γ : ℝ → ℝ} (hCont : Continuous γ)
    (hAbs : ∀ τ, 1 ≤ |γ τ|) {τ₀ : ℝ} (hFuture : 0 < γ τ₀) (τ : ℝ) : 1 ≤ γ τ := by
  have hPos : 0 ≤ γ τ := by
    by_contra! hNeg
    obtain ⟨t, ht⟩ := intermediate_value_univ τ τ₀ hCont
      (show 0 ∈ Set.Icc (γ τ) (γ τ₀) from ⟨hNeg.le, hFuture.le⟩)
    have h := hAbs t
    norm_num [ht] at h
  simpa [abs_of_nonneg hPos] using hAbs τ

end Coelestis.Astrophysics
