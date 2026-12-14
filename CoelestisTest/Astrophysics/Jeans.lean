import Coelestis.Astrophysics.Jeans

/-!
# Tests for AC-02 · Jeans instability criterion

Numerical fixtures in place of measured constants.

* With `cs = 2`, `G = 1/π`, `ρ₀ = 1`: `4πGρ₀ = 4`, so `k_J = 1`, `λ_J = 2π` and, with the
  sphere-of-diameter-`λ_J` convention, `M_J = (4π/3) π³ = 4π⁴/3`. At `k = 1/2` the mode is
  unstable with `γ = √3`.
* With `cs = 1`, `G = 3/(4π)`, `ρ₀ = 1` and wave vector `k = (2, 0, 0)`: `ω² = 4 − 3 = 1`,
  so `ω = 1` admits a mode with nonzero density amplitude, and the corresponding plane
  wave solves the linearized PDEs.
-/

namespace Coelestis.Astrophysics.Test

open Complex

/-- Known answer: `k_J = √(4πGρ₀)/cs = 1` and `λ_J = 2π`. -/
example : jeansWavenumber 2 (1 / Real.pi) 1 = 1 ∧ jeansLength 2 (1 / Real.pi) 1 = 2 * Real.pi := by
  have hk : jeansWavenumber 2 (1 / Real.pi) 1 = 1 := by
    have : 4 * Real.pi * (1 / Real.pi) * 1 = 2 ^ 2 := by field_simp; norm_num
    rw [jeansWavenumber, this, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨hk, by rw [jeansLength, hk, div_one]⟩

/-- Known answer: `M_J = (4π/3) ρ₀ (λ_J/2)³ = 4π⁴/3`, consistent with `jeansMass_eq`. -/
example : jeansMass 2 (1 / Real.pi) 1 = 4 * Real.pi ^ 4 / 3 := by
  have hk : jeansWavenumber 2 (1 / Real.pi) 1 = 1 := by
    have : 4 * Real.pi * (1 / Real.pi) * 1 = 2 ^ 2 := by field_simp; norm_num
    rw [jeansWavenumber, this, Real.sqrt_sq (by norm_num)]; norm_num
  rw [jeansMass, jeansLength, hk]; ring

/-- Non-vacuity of the instability statements: `k = 1/2 < k_J = 1` is unstable, with
growth rate `γ = √3`. -/
example :
    jeansDispersion 2 (1 / Real.pi) 1 (1 / 2) < 0 ∧
      Real.sqrt (4 * Real.pi * (1 / Real.pi) * 1 - 2 ^ 2 * (1 / 2) ^ 2) = Real.sqrt 3 := by
  have hk : jeansWavenumber 2 (1 / Real.pi) 1 = 1 := by
    have : 4 * Real.pi * (1 / Real.pi) * 1 = 2 ^ 2 := by field_simp; norm_num
    rw [jeansWavenumber, this, Real.sqrt_sq (by norm_num)]; norm_num
  have hpos : (0 : ℝ) < 1 / Real.pi := by positivity
  refine ⟨(jeansDispersion_neg_iff (by norm_num) hpos one_pos (by norm_num)).2
    (by rw [hk]; norm_num), ?_⟩
  congr 1; field_simp; norm_num

/-- The growing-mode theorem applies with these hypotheses. -/
example : 0 < Real.sqrt (4 * Real.pi * (1 / Real.pi) * 1 - 2 ^ 2 * (1 / 2 : ℝ) ^ 2) := by
  have hk : jeansWavenumber 2 (1 / Real.pi) 1 = 1 := by
    have : 4 * Real.pi * (1 / Real.pi) * 1 = 2 ^ 2 := by field_simp; norm_num
    rw [jeansWavenumber, this, Real.sqrt_sq (by norm_num)]; norm_num
  exact (jeans_growing_mode (by norm_num) (by positivity) one_pos (by norm_num)
    (by rw [hk]; norm_num)).1

/-- Non-vacuity of the mode hypotheses: `ω = 1` at `k = (2,0,0)` admits a mode with
`δ ≠ 0`, and its plane wave solves the linearized PDEs. -/
example : ∃ δ φ : ℂ, ∃ u : Fin 3 → ℂ, δ ≠ 0 ∧
    IsJeansMode 1 1 (3 / (4 * Real.pi)) (EuclideanSpace.single 0 2) 1 δ φ u ∧
    LinearizedJeansPDE 1 1 (3 / (4 * Real.pi))
      (planeWave (EuclideanSpace.single 0 2) 1 δ) (planeWave (EuclideanSpace.single 0 2) 1 φ)
      (fun j => planeWave (EuclideanSpace.single 0 2) 1 (u j)) := by
  have hnorm : ‖(EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 2 := by
    simp
  have hk : (EuclideanSpace.single 0 (2 : ℝ) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
    intro h; rw [h, norm_zero] at hnorm; norm_num at hnorm
  have hD : (1 : ℂ) ^ 2 =
      (jeansDispersion 1 (3 / (4 * Real.pi)) 1 ‖(EuclideanSpace.single 0 (2 : ℝ) :
        EuclideanSpace ℝ (Fin 3))‖ : ℂ) := by
    rw [hnorm, jeansDispersion]
    have : (1 : ℝ) ^ 2 * 2 ^ 2 - 4 * Real.pi * (3 / (4 * Real.pi)) * 1 = 1 := by
      field_simp; norm_num
    rw [this]; norm_num
  obtain ⟨δ, φ, u, hδ, hmode⟩ := (jeans_dispersion_iff one_pos hk 1).2 hD
  exact ⟨δ, φ, u, hδ, hmode, (planeWave_linearizedJeansPDE_iff one_pos _ _ _ _ _).2 hmode⟩

end Coelestis.Astrophysics.Test
