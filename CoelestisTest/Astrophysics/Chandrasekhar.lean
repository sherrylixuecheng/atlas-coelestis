import Coelestis.Astrophysics.Chandrasekhar

/-!
# Tests for AC-08 · Chandrasekhar mass of an index-3 polytrope

Non-vacuity: the index-independent mass integral (AC-08.1) and the sign of `θ'` at the first zero
(AC-08.2) are instantiated on AC-01's exact `n = 1` (`sinc`, `ξ₁ = π`) and `n = 0` solutions.
The index-3 case still assumes a Lane–Emden solution with a first zero. For AC-08.6 the test
holds `K = 4π` and `G = 1` fixed. Both `(ρ_c, α) = (1, 2)` and `(8, 1)` satisfy
`α² = K ρ_c^(−2/3)/(π G)` and give equal masses for the same assumed solution. The tests
also check the scale separately at `(K, G, ρ_c, α) = (π, 1, 1, 1)`.

The `n = 1` mass integral with `a = ρ_c = 1` is `4π²`. The `n = 0` integral is `8√6 π`, the
uniform sphere mass `(4π/3) ρ_c R³` at radius `√6`. For `K = 4π`, `G = 1` and `ρ_c = 8`,
the radius factor `√(K/(πG)) ρ_c^(−1/3)` equals `1`.
-/

namespace Coelestis.Astrophysics.ChandrasekharTest

open Real Set Coelestis.Astrophysics

/-- Known answer, `n = 1`: `∫₀^π 4π r² sinc r dr = 4π · π`. -/
example : ∫ r in (0)..(1 * π), 4 * π * r ^ 2 * (1 * sinc (r / 1) ^ 1) = 4 * π * π := by
  rw [sinc_isLaneEmdenSolution.mass_integral one_pos pi_pos sinc_surface.1, sinc_surface.2.2]
  ring

/-- Known answer, `n = 0`: the uniform sphere of radius `√6`, mass `(4π/3) · 6√6 = 8√6 π`. -/
example : ∫ r in (0)..(1 * √6), 4 * π * r ^ 2 * (1 * laneEmden0 (r / 1) ^ 0) = 8 * √6 * π := by
  rw [laneEmden0_isSolution.mass_integral one_pos (by positivity) laneEmden0_surface.1,
    laneEmden0_surface.2.2]
  ring

/-- AC-08.2 on `sinc`: `θ₁'(π) ≤ 0`. -/
example : deriv sinc π ≤ 0 :=
  sinc_isLaneEmdenSolution.deriv_nonpos_of_firstZero pi_pos
    (fun ξ hξ => sinc_surface.2.1 ξ hξ.1 hξ.2) sinc_surface.1

/-- The scale hypothesis holds for `K = π`, `G = 1`, `ρ_c = 1`, `α = 1`. -/
private lemma scale_one : (1 : ℝ) ^ 2 = π * (1 : ℝ) ^ (-(2 / 3 : ℝ)) / (π * 1) := by
  rw [Real.one_rpow]
  field_simp

/-- The scale hypothesis holds for `K = 4π`, `G = 1`, `ρ_c = 8`, `α = 1`. -/
private lemma scale_eight : (1 : ℝ) ^ 2 = 4 * π * (8 : ℝ) ^ (-(2 / 3 : ℝ)) / (π * 1) := by
  have h8 : (8 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / 4 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8]
  field_simp

/-- Known answer: for `K = 4π`, `G = 1`, `ρ_c = 8` the radius factor is `√4 · 8^(−1/3) = 1`,
consistent with AC-08.7 for `α = 1`. -/
example (ξ₁ : ℝ) : 1 * ξ₁ = √(4 * π / (π * 1)) * (8 : ℝ) ^ (-(1 / 3 : ℝ)) * ξ₁ ∧
    √(4 * π / (π * 1)) * (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 := by
  refine ⟨chandrasekhar_radius (by norm_num) one_pos scale_eight, ?_⟩
  have h4 : 4 * π / (π * 1) = 2 ^ 2 := by field_simp; ring
  rw [h4, Real.sqrt_sq (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num,
    ← Real.rpow_mul (by norm_num)]
  norm_num

/-- AC-08.6 instantiated: for `K = 4π`, `G = 1`, the central densities `1` (scale `α = 2`)
and `8` (scale `α = 1`) give the same mass for an index-3 Lane–Emden solution with a first zero. -/
example (θ : ℝ → ℝ) (ξ₁ : ℝ) (hθ : IsLaneEmdenSolution 3 θ) (hξ₁ : 0 < ξ₁)
    (hpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ) (hzero : θ ξ₁ = 0) :
    ∫ r in (0)..(2 * ξ₁), 4 * π * r ^ 2 * (1 * θ (r / 2) ^ 3) =
      ∫ r in (0)..(1 * ξ₁), 4 * π * r ^ 2 * (8 * θ (r / 1) ^ 3) :=
  chandrasekhar_mass_independent (K := 4 * π) (G := 1) one_pos two_pos
    (by rw [Real.one_rpow]; field_simp; ring) (by norm_num) one_pos scale_eight hθ hξ₁ hpos hzero
    (fun _ => rfl) (fun _ => rfl)

/-- AC-08.5 with `K = π`, `G = 1`: the prefactor `(K/(πG))^(3/2)` is `1`, so `M = 4π ξ₁² |θ'(ξ₁)|`. -/
example (θ : ℝ → ℝ) (ξ₁ : ℝ) (hθ : IsLaneEmdenSolution 3 θ) (hξ₁ : 0 < ξ₁)
    (hpos : ∀ ξ ∈ Ico 0 ξ₁, 0 < θ ξ) (hzero : θ ξ₁ = 0) :
    ∫ r in (0)..(1 * ξ₁), 4 * π * r ^ 2 * (1 * θ (r / 1) ^ 3) =
      4 * π * (ξ₁ ^ 2 * |deriv θ ξ₁|) := by
  rw [chandrasekhar_mass (K := π) (G := 1) one_pos one_pos scale_one hθ hξ₁ hpos hzero
    (fun _ => rfl)]
  rw [show π / (π * 1) = 1 by field_simp, Real.one_rpow]
  ring

/-- The scale hypothesis is not trivial: `α = 1` fails for `K = π`, `G = 1`, `ρ_c = 8`. -/
example : ¬ ((1 : ℝ) ^ 2 = π * (8 : ℝ) ^ (-(2 / 3 : ℝ)) / (π * 1)) := by
  have h8 : (8 : ℝ) ^ (-(2 / 3 : ℝ)) = 1 / 4 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h8]
  field_simp
  norm_num

end Coelestis.Astrophysics.ChandrasekharTest
