import Coelestis.CondensedMatter.LandauFermiLiquid

/-!
# CD-97 · Tests for the Landau Fermi-liquid relations

Known answers: the `l = 0, 1` Legendre projections of `F(x) = 3x` (`F₀ = 0`, `F₁ = 3`) and of
`F(x) = 1` (`F₀ = 1`, `F₁ = 0`); the free-gas identity `N₀(0) = 3n/(2E_F)` with
`n = p_F³/(3π²ħ³)` and `E_F = p_F²/(2m)`.

Non-vacuity: with `m = p_F = ħ = n = μB = H = dμ = 1`, `m* = 2`, `Fˢ(x) = 3x`, `Fᵃ(x) = 1`,
the Galilean relation, the occupation and Landau equations hold together for
`dn_↑ = (3/4) N(0)`, `dn_↓ = (1/4) N(0)`, `dε_↑ = 1/2`, `dε_↓ = −1/2`, and the headline
theorems give `m*/m = 2`, `κ/κ₀ = 2` and `χ/χ₀ = 1`.
-/

set_option autoImplicit false

namespace Coelestis.CondensedMatter.LandauFermiLiquidTest

open Coelestis.CondensedMatter

private theorem integral_three_mul_sq : (∫ x in (-1 : ℝ)..1, 3 * x * x) = 2 := by
  have e : (fun x : ℝ => 3 * x * x) = fun x => 3 * x ^ 2 := by
    funext x
    ring
  rw [e, intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Known answer: `⟨3x · x⟩ = 1`. -/
private theorem average_three_mul_sq : fermiSurfaceAverage (fun x : ℝ => 3 * x * x) = 1 := by
  show (1 / 2) * (∫ x in (-1 : ℝ)..1, 3 * x * x) = 1
  rw [integral_three_mul_sq]
  norm_num

/-- Known answer: `F(x) = 3x` is a pure `P₁` function, so `F₀ = 0`. -/
private theorem landauF0_three_mul : landauF0 (fun x : ℝ => 3 * x) = 0 := by
  simp [landauF0, fermiSurfaceAverage, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- Known answer: `F(x) = 3x` has `F₁ = 3`. -/
private theorem landauF1_three_mul : landauF1 (fun x : ℝ => 3 * x) = 3 := by
  show 3 * fermiSurfaceAverage (fun x : ℝ => 3 * x * x) = 3
  rw [average_three_mul_sq]
  norm_num

/-- Known answer: a constant Landau function `F = 1` has `F₀ = 1`. -/
private theorem landauF0_one : landauF0 (fun _ : ℝ => (1 : ℝ)) = 1 := by
  norm_num [landauF0, fermiSurfaceAverage]

/-- Known answer: a constant Landau function has no `l = 1` component. -/
private theorem landauF1_one : landauF1 (fun _ : ℝ => (1 : ℝ)) = 0 := by
  norm_num [landauF1, fermiSurfaceAverage]

/-- Known answer: `N₀(0) = m p_F/(π² ħ³) = 3n/(2E_F)` for the free gas. -/
example (m pF ħ : ℝ) (hm : m ≠ 0) (hpF : pF ≠ 0) (hħ : ħ ≠ 0) :
    fermiDOS m pF ħ =
      3 * (pF ^ 3 / (3 * Real.pi ^ 2 * ħ ^ 3)) / (2 * (pF ^ 2 / (2 * m))) := by
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold fermiDOS
  field_simp

/-- The Galilean hypothesis of the witness: `1/1 = 1/2 + (1/2) ⟨3x · x⟩`. -/
private theorem witness_galilean :
    (1 : ℝ) / 1 = 1 / 2 + 1 / 2 * fermiSurfaceAverage (fun x : ℝ => 3 * x * x) := by
  rw [average_three_mul_sq]
  norm_num

/-- Non-vacuity of the effective-mass relation: `m*/m = 2 = 1 + F₁ˢ/3`. -/
example : (2 : ℝ) / 1 = 1 + landauF1 (fun x : ℝ => 3 * x) / 3 :=
  effectiveMass_galilean 1 2 1 (fun x : ℝ => 3 * x) one_pos two_pos one_pos witness_galilean

/-- Non-vacuity of the compressibility relation with a known value `κ/κ₀ = 2`. -/
example :
    compressibility 1 ((3 / 4 * fermiDOS 2 1 1 + 1 / 4 * fermiDOS 2 1 1) / 1) /
      compressibility 1 (fermiDOS 1 1 1) = 2 := by
  have h := compressibility_ratio 1 2 1 1 1 (fermiDOS 2 1 1) 1 1 1
    (3 / 4 * fermiDOS 2 1 1) (1 / 4 * fermiDOS 2 1 1) (1 / 2) (-1 / 2)
    (fun x : ℝ => 3 * x) (fun _ : ℝ => (1 : ℝ))
    one_pos two_pos one_pos one_pos one_pos witness_galilean rfl
    (by rw [landauF0_three_mul]; norm_num) one_ne_zero
    (by ring) (by ring)
    (by rw [landauF0_three_mul, landauF0_one]; ring)
    (by rw [landauF0_three_mul, landauF0_one]; ring)
  refine h.trans ?_
  rw [landauF1_three_mul, landauF0_three_mul]
  norm_num

/-- Non-vacuity of the spin-susceptibility relation with a known value `χ/χ₀ = 1`. -/
example :
    (1 * (3 / 4 * fermiDOS 2 1 1 - 1 / 4 * fermiDOS 2 1 1) / 1) /
      (1 ^ 2 * fermiDOS 1 1 1) = 1 := by
  have h := susceptibility_ratio 1 2 1 1 (fermiDOS 2 1 1) 1 1 1
    (3 / 4 * fermiDOS 2 1 1) (1 / 4 * fermiDOS 2 1 1) (1 / 2) (-1 / 2)
    (fun x : ℝ => 3 * x) (fun _ : ℝ => (1 : ℝ))
    one_pos two_pos one_pos one_pos witness_galilean rfl
    (by rw [landauF0_one]; norm_num) one_ne_zero one_ne_zero
    (by ring) (by ring)
    (by rw [landauF0_three_mul, landauF0_one]; ring)
    (by rw [landauF0_three_mul, landauF0_one]; ring)
  refine h.trans ?_
  rw [landauF1_three_mul, landauF0_one]
  norm_num

/-- Free Fermi gas: vanishing Landau functions give the free response `∂n/∂μ = N(0)`. -/
example (N0 dμ : ℝ) (hdμ : dμ ≠ 0) :
    (N0 / 2 * dμ + N0 / 2 * dμ) / dμ = N0 / (1 + landauF0 (fun _ : ℝ => (0 : ℝ))) :=
  landau_compressibility N0 0 0 dμ (N0 / 2 * dμ) (N0 / 2 * dμ) 0 0
    (fun _ : ℝ => (0 : ℝ)) (fun _ : ℝ => (0 : ℝ))
    (by norm_num [landauF0, fermiSurfaceAverage]) hdμ
    (by ring) (by ring)
    (by norm_num [landauF0, fermiSurfaceAverage])
    (by norm_num [landauF0, fermiSurfaceAverage])

end Coelestis.CondensedMatter.LandauFermiLiquidTest
