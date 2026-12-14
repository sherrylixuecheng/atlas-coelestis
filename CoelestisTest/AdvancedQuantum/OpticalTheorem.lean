import Coelestis.AdvancedQuantum.OpticalTheorem

/-!
# Tests for QA-05 · Optical theorem from partial-wave unitarity

1. **The hypotheses can hold together**: `k = 1 > 0`; an absorptive S-matrix element
   `S_l = 1/2` and an elastic one `S_l = e^{2iδ}` both satisfy `|S_l| ≤ 1`.
2. **Known answers**: `P₀ = 1`, `P₁(u) = u`, `∫₋₁¹ P₁² = 2/3`, `∫₋₁¹ P₀P₁ = 0`; with
   `S_l = e^{2iδ_l}` there is no reaction cross section.
3. **The theorems applied**: the s-wave unitarity limit `σ = 4π/k²` at `δ₀ = π/2`; the
   totally absorbing s-wave `S₀ = 0` has `σ_el = σ_inel = π/k²` and `σ_tot = 2π/k²`.
-/

open Complex Finset

namespace Coelestis.AdvancedQuantum.OpticalTheoremTest

open Coelestis.AdvancedQuantum

/-- Test 1: an absorptive and an elastic S-matrix element satisfy `|S_l| ≤ 1`, with `k = 1 > 0`. -/
example (δ : ℕ → ℝ) (L : ℕ) :
    (0 : ℝ) < 1 ∧ (∀ l ∈ range (L + 1), ‖(fun _ : ℕ => (1 / 2 : ℂ)) l‖ ≤ 1) ∧
      ∀ l ∈ range (L + 1), ‖(fun l => Complex.exp (2 * δ l * I)) l‖ ≤ 1 := by
  refine ⟨one_pos, fun l _ => ?_, fun l _ => ?_⟩
  · norm_num
  · show ‖Complex.exp (2 * (δ l : ℂ) * I)‖ ≤ 1
    rw [show (2 * (δ l : ℂ) * I) = ((2 * δ l : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- Test 2: `P₀(u) = 1`. -/
example (u : ℝ) : legendreP 0 u = 1 := by
  rw [← legendrePoly_eval]
  simp [legendrePoly]

/-- Test 2: `P₁(u) = u`. -/
example (u : ℝ) : legendreP 1 u = u := by
  rw [← legendrePoly_eval]
  simp [legendrePoly, Polynomial.derivative_sub]
  ring

/-- Test 2: `∫₋₁¹ P₁² = 2/3`. -/
example : ∫ u in (-1 : ℝ)..1, legendreP 1 u * legendreP 1 u = 2 / 3 := by
  rw [integral_legendreP_mul_legendreP]
  norm_num

/-- Test 2: `∫₋₁¹ P₀ P₁ = 0`. -/
example : ∫ u in (-1 : ℝ)..1, legendreP 0 u * legendreP 1 u = 0 := by
  rw [integral_legendreP_mul_legendreP]
  norm_num

/-- Test 2: elastic S-matrix elements `e^{2iδ_l}` give no reaction cross section. -/
example (k : ℝ) (L : ℕ) (δ : ℕ → ℝ) :
    inelasticCrossSection k L (fun l => Complex.exp (2 * δ l * I)) = 0 := by
  have h : ∀ l, ‖Complex.exp (2 * (δ l : ℂ) * I)‖ = 1 := fun l => by
    rw [show (2 * (δ l : ℂ) * I) = ((2 * δ l : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  simp [inelasticCrossSection, h]

/-- Test 3: s-wave unitarity limit, `δ₀ = π/2` gives `σ = 4π/k²`. -/
example {k : ℝ} (hk : 0 < k) :
    angularCrossSection (phaseShiftAmplitude k 0 (fun _ => Real.pi / 2)) = 4 * Real.pi / k ^ 2 := by
  rw [angularCrossSection_phaseShiftAmplitude hk]
  simp

/-- Test 3: the same value from the optical theorem, `(4π/k) Im f(0) = 4π/k²`. -/
example {k : ℝ} (hk : 0 < k) :
    4 * Real.pi / k * (phaseShiftAmplitude k 0 (fun _ => Real.pi / 2) 0).im =
      4 * Real.pi / k ^ 2 := by
  rw [← optical_theorem_phaseShift hk, angularCrossSection_phaseShiftAmplitude hk]
  simp

/-- Test 3: a totally absorbing s-wave (`S₀ = 0`): `σ_el = π/k²`. -/
example {k : ℝ} (hk : 0 < k) :
    angularCrossSection (sMatrixAmplitude k 0 (fun _ => 0)) = Real.pi / k ^ 2 := by
  rw [angularCrossSection_sMatrixAmplitude hk]
  simp

/-- Test 3: for `S₀ = 0`, `σ_tot = (4π/k) Im f(0) = 2π/k²`, twice the elastic part. -/
example {k : ℝ} (hk : 0 < k) :
    totalCrossSection k 0 (fun _ => 0) = 2 * Real.pi / k ^ 2 ∧
      totalCrossSection k 0 (fun _ => 0) = 4 * Real.pi / k * (sMatrixAmplitude k 0 (fun _ => 0) 0).im := by
  refine ⟨?_, optical_theorem_sMatrix hk 0 _⟩
  rw [totalCrossSection, angularCrossSection_sMatrixAmplitude hk]
  simp [inelasticCrossSection]
  ring

end Coelestis.AdvancedQuantum.OpticalTheoremTest
