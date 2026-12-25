import Coelestis.CriticalPhenomena.IsingFiniteWidthDispersionBridge

/-! Tests for CP-05 finite-width dispersion sector identity.

Witness: two sectors with opposite signs `±1`, dispersion `gamma = (1, 2)` on two modes, and
eigenvalues `eigen a = sign a · exp 3`, so both hypotheses hold with a genuine sign change. -/

open scoped BigOperators
namespace Coelestis.CriticalPhenomena

/-- Sector signs `+1, -1`. -/
noncomputable def testSign : Fin 2 → ℝ := fun i => if i = 0 then 1 else -1

/-- Mode dispersion `γ = (1, 2)`. -/
noncomputable def testGamma : Fin 2 → ℝ := fun k => if k = 0 then 1 else 2

/-- Eigenvalues `± exp 3`, consistent with the dispersion hypothesis. -/
noncomputable def testEigen : Fin 2 → ℝ := fun a => testSign a * Real.exp 3

lemma testGamma_sum : ∑ k, testGamma k = 3 := by
  simp [testGamma, Fin.sum_univ_two]; norm_num

lemma testSign_sq : ∀ a, testSign a ^ 2 = 1 := by
  intro a; fin_cases a <;> simp [testSign]

lemma testEigen_disp : ∀ a, testEigen a = testSign a * Real.exp (∑ k, testGamma k) := by
  intro a; rw [testGamma_sum]; rfl

/-- Witness: the identity applied to the consistent two-sector instance; the odd sector has
eigenvalue `-exp 3` and still squares to `exp 6`. -/
example : testEigen 1 ^ 2 = Real.exp 6 := by
  have h := ising_finite_width_dispersion_sector_identity testEigen testSign testGamma
    testSign_sq testEigen_disp 1
  rw [h, testGamma_sum]; norm_num

/-- Known answer: the odd sector eigenvalue is negative, `-exp 3`. -/
example : testEigen 1 = -Real.exp 3 := by simp [testEigen, testSign]

/-- Width-`w+1` version on width 1 (`w = 0`): two spin configurations with signs from the
first spin, single mode `γ = 3/2`. -/
example :
    let sgn : (Fin 1 → Bool) → ℝ := fun s => if s 0 then -1 else 1
    let eig : (Fin 1 → Bool) → ℝ := fun s => sgn s * Real.exp (3 / 2)
    eig (fun _ => true) ^ 2 = Real.exp 3 := by
  intro sgn eig
  have h := ising_transfer_dispersion_sector_identity 0 eig sgn (fun _ => 3 / 2)
    (by intro s; by_cases h : s 0 <;> simp [sgn, h])
    (by intro s; simp [eig])
    (fun _ => true)
  rw [h]; norm_num

end Coelestis.CriticalPhenomena
