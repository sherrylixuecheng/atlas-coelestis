import Coelestis.DefectsDiffusion.InterstitialDiffusion

/-!
# Tests for DD-08 · Interstitial diffusion via bcc octahedral sites

1. **The hypotheses can hold together**: the face centre `(1, 1, 0)` (units of `a/2`) is a type-`z`
   octahedral site, the edge midpoint `(0, 0, 1)` is one too, and equal rates with weights
   `1/3` satisfy `hΓ` and `hEqualOcc`.
2. **Known answer, geometry**: `(1, 1, 0)` is not a host atom, while `(1, 1, 1)` (body centre) and
   `(1, 1, −1)` are; the jump `+a/2 e_x` from `(1, 1, 0)` reaches `(2, 1, 0)`, a type-`y` site.
3. **Known answer, numbers**: for `a = 2`, `Γ = 3` each jump has `|r|² = 1`, and
   `D = (1/6) · 4 · 3 · 1 = 2 = Γ a²/6`; the type-`z` tensor has diagonal `(3, 3, 0)`.
4. **Known answer, Arrhenius**: with `Q = 0`, `D = a² ν/6`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion

/-- The face centre `(a/2, a/2, 0)`, in units of `a/2`. -/
private def faceZ : Fin 3 → ℤ := ![1, 1, 0]

/-- Test 1: the face centre is a type-`z` octahedral site. -/
private theorem faceZ_site : IsBccOctaSiteHalf 2 faceZ := by
  intro i hi
  fin_cases i <;> simp_all [faceZ]

/-- Test 1: the edge midpoint `(0, 0, a/2)` is a type-`z` octahedral site. -/
example : IsBccOctaSiteHalf 2 ![0, 0, 1] := by
  intro i hi
  fin_cases i <;> simp_all

/-- Test 1: equal rates and equal occupation satisfy the hypotheses together. -/
example : (∀ j : Fin 4, (fun _ => (3 : ℝ)) j = 3) ∧
    ∀ k : Fin 3, (fun _ => (1 / 3 : ℝ)) k = 1 / 3 :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Test 2: the face centre is not a host atom (mixed parities). -/
example : ¬ IsBccAtomHalf faceZ := by
  rintro (hEven | hOdd)
  · exact Int.not_even_one (by simpa [faceZ] using hEven 0)
  · exact Int.not_odd_zero (by simpa [faceZ] using hOdd 2)

/-- Test 2: the two axial neighbours `(1, 1, 1)` and `(1, 1, −1)` are host atoms. -/
example : IsBccAtomHalf (faceZ + Pi.single 2 1) ∧ IsBccAtomHalf (faceZ - Pi.single 2 1) :=
  bccOctaSite_axis_atoms faceZ_site

example : faceZ + Pi.single 2 1 = ![1, 1, 1] := by
  ext i; fin_cases i <;> simp [faceZ]

/-- Test 2: the jump `+e_x` from the type-`z` face centre reaches `(2, 1, 0)`, of type `y`. -/
example : faceZ + bccOctaStep 2 0 = ![2, 1, 0] ∧ bccOctaNeighbourType 2 0 = 1 ∧
    IsBccOctaSiteHalf 1 ![2, 1, 0] := by
  refine ⟨?_, rfl, ?_⟩
  · ext i; fin_cases i <;> simp [faceZ, bccOctaStep]
  · simpa [faceZ, bccOctaStep, bccOctaNeighbourType] using (bccOctaSite_step faceZ_site 0).2

/-- Test 3: for `a = 2` each jump has `|r|² = 1`. -/
example (k : Fin 3) (j : Fin 4) : ∑ i, bccOctaJump 2 k j i ^ 2 = 1 := by
  rw [bccOctaJump_sq_norm]; norm_num

/-- Test 3: for `a = 2`, `Γ = 3`, a direct computation from the definition gives `D = 2`. -/
example : jumpDiffusivity (fun _ => (3 : ℝ)) (bccOctaJump 2 2) = 2 := by
  simp [jumpDiffusivity, bccOctaJump, bccOctaStep, Fin.sum_univ_four, Fin.sum_univ_three]
  norm_num

/-- Test 3: the same value from the theorem, `Γ a²/6 = 3 · 4/6 = 2`. -/
example (k : Fin 3) : jumpDiffusivity (fun _ => (3 : ℝ)) (bccOctaJump 2 k) = 2 := by
  rw [jumpDiffusivity_bccOcta 2 k (fun _ => rfl)]; norm_num

/-- Test 3: the type-`z` tensor for `a = 2`, `Γ = 3` has diagonal `(3, 3, 0)`. -/
example : jumpDiffusionTensor (fun _ => (3 : ℝ)) (bccOctaJump 2 2) 0 0 = 3 ∧
    jumpDiffusionTensor (fun _ => (3 : ℝ)) (bccOctaJump 2 2) 1 1 = 3 ∧
    jumpDiffusionTensor (fun _ => (3 : ℝ)) (bccOctaJump 2 2) 2 2 = 0 := by
  rw [jumpDiffusionTensor_bccOcta 2 2 (fun _ => rfl)]
  norm_num

/-- Test 3: the cubic average for `a = 2`, `Γ = 3` is `2 I`. -/
example : ∑ k, (fun _ => (1 / 3 : ℝ)) k • jumpDiffusionTensor (fun _ => (3 : ℝ)) (bccOctaJump 2 k) =
    (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [jumpDiffusionTensor_bccOcta_cubicAverage 2 (fun _ => rfl) (fun _ => rfl)]; norm_num

/-- Test 4: with zero activation energy, `D = a² ν/6`. -/
example (a ν kB T : ℝ) (k : Fin 3) :
    jumpDiffusivity (fun _ => ν * Real.exp (-0 / (kB * T))) (bccOctaJump a k) = a ^ 2 * ν / 6 := by
  rw [jumpDiffusivity_bccOcta_arrhenius a ν kB T 0 k (fun _ => rfl)]; simp

end Coelestis.DefectsDiffusion.Test
