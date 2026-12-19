import Mathlib

/-!
# Singular sectors of finite-mode fermionic pairing (MB-19)

In a basis where the normal block is real diagonal with nonnegative entries, the
anomalous block preserves the normal singular-value sectors. On positive sectors it
is skew-symmetric, and its Gram matrices are both the identity minus the square of
the normal block. In particular the zero sector is unitary. The proof uses the
unitarity of the doubled particle-hole matrix. The change to the diagonal basis
and the canonical two-dimensional pairing within positive sectors are separate steps.
Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Matrix
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The CAR separate the zero and nonzero singular sectors even when the normal
block is singular. The Gram identity restricts to the identity on the zero sector. -/
theorem fermionic_pairing_diagonal_sectors (p : ι → ℝ) (V : Matrix ι ι ℂ)
    (hp : ∀ i, 0 ≤ p i)
    (hNormal : Matrix.diagonal (fun i => (p i : ℂ)) *
      Matrix.diagonal (fun i => (p i : ℂ)) + V * Vᴴ = 1)
    (hPair : Matrix.diagonal (fun i => (p i : ℂ)) * Vᵀ +
      V * Matrix.diagonal (fun i => (p i : ℂ)) = 0) :
    (∀ i j, p i ≠ p j → V i j = 0) ∧
    (∀ i j, p i = p j → 0 < p i → V j i = -V i j) ∧
    Vᴴ * V = V * Vᴴ := by
  let d : ι → ℂ := fun i => p i
  let D := Matrix.diagonal d
  let c := starRingEnd ℂ
  let T := Matrix.fromBlocks D V (V.map c) D
  have hDstar : Dᴴ = D := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
  have hDmap : D.map c = D := by
    change D.map star = D
    rw [Matrix.map_diagonal_star]
    congr 1
  have hVstar : (V.map c)ᴴ = Vᵀ := by
    ext i j
    exact star_star (V j i)
  have hVmap : Vᵀ.map c = Vᴴ := rfl
  have hVstarMap : Vᴴ.map c = Vᵀ := by
    ext i j
    exact star_star (V j i)
  have hTstar : Tᴴ = Matrix.fromBlocks D Vᵀ Vᴴ D := by
    simp only [T, Matrix.fromBlocks_conjTranspose, hDstar, hVstar]
  have hPair' : V.map c * D + D * Vᴴ = 0 := by
    have h := congrArg (fun A : Matrix ι ι ℂ => A.map c) hPair
    change (D * Vᵀ + V * D).map c = (0 : Matrix ι ι ℂ).map c at h
    simpa only [Matrix.map_add c (map_add c), Matrix.map_mul, hDmap, hVmap,
      Matrix.map_zero c (map_zero c), add_comm] using h
  have hNormal' : V.map c * Vᵀ + D * D = 1 := by
    have h := congrArg (fun A : Matrix ι ι ℂ => A.map c) hNormal
    change (D * D + V * Vᴴ).map c = (1 : Matrix ι ι ℂ).map c at h
    simpa only [Matrix.map_add c (map_add c), Matrix.map_mul, hDmap, hVstarMap,
      Matrix.map_one c (map_zero c) (map_one c), add_comm] using h
  have hTT : T * Tᴴ = 1 := by
    rw [hTstar]
    change Matrix.fromBlocks D V (V.map c) D * _ = _
    rw [Matrix.fromBlocks_multiply, hNormal, hPair, hPair', hNormal', Matrix.fromBlocks_one]
  have hRight : Vᴴ * V + D * D = 1 := by
    have h : Tᴴ * T = Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 (1 : Matrix ι ι ℂ) := by
      rw [Matrix.fromBlocks_one]
      exact mul_eq_one_comm.mp hTT
    have h22 := congrArg Matrix.toBlocks₂₂ h
    simpa only [hTstar, T, Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂] using h22
  have hGram : Vᴴ * V = V * Vᴴ :=
    add_right_cancel (hRight.trans ((add_comm (V * Vᴴ) (D * D)).trans hNormal).symm)
  have hComm : D * D * V = V * (D * D) := by
    have hD : D * D = 1 - V * Vᴴ := eq_sub_of_add_eq hNormal
    rw [hD, sub_mul, mul_sub, one_mul, mul_one, mul_assoc V Vᴴ V, hGram]
  refine ⟨?_, ?_, hGram⟩
  · intro i j hpij
    have h := congrArg (fun A : Matrix ι ι ℂ => A i j) hComm
    change (D * D * V) i j = (V * (D * D)) i j at h
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    have heq : (d i * d i - d j * d j) * V i j = 0 := by
      rw [sub_mul, sub_eq_zero, h, mul_comm (d j * d j)]
    refine (mul_eq_zero.mp heq).resolve_left ?_
    intro hzero
    have hs : p i ^ 2 = p j ^ 2 := by
      have hz : (d i) ^ 2 = (d j) ^ 2 := by simpa only [pow_two] using sub_eq_zero.mp hzero
      dsimp only [d] at hz
      exact_mod_cast hz
    exact hpij ((sq_eq_sq₀ (hp i) (hp j)).mp hs)
  · intro i j hij hpos
    have h := congrArg (fun A : Matrix ι ι ℂ => A i j) hPair
    change (D * Vᵀ + V * D) i j = 0 at h
    simp only [Matrix.add_apply, D, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.transpose_apply] at h
    have hd : d j = d i := by
      dsimp only [d]
      exact_mod_cast hij.symm
    rw [hd, mul_comm (V i j), ← mul_add] at h
    have hne : d i ≠ 0 := by
      dsimp only [d]
      exact_mod_cast hpos.ne'
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hne)

end Coelestis.ManyBody
