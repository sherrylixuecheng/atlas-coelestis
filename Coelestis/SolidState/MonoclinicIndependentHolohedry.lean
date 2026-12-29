import Coelestis.SolidState.TriclinicIndependentHolohedry
import Mathlib.Algebra.Order.Star.Real

/-!
# SS-53 · Primitive and base-centred monoclinic Gram stabilizers

The first two conventional axes span the oblique plane. The third is
perpendicular to that plane. Assume the three squared lengths and the
single planar inner product are linearly independent over the rationals.
Comparing the four elementary coefficient matrices forces one common
planar sign and one independent axial sign.

For the normalized centering offset (1,0,1) on the half grid, use the
primitive basis ((e₀+e₂)/2, e₁, (e₀−e₂)/2). The axial reflection exchanges
the first and third of these columns. The same four operations are
exhaustive in this primitive basis. Both forms admit a positive-definite
witness obtained from the rationally independent family in SS-52.

These are sufficient hypotheses on the two specified models.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Coefficients are ordered by the two planar squared lengths, the axial
squared length, and the planar off-diagonal. -/
def monoclinicGram {R : Type*} [Zero R] (g : Fin 4 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![g 0, g 3, 0; g 3, g 1, 0; 0, 0, g 2]

/-- Twice the centered primitive basis in conventional coordinates. -/
def monoclinicCenteredBasisTwice : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 1; 0, 2, 0; 1, 0, -1]

/-- Gram matrix in the centered primitive basis. -/
noncomputable def monoclinicCenteredGram (g : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let B := (1 / 2 : ℝ) • cpgCast monoclinicCenteredBasisTwice
  Bᵀ * monoclinicGram g * B

/-- The reflection through the oblique plane in conventional coordinates. -/
def monoclinicAxialReflection : Matrix (Fin 3) (Fin 3) ℤ :=
  !![1, 0, 0; 0, 1, 0; 0, 0, -1]

/-- The same reflection exchanges the two half-diagonal basis vectors. -/
def monoclinicCenteredReflection : Matrix (Fin 3) (Fin 3) ℤ :=
  !![0, 0, 1; 0, 1, 0; 1, 0, 0]

private abbrev MonoMatrix := Matrix (Fin 3) (Fin 3) ℤ

private abbrev monoOperations (R M : MonoMatrix) : Prop :=
  M = 1 ∨ M = -1 ∨ M = R ∨ M = -R

private def monoBasisGram (k : Fin 4) : MonoMatrix :=
  monoclinicGram (Pi.single k 1)

private theorem mono_cast_smul (s : ℤ) (M : MonoMatrix) :
    cpgCast (s • M) = (s : ℝ) • cpgCast M := by
  ext i j
  rw [cpgCast_apply, Matrix.smul_apply, Matrix.smul_apply, cpgCast_apply, zsmul_eq_mul,
    Int.cast_mul, smul_eq_mul]
  simp

private theorem mono_gram_expansion (g : Fin 4 → ℝ) :
    monoclinicGram g = ∑ k, g k • cpgCast (monoBasisGram k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [monoclinicGram, monoBasisGram, cpgCast_apply, Matrix.sum_apply,
      Matrix.smul_apply, Pi.single_apply, Fin.sum_univ_succ]

private theorem mono_scaled_basis_gram (g : Fin 4 → ℝ) (hg : LinearIndependent ℚ g)
    (M : MonoMatrix) (s : ℤ)
    (h : (cpgCast M)ᵀ * monoclinicGram g * cpgCast M = (s : ℝ) ^ 2 • monoclinicGram g)
    (k : Fin 4) : Mᵀ * monoBasisGram k * M = (s ^ 2 : ℤ) • monoBasisGram k := by
  let E := monoBasisGram
  have hL : (cpgCast M)ᵀ * monoclinicGram g * cpgCast M =
      ∑ i, g i • cpgCast (Mᵀ * E i * M) := by
    rw [mono_gram_expansion g, Finset.mul_sum, Finset.sum_mul]
    simp only [map_mul, cpgCast_transpose, Matrix.mul_smul, Matrix.smul_mul, E]
  have hR : (s : ℝ) ^ 2 • monoclinicGram g =
      ∑ i, g i • cpgCast ((s ^ 2 : ℤ) • E i) := by
    rw [mono_gram_expansion g, Finset.smul_sum]
    simp only [mono_cast_smul, Int.cast_pow, smul_smul, mul_comm, E]
  have hZero : (∑ i, g i • cpgCast (Mᵀ * E i * M - (s ^ 2 : ℤ) • E i)) = 0 := by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib, ← hL, ← hR, h, sub_self]
  apply sub_eq_zero.mp
  ext r c
  let b (i : Fin 4) : ℚ := (Mᵀ * E i * M - (s ^ 2 : ℤ) • E i) r c
  have hz : ∑ i, b i • g i = 0 := by
    have hEntry := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A r c) hZero
    simpa only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, cpgCast_apply, smul_eq_mul,
      Rat.smul_def, Rat.cast_intCast, mul_comm, b] using hEntry
  have hk := Fintype.linearIndependent_iff.mp hg b hz k
  change (((Mᵀ * E k * M - (s ^ 2 : ℤ) • E k) r c : ℤ) : ℚ) = 0 at hk
  exact_mod_cast hk

private theorem mono_scaled_diagonal_constraints (M : MonoMatrix) (s : ℤ)
    (h : ∀ k, Mᵀ * monoBasisGram k * M = (s ^ 2 : ℤ) • monoBasisGram k) (r c : Fin 3) :
    M r c * M r c = if r = c then s ^ 2 else 0 := by
  let k : Fin 4 := Fin.castLE (by decide : 3 ≤ 4) r
  have he := congrArg (fun A : MonoMatrix => A c c) (h k)
  fin_cases r <;> fin_cases c <;>
    simpa [k, monoBasisGram, monoclinicGram, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.smul_apply, zsmul_eq_mul, Pi.single_apply, Fin.sum_univ_three] using he

private theorem mono_scaled_isometry (g : Fin 4 → ℝ) (hg : LinearIndependent ℚ g)
    (M : MonoMatrix) (s : ℤ) (hs : s ≠ 0)
    (h : (cpgCast M)ᵀ * monoclinicGram g * cpgCast M = (s : ℝ) ^ 2 • monoclinicGram g) :
    ∃ L, monoOperations monoclinicAxialReflection L ∧ M = s • L := by
  have hb := mono_scaled_basis_gram g hg M s h
  have hd := mono_scaled_diagonal_constraints M s hb
  let d (i : Fin 3) := M i i
  have hDiag : M = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d]
    · have hZ : M i j * M i j = 0 := by simpa only [hij, ite_false] using hd i j
      simp [hij, (mul_eq_zero.mp hZ).elim id id]
  have hSq (i : Fin 3) : d i * d i = s ^ 2 := by simpa [d] using hd i i
  have h01 : d 0 * d 1 = s ^ 2 := by
    have hEntry := congrArg (fun A : MonoMatrix => A 0 1) (hb 3)
    simpa [hDiag, monoBasisGram, monoclinicGram, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.smul_apply, zsmul_eq_mul, Pi.single_apply, Fin.sum_univ_three]
      using hEntry
  have hD0 : d 0 ≠ 0 := by
    intro hz
    have hh := hSq 0
    simp only [hz, mul_zero] at hh
    exact (pow_ne_zero 2 hs) hh.symm
  have hPlane : d 1 = d 0 := mul_left_cancel₀ hD0 (h01.trans (hSq 0).symm)
  have hSign (i : Fin 3) : d i = s ∨ d i = -s :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa only [pow_two] using hSq i)
  rw [hDiag]
  rcases hSign 0 with hp | hp <;> rcases hSign 2 with hq | hq
  · refine ⟨1, Or.inl rfl, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, zsmul_eq_mul,
        hPlane, hp, hq]
  · refine ⟨monoclinicAxialReflection, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_apply, monoclinicAxialReflection, Matrix.smul_apply, zsmul_eq_mul,
        hPlane, hp, hq]
  · refine ⟨-monoclinicAxialReflection, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_apply, monoclinicAxialReflection, Matrix.smul_apply, zsmul_eq_mul,
        hPlane, hp, hq]
  · refine ⟨-1, Or.inr (Or.inl rfl), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, zsmul_eq_mul,
        hPlane, hp, hq]

private theorem mono_axial_reflection_gram (g : Fin 4 → ℝ) :
    (cpgCast monoclinicAxialReflection)ᵀ * monoclinicGram g * cpgCast monoclinicAxialReflection =
      monoclinicGram g := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [monoclinicAxialReflection, monoclinicGram, cpgCast_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]

private def monoCenterInverseTwice : MonoMatrix :=
  !![1, 0, 1; 0, 1, 0; 1, 0, -1]

private theorem mono_center_mul_inverse :
    monoclinicCenteredBasisTwice * monoCenterInverseTwice = (2 : ℤ) • (1 : MonoMatrix) := by
  decide +kernel

private theorem mono_center_inverse_mul :
    monoCenterInverseTwice * monoclinicCenteredBasisTwice = (2 : ℤ) • (1 : MonoMatrix) := by
  decide +kernel

private theorem mono_center_reflection :
    monoclinicCenteredBasisTwice * monoclinicCenteredReflection =
      monoclinicAxialReflection * monoclinicCenteredBasisTwice := by
  decide +kernel

private theorem mono_centered_gram_scaled (g : Fin 4 → ℝ) :
    monoclinicCenteredGram g =
      (1 / 4 : ℝ) • ((cpgCast monoclinicCenteredBasisTwice)ᵀ * monoclinicGram g *
        cpgCast monoclinicCenteredBasisTwice) := by
  unfold monoclinicCenteredGram
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num

private theorem mono_centered_reflection_gram (g : Fin 4 → ℝ) :
    (cpgCast monoclinicCenteredReflection)ᵀ * monoclinicCenteredGram g *
      cpgCast monoclinicCenteredReflection = monoclinicCenteredGram g := by
  let B := cpgCast monoclinicCenteredBasisTwice
  let R := cpgCast monoclinicAxialReflection
  let X := cpgCast monoclinicCenteredReflection
  have hInter : B * X = R * B := by
    simpa only [map_mul, B, R, X] using congrArg cpgCast mono_center_reflection
  rw [mono_centered_gram_scaled, Matrix.mul_smul, Matrix.smul_mul]
  change (1 / 4 : ℝ) • (Xᵀ * (Bᵀ * monoclinicGram g * B) * X) =
    (1 / 4 : ℝ) • (Bᵀ * monoclinicGram g * B)
  congr 1
  calc
    _ = (B * X)ᵀ * monoclinicGram g * (B * X) := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Bᵀ * (Rᵀ * monoclinicGram g * R) * B := by
      rw [hInter, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show Rᵀ * monoclinicGram g * R = monoclinicGram g from mono_axial_reflection_gram g]

private theorem mono_mulVec_injective {B C : Matrix (Fin 3) (Fin 3) ℝ} (h : C * B = 1) :
    Function.Injective B.mulVec := by
  refine Function.LeftInverse.injective (g := C.mulVec) (f := B.mulVec) ?_
  intro v
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

/-- Under rational independence, the primitive monoclinic Gram stabilizer
consists of identity, inversion, axial reflection, and its negative. -/
theorem monoclinic_primitive_gram_stabilizer (g : Fin 4 → ℝ) (hg : LinearIndependent ℚ g)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * monoclinicGram g * cpgCast M = monoclinicGram g ↔
      M = 1 ∨ M = -1 ∨ M = monoclinicAxialReflection ∨ M = -monoclinicAxialReflection := by
  constructor
  · intro h
    have hOne : (cpgCast M)ᵀ * monoclinicGram g * cpgCast M = ((1 : ℤ) : ℝ) ^ 2 • monoclinicGram g := by
      simpa using h
    obtain ⟨L, hL, hEq⟩ := mono_scaled_isometry g hg M 1 one_ne_zero hOne
    have hML : M = L := by simpa using hEq
    exact hML.symm ▸ hL
  · rintro (rfl | rfl | rfl | rfl) <;> simp [mono_axial_reflection_gram g]

/-- Under the same condition, the centered primitive Gram stabilizer has
the four matrices obtained by sign and exchange of the half-diagonal axes. -/
theorem monoclinic_centered_gram_stabilizer (g : Fin 4 → ℝ) (hg : LinearIndependent ℚ g)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * monoclinicCenteredGram g * cpgCast M = monoclinicCenteredGram g ↔
      M = 1 ∨ M = -1 ∨ M = monoclinicCenteredReflection ∨ M = -monoclinicCenteredReflection := by
  constructor
  · intro h
    let H := monoclinicCenteredBasisTwice
    let K := monoCenterInverseTwice
    let B := cpgCast H
    let C := cpgCast K
    let R := monoclinicAxialReflection
    let X := monoclinicCenteredReflection
    let G := monoclinicGram g
    let A := cpgCast M
    let N := H * M * K
    have hHK : H * K = (2 : ℤ) • (1 : MonoMatrix) := mono_center_mul_inverse
    have hKH : K * H = (2 : ℤ) • (1 : MonoMatrix) := mono_center_inverse_mul
    have hInter : H * X = R * H := mono_center_reflection
    have hBC : B * C = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
      simpa only [map_mul, mono_cast_smul, map_one, Int.cast_ofNat, B, C] using congrArg cpgCast hHK
    rw [mono_centered_gram_scaled, Matrix.mul_smul, Matrix.smul_mul] at h
    have hCong : Aᵀ * (Bᵀ * G * B) * A = Bᵀ * G * B :=
      smul_right_injective (Matrix (Fin 3) (Fin 3) ℝ) (by norm_num : (1 / 4 : ℝ) ≠ 0) h
    have hN : (cpgCast N)ᵀ * G * cpgCast N = ((2 : ℤ) : ℝ) ^ 2 • G := by
      have hCast : cpgCast N = B * A * C := by simp only [N, map_mul, B, A, C]
      calc
        _ = Cᵀ * (Aᵀ * (Bᵀ * G * B) * A) * C := by
          simp only [hCast, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (B * C)ᵀ * G * (B * C) := by
          rw [hCong, Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [hBC, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
            Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
          norm_num
    obtain ⟨L, hL, hEq⟩ := mono_scaled_isometry g hg N 2 (by decide) hN
    have hRel : H * M = L * H := by
      have hMul := congrArg (fun Q : MonoMatrix => Q * H) hEq
      have hScaled : (2 : ℤ) • (H * M) = (2 : ℤ) • (L * H) := by
        simpa only [N, Matrix.mul_assoc, hKH, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one] using hMul
      exact smul_right_injective MonoMatrix (by decide : (2 : ℤ) ≠ 0) hScaled
    have hRecover (P : MonoMatrix) (hP : H * P = L * H) : M = P := by
      have hMul := congrArg (fun Q : MonoMatrix => K * Q) (hRel.trans hP.symm)
      have hScaled : (2 : ℤ) • M = (2 : ℤ) • P := by
        simpa only [← Matrix.mul_assoc, hKH, Matrix.smul_mul, Matrix.one_mul] using hMul
      exact smul_right_injective MonoMatrix (by decide : (2 : ℤ) ≠ 0) hScaled
    rcases hL with rfl | rfl | hL | hL
    · exact Or.inl (hRecover 1 (by simp))
    · exact Or.inr (Or.inl (hRecover (-1) (by simp)))
    · exact Or.inr (Or.inr (Or.inl (hRecover X (by rw [hL]; exact hInter))))
    · exact Or.inr (Or.inr (Or.inr (hRecover (-X) (by
        rw [hL, Matrix.mul_neg, Matrix.neg_mul, hInter]))))
  · rintro (rfl | rfl | rfl | rfl) <;> simp [mono_centered_reflection_gram g]

/-- The independence hypotheses have simultaneous positive-definite
witnesses for the primitive and centered models. -/
theorem monoclinic_gram_positive_independent_exists :
    ∃ g : Fin 4 → ℝ, LinearIndependent ℚ g ∧
      (monoclinicGram g).PosDef ∧ (monoclinicCenteredGram g).PosDef := by
  obtain ⟨t, _, _, hIndep, hPos⟩ := triclinic_gram_positive_independent_exists
  let f : Fin 4 → Fin 6 := Fin.castLE (by decide)
  let g : Fin 4 → ℝ := fun i => t ^ (i : ℕ)
  let S := triclinicGram (fun i : Fin 6 => t ^ (i : ℕ))
  let R := cpgCast monoclinicAxialReflection
  have hG : LinearIndependent ℚ g := hIndep.comp f (Fin.castLE_injective _)
  have hRS : R * R = 1 := by
    have h : monoclinicAxialReflection * monoclinicAxialReflection = 1 := by decide +kernel
    simpa only [R, map_mul, map_one] using congrArg cpgCast h
  have hPosR : (Rᵀ * S * R).PosDef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPos.conjTranspose_mul_mul_same (mono_mulVec_injective hRS)
  have hMean : monoclinicGram g = (1 / 2 : ℝ) • (S + Rᵀ * S * R) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [monoclinicGram, triclinicGram, S, R, g, monoclinicAxialReflection,
        cpgCast_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
        smul_eq_mul, Fin.sum_univ_three] <;> ring
  have hPrimitive : (monoclinicGram g).PosDef := by
    rw [hMean]
    exact (hPos.add hPosR).smul (by norm_num)
  let B := (1 / 2 : ℝ) • cpgCast monoclinicCenteredBasisTwice
  let C := cpgCast monoCenterInverseTwice
  have hCB : C * B = 1 := by
    change cpgCast monoCenterInverseTwice *
      ((1 / 2 : ℝ) • cpgCast monoclinicCenteredBasisTwice) = 1
    rw [Matrix.mul_smul, ← map_mul, mono_center_inverse_mul, mono_cast_smul, map_one, smul_smul]
    norm_num
  have hCentered : (monoclinicCenteredGram g).PosDef := by
    simpa only [monoclinicCenteredGram, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPrimitive.conjTranspose_mul_mul_same (mono_mulVec_injective hCB)
  exact ⟨g, hG, hPrimitive, hCentered⟩

end Coelestis.SolidState
