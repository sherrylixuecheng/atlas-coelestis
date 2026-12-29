import Coelestis.SolidState.PrimitiveCubicHolohedry
import Coelestis.SolidState.PrimitiveRhombohedralHolohedry

/-!
# SS-55 · Exact centered cubic stabilizers in the rhombohedral primitive coordinates

The two nonzero exceptional rhombohedral ratios are `−1/3` (BCC) and
`1/2` (FCC). Here the Boolean selects FCC when true and BCC when false.
The columns of the corresponding integer basis matrix are twice the
usual primitive vectors in conventional cubic coordinates. The two
basis matrices multiply to twice the identity.

Conjugating an integral Gram isometry by the basis gives an orthogonal
matrix whose double is integral. The three squares in each column of
that double sum to four, so modulo four all three entries are even.
The resulting integral orthogonal matrix belongs to the SS-51 cubic
table. Conversely every matrix in that table gives an integral
primitive-coordinate matrix by explicit conjugation.

The argument identifies the entire Gram stabilizers, including reflections.
It concerns lattice isometries rather than structure factors or cell
centering enumeration. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Columns are twice the BCC or FCC primitive vectors in unit conventional coordinates. -/
def centeredCubicBasisTwice (fcc : Bool) : Matrix (Fin 3) (Fin 3) ℤ :=
  if fcc then !![0, 1, 1; 1, 0, 1; 1, 1, 0]
  else !![-1, 1, 1; 1, -1, 1; 1, 1, -1]

/-- The two exceptional Gram forms, with common diagonal squared length A. -/
noncomputable def centeredCubicGram (fcc : Bool) (A : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  primitiveRhombohedralGram A (if fcc then A / 2 else -(A / 3))

/-- Pull back a conventional cubic operation to the centered primitive basis.
On the cubic table every numerator is even, so division is exact. -/
def centeredCubicPrimitiveMatrix (fcc : Bool) (P : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => (centeredCubicBasisTwice (!fcc) * P * centeredCubicBasisTwice fcc) i j / 2

private abbrev CIntMatrix := Matrix (Fin 3) (Fin 3) ℤ
private abbrev CRealMatrix := Matrix (Fin 3) (Fin 3) ℝ

private theorem cubic_center_basis_mul (fcc : Bool) :
    centeredCubicBasisTwice fcc * centeredCubicBasisTwice (!fcc) =
      (2 : ℤ) • (1 : CIntMatrix) := by
  cases fcc <;> decide +kernel

private theorem cubic_center_basis_mul_rev (fcc : Bool) :
    centeredCubicBasisTwice (!fcc) * centeredCubicBasisTwice fcc =
      (2 : ℤ) • (1 : CIntMatrix) := by
  cases fcc <;> decide +kernel

private theorem cubic_center_cast_smul (n : ℤ) (M : CIntMatrix) :
    cpgCast (n • M) = (n : ℝ) • cpgCast M := by
  ext i j
  rw [cpgCast_apply, Matrix.smul_apply, Matrix.smul_apply, cpgCast_apply, zsmul_eq_mul,
    Int.cast_mul, smul_eq_mul]
  simp

private theorem cubic_center_basis_real_mul (fcc : Bool) :
    cpgCast (centeredCubicBasisTwice fcc) * cpgCast (centeredCubicBasisTwice (!fcc)) =
      (2 : ℝ) • (1 : CRealMatrix) := by
  rw [← map_mul, cubic_center_basis_mul, cubic_center_cast_smul, map_one]
  norm_num

private theorem cubic_center_gram_scaled (fcc : Bool) (A : ℝ) :
    centeredCubicGram fcc A = (if fcc then A / 2 else A / 3) •
      ((cpgCast (centeredCubicBasisTwice fcc))ᵀ * cpgCast (centeredCubicBasisTwice fcc)) := by
  cases fcc <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [centeredCubicGram, primitiveRhombohedralGram, centeredCubicBasisTwice, cpgCast_apply,
      Matrix.transpose_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]


private theorem cubic_center_gram_iff (fcc : Bool) (A : ℝ) (hA : 0 < A) (M : CIntMatrix) :
    let X := cpgCast (centeredCubicBasisTwice fcc)
    (cpgCast M)ᵀ * centeredCubicGram fcc A * cpgCast M = centeredCubicGram fcc A ↔
      (X * cpgCast M)ᵀ * (X * cpgCast M) = Xᵀ * X := by
  dsimp only
  have hs : 0 < (if fcc then A / 2 else A / 3) := by cases fcc <;> simp <;> positivity
  rw [cubic_center_gram_scaled, Matrix.mul_smul, Matrix.smul_mul]
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  exact (smul_right_injective (M := CRealMatrix) hs.ne').eq_iff

private theorem cubic_center_conventional_scaled (fcc : Bool) (A : ℝ) (hA : 0 < A)
    (M : CIntMatrix) (h : (cpgCast M)ᵀ * centeredCubicGram fcc A * cpgCast M =
      centeredCubicGram fcc A) :
    let N := centeredCubicBasisTwice fcc * M * centeredCubicBasisTwice (!fcc)
    Nᵀ * N = (4 : ℤ) • (1 : CIntMatrix) := by
  dsimp only
  let X := cpgCast (centeredCubicBasisTwice fcc)
  let Y := cpgCast (centeredCubicBasisTwice (!fcc))
  have hG : (X * cpgCast M)ᵀ * (X * cpgCast M) = Xᵀ * X :=
    (cubic_center_gram_iff fcc A hA M).mp h
  apply cpgCast_injective
  simp only [map_mul, cpgCast_transpose, cubic_center_cast_smul, map_one, Int.cast_ofNat]
  change (X * cpgCast M * Y)ᵀ * (X * cpgCast M * Y) = (4 : ℝ) • (1 : CRealMatrix)
  calc
    _ = Yᵀ * ((X * cpgCast M)ᵀ * (X * cpgCast M)) * Y := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (X * Y)ᵀ * (X * Y) := by
      rw [hG, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [show X * Y = (2 : ℝ) • (1 : CRealMatrix) from cubic_center_basis_real_mul fcc,
        Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.one_mul]
      norm_num

private theorem cubic_center_scaled_entries_even (N : CIntMatrix)
    (hN : Nᵀ * N = (4 : ℤ) • (1 : CIntMatrix)) (i j : Fin 3) : (2 : ℤ) ∣ N i j := by
  have h := congrArg (fun Q : CIntMatrix => Q j j) hN
  have hSq : N 0 j ^ 2 + N 1 j ^ 2 + N 2 j ^ 2 = 4 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.smul_apply,
      Matrix.one_apply, pow_two, zsmul_eq_mul] using h
  have h0 := Int.sq_emod_four (N 0 j)
  have h1 := Int.sq_emod_four (N 1 j)
  have h2 := Int.sq_emod_four (N 2 j)
  have hMod : (N 0 j ^ 2 + N 1 j ^ 2 + N 2 j ^ 2) % 4 = 0 := by
    rw [hSq]
    decide
  have he0 : (2 : ℤ) ∣ N 0 j := by omega
  have he1 : (2 : ℤ) ∣ N 1 j := by omega
  have he2 : (2 : ℤ) ∣ N 2 j := by omega
  fin_cases i
  · exact he0
  · exact he1
  · exact he2

private theorem cubic_center_double_half (N : CIntMatrix) (h : ∀ i j, (2 : ℤ) ∣ N i j) :
    (2 : ℤ) • Matrix.of (fun i j => N i j / 2) = N := by
  ext i j
  rw [Matrix.smul_apply, Matrix.of_apply, zsmul_eq_mul]
  simpa only [Int.cast_id, id_eq] using
    (mul_comm (2 : ℤ) (N i j / 2)).trans (Int.ediv_mul_cancel (h i j))

private theorem cubic_center_pullback_even (fcc : Bool) (P : CIntMatrix) (hP : P ∈ cpgHolo false)
    (i j : Fin 3) : (2 : ℤ) ∣
      (centeredCubicBasisTwice (!fcc) * P * centeredCubicBasisTwice fcc) i j := by
  have h (fcc : Bool) : (cpgHolo false).all
      (fun P => decide (∀ i j : Fin 3, (2 : ℤ) ∣
        (centeredCubicBasisTwice (!fcc) * P * centeredCubicBasisTwice fcc) i j)) = true := by
    cases fcc <;> decide +kernel
  exact (of_decide_eq_true ((List.all_eq_true.mp (h fcc)) P hP)) i j

private theorem cubic_center_pullback_intertwines (fcc : Bool) (P : CIntMatrix)
    (hP : P ∈ cpgHolo false) :
    centeredCubicBasisTwice fcc * centeredCubicPrimitiveMatrix fcc P =
      P * centeredCubicBasisTwice fcc := by
  let H := centeredCubicBasisTwice fcc
  let K := centeredCubicBasisTwice (!fcc)
  let Q := centeredCubicPrimitiveMatrix fcc P
  have hQ : (2 : ℤ) • Q = K * P * H := cubic_center_double_half _ (cubic_center_pullback_even fcc P hP)
  have hMul := congrArg (fun L : CIntMatrix => H * L) hQ
  have hScaled : (2 : ℤ) • (H * Q) = (2 : ℤ) • (P * H) := by
    change H * ((2 : ℤ) • Q) = H * (K * P * H) at hMul
    rw [Matrix.mul_smul, ← Matrix.mul_assoc H, ← Matrix.mul_assoc H,
      show H * K = _ from cubic_center_basis_mul fcc, Matrix.smul_mul,
      Matrix.one_mul, Matrix.smul_mul] at hMul
    simpa only [Matrix.mul_assoc] using hMul
  exact smul_right_injective (M := CIntMatrix) (by decide : (2 : ℤ) ≠ 0) hScaled

private theorem cubic_center_from_table (fcc : Bool) (A : ℝ) (hA : 0 < A)
    (P : CIntMatrix) (hP : P ∈ cpgHolo false) :
    (cpgCast (centeredCubicPrimitiveMatrix fcc P))ᵀ * centeredCubicGram fcc A *
        cpgCast (centeredCubicPrimitiveMatrix fcc P) = centeredCubicGram fcc A := by
  let X := cpgCast (centeredCubicBasisTwice fcc)
  have hI : (cpgCast P)ᵀ * cpgCast P = 1 := by
    simpa using (primitive_cubic_gram_stabilizer 1 zero_lt_one P).mpr hP
  have hInter : X * cpgCast (centeredCubicPrimitiveMatrix fcc P) = cpgCast P * X := by
    simpa only [map_mul, X] using congrArg cpgCast (cubic_center_pullback_intertwines fcc P hP)
  apply (cubic_center_gram_iff fcc A hA _).mpr
  change (X * cpgCast (centeredCubicPrimitiveMatrix fcc P))ᵀ *
    (X * cpgCast (centeredCubicPrimitiveMatrix fcc P)) = Xᵀ * X
  rw [hInter, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Xᵀ, hI, Matrix.mul_one]

private theorem cubic_center_pullback_injective (fcc : Bool) {P Q : CIntMatrix}
    (hP : P ∈ cpgHolo false) (hQ : Q ∈ cpgHolo false)
    (h : centeredCubicPrimitiveMatrix fcc P = centeredCubicPrimitiveMatrix fcc Q) : P = Q := by
  let H := centeredCubicBasisTwice fcc
  let K := centeredCubicBasisTwice (!fcc)
  have hPH : H * centeredCubicPrimitiveMatrix fcc P = P * H :=
    cubic_center_pullback_intertwines fcc P hP
  have hQH : H * centeredCubicPrimitiveMatrix fcc Q = Q * H :=
    cubic_center_pullback_intertwines fcc Q hQ
  have hEq : P * H = Q * H := by rw [← hPH, h, hQH]
  have hMul := congrArg (fun L : CIntMatrix => L * K) hEq
  have hScaled : (2 : ℤ) • P = (2 : ℤ) • Q := by
    simpa only [Matrix.mul_assoc, show H * K = _ from cubic_center_basis_mul fcc,
      Matrix.mul_smul, Matrix.mul_one] using hMul
  exact smul_right_injective (M := CIntMatrix) (by decide : (2 : ℤ) ≠ 0) hScaled

/-- At either nonzero exceptional ratio and any positive squared scale,
the full integral stabilizer is the pullback of the conventional cubic table. -/
theorem centered_cubic_gram_stabilizer (fcc : Bool) (A : ℝ) (hA : 0 < A)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * centeredCubicGram fcc A * cpgCast M = centeredCubicGram fcc A ↔
      ∃ P ∈ cpgHolo false, M = centeredCubicPrimitiveMatrix fcc P := by
  constructor
  · intro h
    let H := centeredCubicBasisTwice fcc
    let K := centeredCubicBasisTwice (!fcc)
    let N := H * M * K
    let P : CIntMatrix := Matrix.of (fun i j => N i j / 2)
    have hN : Nᵀ * N = (4 : ℤ) • (1 : CIntMatrix) :=
      cubic_center_conventional_scaled fcc A hA M h
    have hDouble : (2 : ℤ) • P = N :=
      cubic_center_double_half N (cubic_center_scaled_entries_even N hN)
    have hOrth : Pᵀ * P = 1 := by
      rw [← hDouble, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hN
      have h4 : (4 : ℤ) • (Pᵀ * P) = (4 : ℤ) • (1 : CIntMatrix) := by norm_num at hN ⊢; exact hN
      exact smul_right_injective (M := CIntMatrix) (by decide : (4 : ℤ) ≠ 0) h4
    have hP : P ∈ cpgHolo false := by
      apply (primitive_cubic_gram_stabilizer 1 zero_lt_one P).mp
      simpa only [map_mul, map_one, cpgCast_transpose, one_smul, Matrix.mul_one] using
        congrArg cpgCast hOrth
    refine ⟨P, hP, ?_⟩
    have hKH : K * H = (2 : ℤ) • (1 : CIntMatrix) := cubic_center_basis_mul_rev fcc
    have hRight := congrArg (fun L : CIntMatrix => L * H) hDouble
    have hScaled : (2 : ℤ) • (P * H) = (2 : ℤ) • (H * M) := by
      simpa only [N, Matrix.mul_assoc, hKH, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
        using hRight
    have hInter : P * H = H * M :=
      smul_right_injective (M := CIntMatrix) (by decide : (2 : ℤ) ≠ 0) hScaled
    have hAlt : H * centeredCubicPrimitiveMatrix fcc P = P * H :=
      cubic_center_pullback_intertwines fcc P hP
    have hLeft := congrArg (fun L : CIntMatrix => K * L) (hInter.symm.trans hAlt.symm)
    have hLast : (2 : ℤ) • M = (2 : ℤ) • centeredCubicPrimitiveMatrix fcc P := by
      simpa only [← Matrix.mul_assoc, hKH, Matrix.smul_mul, Matrix.one_mul] using hLeft
    exact smul_right_injective (M := CIntMatrix) (by decide : (2 : ℤ) ≠ 0) hLast
  · rintro ⟨P, hP, hEq⟩
    rw [hEq]
    exact cubic_center_from_table fcc A hA P hP

/-- The complete centered cubic integral Gram stabilizer has order 48
for each of the two nonzero exceptional rhombohedral ratios. -/
theorem centered_cubic_gram_stabilizer_card (fcc : Bool) (A : ℝ) (hA : 0 < A) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * centeredCubicGram fcc A * cpgCast M = centeredCubicGram fcc A} = 48 := by
  let Center := {M : CIntMatrix //
    (cpgCast M)ᵀ * centeredCubicGram fcc A * cpgCast M = centeredCubicGram fcc A}
  let Cubic := {P : CIntMatrix // P ∈ cpgHolo false}
  let pull : Cubic → Center := fun P =>
    ⟨centeredCubicPrimitiveMatrix fcc P.val, cubic_center_from_table fcc A hA P.val P.property⟩
  have hInj : Function.Injective pull := fun P Q h =>
    Subtype.ext (cubic_center_pullback_injective fcc P.property Q.property
      (congrArg (fun M : Center => M.val) h))
  have hSurj : Function.Surjective pull := by
    intro M
    obtain ⟨P, hP, hEq⟩ := (centered_cubic_gram_stabilizer fcc A hA M.val).mp M.property
    exact ⟨⟨P,hP⟩, Subtype.ext hEq.symm⟩
  let e := Equiv.subtypeEquiv (Equiv.refl CIntMatrix)
    (fun P => primitive_cubic_gram_stabilizer 1 zero_lt_one P)
  have hCard : Nat.card Cubic = 48 :=
    (Nat.card_congr e).symm.trans (primitive_cubic_gram_stabilizer_card 1 zero_lt_one)
  exact (Nat.card_eq_of_bijective _ ⟨hInj,hSurj⟩).symm.trans hCard

end Coelestis.SolidState
