import Coelestis.SolidState.CenteredCubicHolohedry
import Coelestis.SolidState.PrimitiveTetragonalHolohedry

/-!
# SS-56 · Full metric stabilizer of a body-centred tetragonal lattice

In doubled conventional coordinates the body-centred tetragonal lattice
has the common-parity lattice of BCC; only the diagonal metric changes.
Normalize the basal squared length to one and let `t = c²/a² > 0`.
The primitive basis is the same doubled basis as in SS-55.

For generic `t`, twice the conventional conjugate of an integral symmetry
is integral. The axial equations for this matrix and its inverse, together
with parity, force preservation of the axial line. Parity then makes the
conventional conjugate integral and SS-49 identifies it. At `t=1` and
`t=2` a primitive Gram change of basis identifies the cubic enhancements.

This treats the full lattice metric and places no constraint on a chosen
neighbour list. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open scoped Matrix

namespace Coelestis.SolidState

/-- Gram in the doubled BCT primitive basis at normalized squared axial ratio `t`. -/
noncomputable def bodyTetragonalGram (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (cpgCast (centeredCubicBasisTwice false))ᵀ * Matrix.diagonal ![1, 1, t] *
    cpgCast (centeredCubicBasisTwice false)

/-- The integer change of primitive basis from cubic FCC to BCT coordinates at `t = 2`. -/
def bodyTetragonalFccBasis : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, -1, -1; -1, 0, 0; -1, -1, 0]

/-- At either cubic ratio, read a BCT matrix in the matching centered cubic primitive basis. -/
def bodyTetragonalCubicCoordinates (fcc : Bool) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    Matrix (Fin 3) (Fin 3) ℤ :=
  if fcc then !![0, -1, 0; 0, 1, -1; -1, 0, 1] * M * bodyTetragonalFccBasis else M

private abbrev IMatrix := Matrix (Fin 3) (Fin 3) ℤ
private abbrev RMatrix := Matrix (Fin 3) (Fin 3) ℝ
private abbrev H := centeredCubicBasisTwice false
private abbrev K := centeredCubicBasisTwice true
private abbrev D (t : ℝ) : RMatrix := Matrix.diagonal ![1, 1, t]

private theorem bct_cast_smul (n : ℤ) (P : IMatrix) :
    cpgCast (n • P) = (n : ℝ) • cpgCast P := by
  ext i j
  rw [cpgCast_apply, Matrix.smul_apply, Matrix.smul_apply, cpgCast_apply, zsmul_eq_mul,
    Int.cast_mul, smul_eq_mul]
  simp

private theorem bct_twice (N : IMatrix) (h : ∀ i j, (2 : ℤ) ∣ N i j) :
    (2 : ℤ) • Matrix.of (fun i j => N i j / 2) = N := by
  ext i j
  rw [Matrix.smul_apply, Matrix.of_apply, zsmul_eq_mul]
  simpa only [Int.cast_id, id_eq] using
    (mul_comm (2 : ℤ) (N i j / 2)).trans (Int.ediv_mul_cancel (h i j))

private theorem bct_HK : H * K = (2 : ℤ) • (1 : IMatrix) := by decide +kernel
private theorem bct_KH : K * H = (2 : ℤ) • (1 : IMatrix) := by decide +kernel

private theorem bct_real_HK :
    cpgCast H * ((1 / 2 : ℝ) • cpgCast K) = 1 := by
  rw [Matrix.mul_smul, ← map_mul, bct_HK, bct_cast_smul, map_one, smul_smul]
  norm_num

private theorem bct_transport (X Y S T G : RMatrix)
    (hXY : X * Y = 1) (hST : X * S = T * X) :
    Sᵀ * (Xᵀ * G * X) * S = Xᵀ * G * X ↔ Tᵀ * G * T = G := by
  have hWrap : (fun Z : RMatrix => Xᵀ * Z * X) (Tᵀ * G * T) =
      Sᵀ * (Xᵀ * G * X) * S := by
    calc
      _ = (T * X)ᵀ * G * (T * X) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (X * S)ᵀ * G * (X * S) := by rw [hST]
      _ = _ := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← hWrap]
  constructor
  · intro h
    have h' := congrArg (fun Z : RMatrix => Yᵀ * Z * Y) h
    have simplify (Z : RMatrix) : Yᵀ * (Xᵀ * Z * X) * Y = Z := by
      calc
        _ = (X * Y)ᵀ * Z * (X * Y) := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Z := by simp [hXY]
    exact (simplify _).symm.trans (h'.trans (simplify _))
  · intro h
    simp [h]

private theorem bct_primitive_iff (t : ℝ) (P : IMatrix) :
    (cpgCast P)ᵀ * D t * cpgCast P = D t ↔ primitiveTetragonalPreservesGram 1 t P := by
  have entry (i j : Fin 3) : ((cpgCast P)ᵀ * D t * cpgCast P) i j =
      orthorhombicGram ![1, 1, t] (fun k => P k i) (fun k => P k j) := by
    rw [Matrix.mul_apply]
    simp only [D, orthorhombicGram, Matrix.mul_diagonal, Matrix.transpose_apply, cpgCast_apply]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [← Matrix.ext_iff, primitiveTetragonalPreservesGram]
  simp only [D, entry, Matrix.diagonal_apply]

private theorem bct_scaled_conjugate (M : IMatrix) :
    cpgCast H * cpgCast M = ((1 / 2 : ℝ) • cpgCast (H * M * K)) * cpgCast H := by
  rw [Matrix.smul_mul, ← map_mul, ← map_mul, Matrix.mul_assoc (H * M) K H, bct_KH,
    Matrix.mul_smul, Matrix.mul_one, bct_cast_smul, smul_smul]
  norm_num

private theorem bct_scaled_metric (t : ℝ) (M : IMatrix)
    (hM : (cpgCast M)ᵀ * bodyTetragonalGram t * cpgCast M = bodyTetragonalGram t) :
    (cpgCast (H * M * K))ᵀ * D t * cpgCast (H * M * K) = (4 : ℝ) • D t := by
  let S := cpgCast (H * M * K)
  have hg := (bct_transport _ _ _ _ (D t) bct_real_HK (bct_scaled_conjugate M)).mp hM
  change (((1 / 2 : ℝ) • S)ᵀ * D t * ((1 / 2 : ℝ) • S)) = D t at hg
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hg
  have hz := congrArg (fun Z : RMatrix => (4 : ℝ) • Z) hg
  change (4 : ℝ) • (((1 / 2) * (1 / 2) : ℝ) • (Sᵀ * D t * S)) = (4 : ℝ) • D t at hz
  rwa [smul_smul, show (4 : ℝ) * ((1 / 2) * (1 / 2)) = 1 by norm_num, one_smul] at hz

private theorem bct_dual_metric (t : ℝ) (ht : t ≠ 0) (S : RMatrix)
    (h : Sᵀ * D t * S = (4 : ℝ) • D t) :
    S * D t⁻¹ * Sᵀ = (4 : ℝ) • D t⁻¹ := by
  have hinv : D t⁻¹ * D t = (1 : RMatrix) := by
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, ht]
  let L := (1 / 4 : ℝ) • (D t⁻¹ * Sᵀ * D t)
  have hL : L * S = 1 := by
    dsimp only [L]
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Sᵀ, h,
      Matrix.mul_smul, hinv, smul_smul]
    norm_num
  have hR : S * L = 1 := mul_eq_one_comm.mp hL
  have hs := congrArg (fun Z : RMatrix => Z * D t⁻¹) hR
  have hinv' : D t * D t⁻¹ = (1 : RMatrix) := mul_eq_one_comm.mp hinv
  change (S * ((1 / 4 : ℝ) • (D t⁻¹ * Sᵀ * D t))) * D t⁻¹ = 1 * D t⁻¹ at hs
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc S, Matrix.mul_assoc,
    Matrix.mul_assoc, hinv', Matrix.mul_one, Matrix.one_mul] at hs
  have hz := congrArg (fun Z : RMatrix => (4 : ℝ) • Z) hs
  change (4 : ℝ) • ((1 / 4 : ℝ) • (S * (D t⁻¹ * Sᵀ))) = (4 : ℝ) • D t⁻¹ at hz
  rwa [smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul, ← Matrix.mul_assoc] at hz

private theorem bct_column_residue (M : IMatrix) (i j : Fin 3) :
    (H * M * K) i j % 2 = (H * M * K) 2 j % 2 := by
  rw [Matrix.mul_assoc]
  fin_cases i <;>
    norm_num [centeredCubicBasisTwice, Matrix.mul_apply, Fin.sum_univ_three] <;> omega

private theorem bct_axial_row_even (M : IMatrix) :
    ((H * M * K) 2 0 + (H * M * K) 2 1 + (H * M * K) 2 2) % 2 = 0 := by
  let V := H * M
  change ((V * K) 2 0 + (V * K) 2 1 + (V * K) 2 2) % 2 = 0
  norm_num [centeredCubicBasisTwice, Matrix.mul_apply, Fin.sum_univ_three]
  omega

private theorem bct_original_axis (t : ℝ) (ht : 0 < t) (hBcc : t ≠ 1) (hFcc : t ≠ 2)
    (M : IMatrix) (h : (cpgCast (H * M * K))ᵀ * D t * cpgCast (H * M * K) =
      (4 : ℝ) • D t) : (H * M * K) 2 2 = 2 ∨ (H * M * K) 2 2 = -2 := by
  let N := H * M * K
  let x := N 0 2
  let y := N 1 2
  let u := N 2 0
  let v := N 2 1
  let z := N 2 2
  let X := x ^ 2 + y ^ 2
  let Y := u ^ 2 + v ^ 2
  let E := (4 : ℤ) - z ^ 2
  have hCol := congrArg (fun Z : RMatrix => Z 2 2) h
  have hRow := congrArg (fun Z : RMatrix => Z 2 2) (bct_dual_metric t ht.ne' _ h)
  have hc : (X : ℝ) = t * E := by
    simp only [X, E, Int.cast_add, Int.cast_pow, Int.cast_sub, Int.cast_ofNat]
    change (cpgCast N)ᵀ * D t * cpgCast N = _ at h
    change ((cpgCast N)ᵀ * D t * cpgCast N) 2 2 = _ at hCol
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, cpgCast_apply] at hCol
    dsimp only [x, y, z]
    nlinarith
  have hr : t * (Y : ℝ) = E := by
    change (cpgCast N * D t⁻¹ * (cpgCast N)ᵀ) 2 2 = _ at hRow
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, cpgCast_apply] at hRow
    simp only [Y, E, Int.cast_add, Int.cast_pow, Int.cast_sub, Int.cast_ofNat]
    dsimp only [u, v, z]
    field_simp [ht.ne'] at hRow
    nlinarith
  have hp : X * Y = E ^ 2 := by
    have hp' : (X : ℝ) * (Y : ℝ) = (E : ℝ) ^ 2 := by rw [hc, mul_right_comm, hr]; ring
    exact_mod_cast hp'
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hE : 0 ≤ E := by
    have hh : (0 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    rw [hc] at hh
    exact_mod_cast nonneg_of_mul_nonneg_right hh ht
  have hz4 : z ^ 2 ≤ 4 := by dsimp [E] at hE; omega
  have hzlo : -2 ≤ z := by nlinarith
  have hzhi : z ≤ 2 := by nlinarith
  have hxMod : x % 2 = z % 2 := bct_column_residue M 0 2
  have hyMod : y % 2 = z % 2 := bct_column_residue M 1 2
  have hrowMod : (u + v + z) % 2 = 0 := bct_axial_row_even M
  have odd_impossible (he : E = 3) (hOdd : z % 2 = 1) : False := by
    have hprod : X * Y = 9 := by simpa [he] using hp
    have hx1 : x ≡ 1 [ZMOD 2] := hxMod.trans hOdd
    have hy1 : y ≡ 1 [ZMOD 2] := hyMod.trans hOdd
    have hEven : X ≡ 0 [ZMOD 2] := (Int.ModEq.pow 2 hx1).add (Int.ModEq.pow 2 hy1)
    have hh := hEven.mul_right Y
    rw [hprod, zero_mul] at hh
    exact (by decide : ¬ (9 ≡ 0 [ZMOD 2])) hh
  change z = 2 ∨ z = -2
  by_contra! hne
  have hz : z = -1 ∨ z = 0 ∨ z = 1 := by omega
  rcases hz with hz | hz | hz
  · exact odd_impossible (by norm_num [E, hz]) (by norm_num [hz])
  · have hprod : X * Y = 16 := by simpa [E, hz] using hp
    have hxEven : x % 2 = 0 := by simpa [hz] using hxMod
    have hyEven : y % 2 = 0 := by simpa [hz] using hyMod
    have hX4 : X % 4 = 0 := by
      dsimp [X]
      rw [Int.add_emod, Int.sq_emod_four, Int.sq_emod_four, hxEven, hyEven]
      decide
    have hY2 : Y % 2 = 0 := by
      have hm : u ≡ v [ZMOD 2] := by change u % 2 = v % 2; omega
      have hb : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hb with hb | hb
      · have hv : v ≡ 0 [ZMOD 2] := hb
        exact (Int.ModEq.pow 2 (hm.trans hv)).add (Int.ModEq.pow 2 hv)
      · have hv : v ≡ 1 [ZMOD 2] := hb
        exact (Int.ModEq.pow 2 (hm.trans hv)).add (Int.ModEq.pow 2 hv)
    have hXne : X ≠ 0 := by intro he; rw [he, zero_mul] at hprod; omega
    have hXge : 4 ≤ X := by omega
    have hYpos : 0 < Y := by
      have hYnonneg : 0 ≤ Y := by dsimp [Y]; positivity
      by_contra! he
      have hYzero : Y = 0 := by omega
      rw [hYzero, mul_zero] at hprod
      omega
    have hYle : Y ≤ 4 := by
      nlinarith [mul_nonneg (show 0 ≤ X - 4 by omega) (show 0 ≤ Y by omega)]
    have hYvals : Y = 2 ∨ Y = 4 := by omega
    have he : (E : ℝ) = 4 := by norm_num [E, hz]
    rcases hYvals with hv2 | hv4
    · rw [hv2, he] at hr
      exact hFcc (by norm_num at hr; linarith)
    · rw [hv4, he] at hr
      exact hBcc (by norm_num at hr; linarith)
  · exact odd_impossible (by norm_num [E, hz]) (by norm_num [hz])

private theorem bct_conventional_integral (t : ℝ) (ht : 0 < t) (hBcc : t ≠ 1) (hFcc : t ≠ 2)
    (M : IMatrix) (h : (cpgCast (H * M * K))ᵀ * D t * cpgCast (H * M * K) =
      (4 : ℝ) • D t) : ∀ i j, (2 : ℤ) ∣ (H * M * K) i j := by
  let N := H * M * K
  have hz := bct_original_axis t ht hBcc hFcc M h
  have hzSq : (N 2 2 : ℝ) ^ 2 = 4 := by
    change N 2 2 = 2 ∨ N 2 2 = -2 at hz
    rcases hz with hz | hz <;> norm_num [hz]
  have hColumn := congrArg (fun Z : RMatrix => Z 2 2) h
  change ((cpgCast N)ᵀ * D t * cpgCast N) 2 2 = _ at hColumn
  norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, cpgCast_apply] at hColumn
  have hx : N 0 2 = 0 := by
    have hh : (N 0 2 : ℝ) = 0 := by nlinarith [sq_nonneg (N 1 2 : ℝ)]
    exact_mod_cast hh
  have hy : N 1 2 = 0 := by
    have hh : (N 1 2 : ℝ) = 0 := by nlinarith [sq_nonneg (N 0 2 : ℝ)]
    exact_mod_cast hh
  have hAxis (j : Fin 3) (hj : j ≠ 2) : N 2 j = 0 := by
    have he := congrArg (fun Z : RMatrix => Z 2 j) h
    change ((cpgCast N)ᵀ * D t * cpgCast N) 2 j = _ at he
    have hj' : (2 : Fin 3) ≠ j := Ne.symm hj
    norm_num [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three, cpgCast_apply, hx, hy, hj'] at he
    have hnz : N 2 2 ≠ 0 := by intro hz; norm_num [hz] at hzSq
    exact he.resolve_left (not_or_intro hnz ht.ne')
  intro i j
  apply Int.dvd_of_emod_eq_zero
  rw [bct_column_residue]
  change N 2 j % 2 = 0
  by_cases hj : j = 2
  · subst j
    change N 2 2 = 2 ∨ N 2 2 = -2 at hz
    rcases hz with hz | hz <;> norm_num [hz]
  · rw [hAxis j hj]
    decide

private theorem bct_pullback_table (p : Bool × (Fin 3 → Bool)) :
    H * centeredCubicPrimitiveMatrix false (primitiveTetragonalMatrix p) =
      primitiveTetragonalMatrix p * H := by
  have h : ∀ (s : Bool) (b : Fin 3 → Bool),
      H * centeredCubicPrimitiveMatrix false (primitiveTetragonalMatrix (s, b)) =
        primitiveTetragonalMatrix (s, b) * H := by decide +kernel
  exact h p.1 p.2

private theorem bct_cancel_H (P Q : IMatrix) (h : H * P = H * Q) : P = Q := by
  have h' := congrArg (fun X : IMatrix => K * X) h
  change K * (H * P) = K * (H * Q) at h'
  simp only [← Matrix.mul_assoc, bct_KH, Matrix.smul_mul, Matrix.one_mul] at h'
  exact smul_right_injective (M := IMatrix) (by decide : (2 : ℤ) ≠ 0) h'

/-- Away from the two cubic ratios the full stabilizer is the tetragonal sixteen-matrix table. -/
theorem body_tetragonal_gram_stabilizer (t : ℝ) (ht : 0 < t) (hBcc : t ≠ 1) (hFcc : t ≠ 2)
    (M : Matrix (Fin 3) (Fin 3) ℤ) :
    (cpgCast M)ᵀ * bodyTetragonalGram t * cpgCast M = bodyTetragonalGram t ↔
      ∃ p : Bool × (Fin 3 → Bool),
        M = centeredCubicPrimitiveMatrix false (primitiveTetragonalMatrix p) := by
  have h49 (P : IMatrix) := (bct_primitive_iff t P).trans
    (primitive_tetragonal_gram_stabilizer 1 t (by norm_num) ht (Ne.symm hBcc) P)
  constructor
  · intro hM
    let N := H * M * K
    let Q : IMatrix := Matrix.of fun i j => N i j / 2
    have hN := bct_scaled_metric t M hM
    have h2Q : (2 : ℤ) • Q = N := bct_twice N (bct_conventional_integral t ht hBcc hFcc M hN)
    have hq : (1 / 2 : ℝ) • cpgCast N = cpgCast Q := by
      rw [← h2Q, bct_cast_smul, smul_smul]
      norm_num
    have hI := bct_scaled_conjugate M
    change cpgCast H * cpgCast M = ((1 / 2 : ℝ) • cpgCast N) * cpgCast H at hI
    rw [hq] at hI
    have hg := (bct_transport _ _ _ _ (D t) bct_real_HK hI).mp hM
    obtain ⟨p, hp⟩ := (h49 Q).mp hg
    refine ⟨p, bct_cancel_H _ _ ?_⟩
    rw [bct_pullback_table]
    apply cpgCast_injective
    simpa only [map_mul, ← hp] using hI
  · rintro ⟨p, rfl⟩
    have hI := congrArg cpgCast (bct_pullback_table p)
    simp only [map_mul] at hI
    exact (bct_transport _ _ _ _ (D t) bct_real_HK hI).mpr ((h49 _).mpr ⟨p, rfl⟩)

private abbrev U := bodyTetragonalFccBasis
private abbrev V : IMatrix := !![0, -1, 0; 0, 1, -1; -1, 0, 1]

private theorem bct_UV : U * V = (1 : IMatrix) := by decide +kernel
private theorem bct_VU : V * U = (1 : IMatrix) := by decide +kernel

private theorem bct_bcc_gram : bodyTetragonalGram 1 = centeredCubicGram false 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bodyTetragonalGram, centeredCubicGram, centeredCubicBasisTwice,
      primitiveRhombohedralGram, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, cpgCast_apply, Fin.sum_univ_three]

private theorem bct_fcc_gram : (cpgCast U)ᵀ * bodyTetragonalGram 2 * cpgCast U =
    centeredCubicGram true 4 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bodyTetragonalGram, centeredCubicGram, centeredCubicBasisTwice, bodyTetragonalFccBasis,
      primitiveRhombohedralGram, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, cpgCast_apply, Fin.sum_univ_three]

private theorem bct_fcc_iff (M : IMatrix) :
    (cpgCast M)ᵀ * bodyTetragonalGram 2 * cpgCast M = bodyTetragonalGram 2 ↔
      (cpgCast (V * M * U))ᵀ * centeredCubicGram true 4 * cpgCast (V * M * U) =
        centeredCubicGram true 4 := by
  have hInter : U * (V * M * U) = M * U := by
    rw [← Matrix.mul_assoc U (V * M), ← Matrix.mul_assoc U V, bct_UV, Matrix.one_mul]
  have hInterR := congrArg cpgCast hInter
  simp only [map_mul] at hInterR
  have hUV : cpgCast U * cpgCast V = 1 := by rw [← map_mul, bct_UV, map_one]
  rw [← bct_fcc_gram]
  simpa only [map_mul] using (bct_transport _ _ _ _ _ hUV hInterR).symm

/-- The special metrics identify with the full BCC and FCC stabilizers in their primitive bases. -/
theorem body_tetragonal_gram_cubic (fcc : Bool) (M : Matrix (Fin 3) (Fin 3) ℤ) :
    let G := bodyTetragonalGram (if fcc then 2 else 1)
    let Q := bodyTetragonalCubicCoordinates fcc M
    (cpgCast M)ᵀ * G * cpgCast M = G ↔
      ∃ P ∈ cpgHolo false, Q = centeredCubicPrimitiveMatrix fcc P := by
  cases fcc
  · simpa only [Bool.false_eq_true, ↓reduceIte, bodyTetragonalCubicCoordinates, bct_bcc_gram] using
      (centered_cubic_gram_stabilizer false 3 (by norm_num) M)
  · simpa only [↓reduceIte, bodyTetragonalCubicCoordinates] using (bct_fcc_iff M).trans
      (centered_cubic_gram_stabilizer true 4 (by norm_num) (V * M * U))

private theorem bct_table_injective :
    Function.Injective (fun p => centeredCubicPrimitiveMatrix false (primitiveTetragonalMatrix p)) := by
  have h : ∀ (b c : Bool) (s t : Fin 3 → Bool),
      centeredCubicPrimitiveMatrix false (primitiveTetragonalMatrix (b, s)) =
        centeredCubicPrimitiveMatrix false (primitiveTetragonalMatrix (c, t)) →
      (b, s) = (c, t) := by decide +kernel
  intro p q hpq
  exact h p.1 q.1 p.2 q.2 hpq

/-- The full lattice stabilizer has order 48 precisely at the two cubic ratios, and 16 elsewhere. -/
theorem body_tetragonal_gram_stabilizer_card (t : ℝ) (ht : 0 < t) :
    Nat.card {M : Matrix (Fin 3) (Fin 3) ℤ //
      (cpgCast M)ᵀ * bodyTetragonalGram t * cpgCast M = bodyTetragonalGram t} =
        if t = 1 ∨ t = 2 then 48 else 16 := by
  by_cases hb : t = 1
  · subst t
    simpa only [bct_bcc_gram, true_or, ↓reduceIte] using
      centered_cubic_gram_stabilizer_card false 3 (by norm_num)
  by_cases hf : t = 2
  · subst t
    rw [if_pos (Or.inr rfl)]
    let F : IMatrix ≃ IMatrix :=
      { toFun := fun M => V * M * U
        invFun := fun P => U * P * V
        left_inv := fun M => by
          calc
            _ = (U * V) * M * (U * V) := by simp only [Matrix.mul_assoc]
            _ = M := by rw [bct_UV, Matrix.one_mul, Matrix.mul_one]
        right_inv := fun P => by
          calc
            _ = (V * U) * P * (V * U) := by simp only [Matrix.mul_assoc]
            _ = P := by rw [bct_VU, Matrix.one_mul, Matrix.mul_one] }
    let e : {M : IMatrix //
        (cpgCast M)ᵀ * bodyTetragonalGram 2 * cpgCast M = bodyTetragonalGram 2} ≃
        {P : IMatrix //
          (cpgCast P)ᵀ * centeredCubicGram true 4 * cpgCast P = centeredCubicGram true 4} :=
      Equiv.subtypeEquiv F (bct_fcc_iff)
    exact (Nat.card_congr e).trans (centered_cubic_gram_stabilizer_card true 4 (by norm_num))
  rw [if_neg (not_or_intro hb hf)]
  let f (p : Bool × (Fin 3 → Bool)) : {M : IMatrix //
      (cpgCast M)ᵀ * bodyTetragonalGram t * cpgCast M = bodyTetragonalGram t} :=
    ⟨_, (body_tetragonal_gram_stabilizer t ht hb hf _).mpr ⟨p, rfl⟩⟩
  have hinj : Function.Injective f := fun _ _ h => bct_table_injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective f := by
    intro ⟨M,hM⟩
    obtain ⟨p, hp⟩ := (body_tetragonal_gram_stabilizer t ht hb hf M).mp hM
    exact ⟨p, Subtype.ext hp.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)]
  simp [Nat.card_eq_fintype_card]

end Coelestis.SolidState
