import Coelestis.ManyBody.FermionicBlochMessiahAssembly

/-!
# MB-19 · A global canonical pair matrix

Index all modes by the finite dependent sum of singular fibers. The
fiberwise canonical bases assemble into a single unitary matrix. Its
normal block stays diagonal, and its anomalous block is one block-diagonal
matrix with identity hole slots, zero particle slots, and two-mode skew
blocks in every interior sector. The global index has a bijection with
the original mode labels.
-/

set_option autoImplicit false
open Matrix WithLp
open scoped Matrix InnerProductSpace
namespace Coelestis.ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem fermionic_pairing_matrix_coordinates
    {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℂ)
    (w : OrthonormalBasis κ ℂ (EuclideanSpace ℂ κ)) (i j : κ) :
    let Q := (EuclideanSpace.basisFun κ ℂ).toBasis.toMatrix w
    (Qᴴ * B * (Qᴴ)ᵀ) i j = ⟪w i, fermionicSkewConj B (w j)⟫_ℂ := by
  let Q := (EuclideanSpace.basisFun κ ℂ).toBasis.toMatrix w
  change (Qᴴ * B * (Qᴴ)ᵀ) i j = _
  have hQ (i j : κ) : Q i j = ofLp (w j) i := rfl
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, hQ]
  change ((Qᴴ * B) *ᵥ star (ofLp (w j))) i = _
  rw [← Matrix.mulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change (Qᴴ *ᵥ (B *ᵥ star (ofLp (w j)))) i =
    star (ofLp (w i)) ⬝ᵥ (B *ᵥ star (ofLp (w j)))
  rw [Matrix.mulVec]
  simp only [Matrix.conjTranspose_apply, hQ]
  rfl

private theorem fermionic_unitary_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Matrix.unitaryGroup ι ℂ) (e : κ ≃ ι) :
    U.val.submatrix e e ∈ Matrix.unitaryGroup κ ℂ := by
  have hleft : U.valᴴ * U.val = 1 := U.property.1
  have hright : U.val * U.valᴴ = 1 := U.property.2
  refine ⟨?_, ?_⟩
  · change (U.val.submatrix e e)ᴴ * U.val.submatrix e e = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      hleft, Matrix.submatrix_one_equiv]
  · change U.val.submatrix e e * (U.val.submatrix e e)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      hright, Matrix.submatrix_one_equiv]

set_option maxHeartbeats 800000 in
/-- Both factors are single global unitary matrices. The anomalous factor
has displayed canonical blocks, with a bijection from each interior
fiber's indices to complete pairs. -/
theorem fermionic_bloch_messiah_global (U V : Matrix ι ι ℂ)
    (hn : U * Uᴴ + V * Vᴴ = 1) (hp : U * Vᵀ + V * Uᵀ = 0) :
    ∃ p : ι → ℝ,
      let S := Set.range p
      letI : Fintype S := (Set.finite_range p).fintype
      letI : DecidableEq S := Classical.decEq S
      let κ (a : S) := {i : ι // p i = a.val}
      let σ := Σ a : S, κ a
      let e : σ ≃ ι := Equiv.sigmaSubtypeFiberEquiv p (fun a => a ∈ S) fun i => ⟨i, rfl⟩
      ∃ (L R : Matrix.unitaryGroup σ ℂ) (W : ∀ a : S, Matrix (κ a) (κ a) ℂ),
        U.submatrix e e = L.val * Matrix.diagonal (fun i : σ => (i.1.val : ℂ)) * R.valᴴ ∧
        V.submatrix e e = L.val * Matrix.blockDiagonal' W * R.valᵀ ∧
        ∀ a : S,
          (0 ≤ a.val ∧ a.val ≤ 1) ∧ (a.val = 0 → W a = 1) ∧ (a.val = 1 → W a = 0) ∧
          (0 < a.val → a.val < 1 → ∃ k : ℕ, ∃ pair : κ a ≃ Fin k × Fin 2,
            ∀ i j : κ a, W a i j =
              if (pair i).1 = (pair j).1 then (Real.sqrt (1 - a.val ^ 2) : ℂ) *
                (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (pair i).2 (pair j).2 else 0) := by
  classical
  obtain ⟨L, R, p, hU, hpRange, hV, hSep, hZero, hFib⟩ :=
    fermionic_bloch_messiah_assembly U V hn hp
  let S := Set.range p
  let κ (a : S) := {i : ι // p i = a.val}
  let σ := Σ a : S, κ a
  letI : Fintype S := (Set.finite_range p).fintype
  letI : DecidableEq S := Classical.decEq S
  let e : σ ≃ ι := Equiv.sigmaSubtypeFiberEquiv p (fun a => a ∈ S) fun i => ⟨i, rfl⟩
  let W := L.valᴴ * V * (R.valᴴ)ᵀ
  let B (a : S) : Matrix (κ a) (κ a) ℂ := W.submatrix Subtype.val Subtype.val
  have he (i : σ) : e i = i.2.val := by
    rcases i with ⟨a, i⟩
    rfl
  have hRange (a : S) : 0 ≤ a.val ∧ a.val ≤ 1 := by
    obtain ⟨i, hi⟩ := a.property
    rw [← hi]
    exact hpRange i
  have hlocal (a : S) :
      ∃ Q : Matrix.unitaryGroup (κ a) ℂ,
        let M := Q.valᴴ * B a * (Q.valᴴ)ᵀ
        (a.val = 0 → M = 1) ∧ (a.val = 1 → M = 0) ∧
          (0 < a.val → a.val < 1 → ∃ k : ℕ, ∃ pair : κ a ≃ Fin k × Fin 2,
            ∀ i j : κ a, M i j =
              if (pair i).1 = (pair j).1 then (Real.sqrt (1 - a.val ^ 2) : ℂ) *
                (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (pair i).2 (pair j).2 else 0) := by
    by_cases hzero : a.val = 0
    · have hB : B a = 1 := by
        ext i j
        have h := hZero i.val j.val (i.property.trans hzero)
        simpa only [B, W, Matrix.submatrix_apply, Matrix.one_apply, Subtype.coe_inj] using h
      refine ⟨1, ?_⟩
      simp [hB, hzero]
    by_cases hone : a.val = 1
    · have hB : B a = 0 := (hFib a.val).1 hone
      refine ⟨1, ?_⟩
      simp [hB, hone]
    have hap : 0 < a.val := lt_of_le_of_ne (hRange a).1 (Ne.symm hzero)
    have hal : a.val < 1 := lt_of_le_of_ne (hRange a).2 hone
    obtain ⟨k, w, hw⟩ := (hFib a.val).2 hap hal
    let f := EuclideanSpace.basisFun (κ a) ℂ
    let pair : κ a ≃ Fin k × Fin 2 := f.toBasis.indexEquiv w.toBasis
    let b := w.reindex pair.symm
    let Q : Matrix.unitaryGroup (κ a) ℂ :=
      ⟨f.toBasis.toMatrix b, f.toMatrix_orthonormalBasis_mem_unitary b⟩
    refine ⟨Q, fun h => (hzero h).elim, fun h => (hone h).elim, fun _ _ => ⟨k, pair, ?_⟩⟩
    intro i j
    rw [fermionic_pairing_matrix_coordinates (B a) b i j]
    rcases hi : pair i with ⟨ii, si⟩
    rcases hj : pair j with ⟨jj, sj⟩
    simpa [b, OrthonormalBasis.reindex_apply, hi, hj] using hw ii jj si sj
  choose Q hQ using hlocal
  let C (a : S) : Matrix (κ a) (κ a) ℂ := (Q a).val
  let Cstar (a : S) := (C a)ᴴ
  let T : Matrix σ σ ℂ := Matrix.blockDiagonal' C
  let M (a : S) := (Q a).valᴴ * B a * ((Q a).valᴴ)ᵀ
  have hTstar : Tᴴ = Matrix.blockDiagonal' Cstar := Matrix.blockDiagonal'_conjTranspose C
  have hblockMul (X Y : ∀ a : S, Matrix (κ a) (κ a) ℂ) :
      Matrix.blockDiagonal' X * Matrix.blockDiagonal' Y =
        Matrix.blockDiagonal' (fun a => X a * Y a) :=
    (Matrix.blockDiagonal'_mul X Y).symm
  have hTl : Tᴴ * T = 1 := by
    rw [hTstar]
    change Matrix.blockDiagonal' Cstar * Matrix.blockDiagonal' C = 1
    rw [hblockMul]
    have hunit : (fun a : S => Cstar a * C a) = 1 := funext fun a => (Q a).property.1
    rw [hunit]
    exact Matrix.blockDiagonal'_one
  have hTr : T * Tᴴ = 1 := mul_eq_one_comm.mp hTl
  let Tu : Matrix.unitaryGroup σ ℂ := ⟨T, hTl, hTr⟩
  let L₀ : Matrix.unitaryGroup σ ℂ := ⟨L.val.submatrix e e, fermionic_unitary_submatrix L e⟩
  let R₀ : Matrix.unitaryGroup σ ℂ := ⟨R.val.submatrix e e, fermionic_unitary_submatrix R e⟩
  let D : Matrix σ σ ℂ := Matrix.diagonal fun i : σ => (i.1.val : ℂ)
  let Ws := W.submatrix e e
  have hWs : Ws = Matrix.blockDiagonal' B := by
    ext ⟨a, i⟩ ⟨b, j⟩
    change W (e ⟨a, i⟩) (e ⟨b, j⟩) = _
    rw [he, he]
    by_cases h : a = b
    · subst b
      rw [Matrix.blockDiagonal'_apply_eq]
      rfl
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h]
      exact hSep i.val j.val (by
        rw [i.property, j.property]
        exact fun hval => h (Subtype.ext hval))
  have hD : (Matrix.diagonal (fun i => (p i : ℂ))).submatrix e e = D := by
    rw [Matrix.submatrix_diagonal_equiv]
    congr 1
    funext i
    change (p (e i) : ℂ) = _
    rw [he, i.2.property]
  have hTcomm : T * D * Tᴴ = D := by
    let d (a : S) (i : κ a) := (a.val : ℂ)
    have hd : D = Matrix.blockDiagonal' (fun a => Matrix.diagonal (d a)) :=
      (Matrix.blockDiagonal'_diagonal d).symm
    rw [hd, hTstar]
    change (Matrix.blockDiagonal' C * Matrix.blockDiagonal' (fun a => Matrix.diagonal (d a))) *
      Matrix.blockDiagonal' Cstar = _
    rw [hblockMul, hblockMul]
    apply congrArg Matrix.blockDiagonal'
    funext a
    have hda : Matrix.diagonal (d a) = (a.val : ℂ) • (1 : Matrix (κ a) (κ a) ℂ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, d, hij]
    have hunit : (Q a).val * (Q a).valᴴ = 1 := (Q a).property.2
    change (Q a).val * Matrix.diagonal (d a) * (Q a).valᴴ = _
    rw [hda, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hunit]
  have hWrot : Tᴴ * Ws * (Tᴴ)ᵀ = Matrix.blockDiagonal' M := by
    have htranspose : (Matrix.blockDiagonal' Cstar)ᵀ =
        Matrix.blockDiagonal' (fun a => (Cstar a)ᵀ) := Matrix.blockDiagonal'_transpose Cstar
    rw [hWs, hTstar, htranspose, hblockMul, hblockMul]
  have hTt : (Tᴴ)ᵀ * Tᵀ = 1 := by
    rw [← Matrix.transpose_mul, hTr, Matrix.transpose_one]
  have hWrec : T * Matrix.blockDiagonal' M * Tᵀ = Ws := by
    rw [← hWrot]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T Tᴴ, hTr, Matrix.one_mul]
    simp [hTt]
  refine ⟨p, L₀ * Tu, R₀ * Tu, M, ?_, ?_, ?_⟩
  · have h : U.submatrix e e = L₀.val * D * R₀.valᴴ := by
      rw [hU, ← Matrix.submatrix_mul_equiv _ _ e e e,
        ← Matrix.submatrix_mul_equiv _ _ e e e, hD] <;>
        simp [L₀, R₀, Matrix.conjTranspose_submatrix]
    change _ = (L₀.val * T) * D * (R₀.val * T)ᴴ
    rw [h, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T D, ← Matrix.mul_assoc (T * D) Tᴴ, hTcomm]
  · have h : V.submatrix e e = L₀.val * Ws * R₀.valᵀ := by
      rw [hV, ← Matrix.submatrix_mul_equiv _ _ e e e,
        ← Matrix.submatrix_mul_equiv _ _ e e e] <;> rfl
    change _ = (L₀.val * T) * Matrix.blockDiagonal' M * (R₀.val * T)ᵀ
    rw [h, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T (Matrix.blockDiagonal' M),
      ← Matrix.mul_assoc (T * Matrix.blockDiagonal' M) Tᵀ, hWrec]
  · intro a
    exact ⟨hRange a, hQ a⟩

end Coelestis.ManyBody
