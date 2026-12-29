import Coelestis.Response.RPAStability

/-!
# RS-09 · Complex RPA spectrum with a semidefinite sum block

Positive definiteness of the real difference block gives the Casida
coordinate change. At each complex frequency this change induces a
linear equivalence from the RPA eigenspace to the Casida eigenspace at
the squared frequency. A positive semidefinite sum block then forces
the full complex spectrum to consist of the signed real square roots
of the nonnegative Casida eigenvalues, allowing zero.

The proof uses the existing real intertwining and the spectral
decomposition of the real semidefinite Casida matrix. The equivalence
is a statement about geometric multiplicities.
-/

set_option autoImplicit false

open Matrix Module.End
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma matrix_intertwining_eigenspaces {n : Type*} [Fintype n] [DecidableEq n]
    (M N : Matrix n n ℂ) (U : (Matrix n n ℂ)ˣ)
    (hInter : (U : Matrix n n ℂ) * M = N * (U : Matrix n n ℂ)) (ω : ℂ) :
    Nonempty (eigenspace M.mulVecLin ω ≃ₗ[ℂ] eigenspace N.mulVecLin ω) := by
  let R := eigenspace M.mulVecLin ω
  let Q := eigenspace N.mulVecLin ω
  let V : Matrix n n ℂ := U
  let W : Matrix n n ℂ := ↑(U⁻¹)
  have hVW : V * W = 1 := U.val_inv
  have hWV : W * V = 1 := U.inv_val
  have hInter' : V * M = N * V := hInter
  have hBack : W * N = M * W := by
    calc
      W * N = W * (N * V) * W := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hVW, Matrix.mul_one]
      _ = W * (V * M) * W := by rw [← hInter']
      _ = M * W := by rw [← Matrix.mul_assoc W V M, hWV, Matrix.one_mul]
  let forward (u : R) : Q := ⟨V *ᵥ u.val, by
    have hu := mem_eigenspace_iff.mp u.property
    change M *ᵥ u.val = ω • u.val at hu
    apply mem_eigenspace_iff.mpr
    change N *ᵥ (V *ᵥ u.val) = ω • (V *ᵥ u.val)
    rw [mulVec_mulVec, ← hInter', ← mulVec_mulVec, hu, mulVec_smul]⟩
  let backward (q : Q) : R := ⟨W *ᵥ q.val, by
    have hq := mem_eigenspace_iff.mp q.property
    change N *ᵥ q.val = ω • q.val at hq
    apply mem_eigenspace_iff.mpr
    change M *ᵥ (W *ᵥ q.val) = ω • (W *ᵥ q.val)
    rw [mulVec_mulVec, ← hBack, ← mulVec_mulVec, hq, mulVec_smul]⟩
  refine ⟨?_⟩
  exact
    { toFun := forward
      invFun := backward
      left_inv := fun u => Subtype.ext (by
        change W *ᵥ (V *ᵥ u.val) = u.val
        rw [mulVec_mulVec, hWV, one_mulVec])
      right_inv := fun q => Subtype.ext (by
        change V *ᵥ (W *ᵥ q.val) = q.val
        rw [mulVec_mulVec, hVW, one_mulVec])
      map_add' := fun u v => Subtype.ext (Matrix.mulVec_add V u.val v.val)
      map_smul' := fun c u => Subtype.ext (Matrix.mulVec_smul V c u.val) }

private lemma casida_block_eigenspace_equiv (C : Matrix m m ℂ) (ω : ℂ) :
    Nonempty (eigenspace (fromBlocks (0 : Matrix m m ℂ) (1 : Matrix m m ℂ) C 0).mulVecLin ω ≃ₗ[ℂ]
      eigenspace C.mulVecLin (ω ^ 2)) := by
  let K := fromBlocks (0 : Matrix m m ℂ) (1 : Matrix m m ℂ) C 0
  let R := eigenspace K.mulVecLin ω
  let Q := eigenspace C.mulVecLin (ω ^ 2)
  have hAction (u : m ⊕ m → ℂ) :
      K *ᵥ u = Sum.elim (u ∘ Sum.inr) (C *ᵥ (u ∘ Sum.inl)) := by
    simp [K, Matrix.fromBlocks_mulVec]
  have hPair (u : R) :
      u.val ∘ Sum.inr = ω • (u.val ∘ Sum.inl) ∧
        C *ᵥ (u.val ∘ Sum.inl) = ω • (u.val ∘ Sum.inr) := by
    have he := mem_eigenspace_iff.mp u.property
    change K *ᵥ u.val = ω • u.val at he
    rw [hAction] at he
    exact ⟨funext fun i => congrFun he (Sum.inl i), funext fun i => congrFun he (Sum.inr i)⟩
  let forward (u : R) : Q := ⟨u.val ∘ Sum.inl, by
    apply mem_eigenspace_iff.mpr
    change C *ᵥ (u.val ∘ Sum.inl) = ω ^ 2 • (u.val ∘ Sum.inl)
    rw [(hPair u).2, (hPair u).1, smul_smul, sq]⟩
  let backward (q : Q) : R := ⟨Sum.elim q.val (ω • q.val), by
    have hq := mem_eigenspace_iff.mp q.property
    change C *ᵥ q.val = ω ^ 2 • q.val at hq
    apply mem_eigenspace_iff.mpr
    change K *ᵥ Sum.elim q.val (ω • q.val) = ω • Sum.elim q.val (ω • q.val)
    rw [hAction]
    funext i
    rcases i with i | i
    · rfl
    · change (C *ᵥ q.val) i = (ω • (ω • q.val)) i
      rw [hq, smul_smul, sq]⟩
  refine ⟨?_⟩
  exact
    { toFun := forward
      invFun := backward
      left_inv := fun u => Subtype.ext (by
        funext i
        rcases i with i | i
        · rfl
        · exact (congrFun (hPair u).1 i).symm)
      right_inv := fun q => Subtype.ext rfl
      map_add' := fun u v => Subtype.ext rfl
      map_smul' := fun c u => Subtype.ext rfl }

private lemma real_hermitian_complexified_spectrum (C : Matrix m m ℝ) (hC : C.IsHermitian) :
    spectrum ℂ (C.map Complex.ofReal) = Set.range (fun i => (hC.eigenvalues i : ℂ)) := by
  let f : Matrix m m ℝ →+* Matrix m m ℂ := Complex.ofRealHom.mapMatrix
  let V := Unitary.toUnits hC.eigenvectorUnitary
  let U := Units.map f.toMonoidHom V
  let E := diagonal hC.eigenvalues
  have hRe : C = (V : Matrix m m ℝ) * E * (↑(V⁻¹) : Matrix m m ℝ) := by
    change C = (hC.eigenvectorUnitary : Matrix m m ℝ) * E *
      star (hC.eigenvectorUnitary : Matrix m m ℝ)
    simpa only [E, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id,
      Function.comp_def, id_eq] using hC.spectral_theorem
  have hCplx : f C = (U : Matrix m m ℂ) * f E * (↑(U⁻¹) : Matrix m m ℂ) := by
    change f C = f (V : Matrix m m ℝ) * f E * f (↑(V⁻¹) : Matrix m m ℝ)
    simp only [hRe, map_mul]
  have hDiag : f E = diagonal (fun i => (hC.eigenvalues i : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [f, E, RingHom.mapMatrix_apply, hij]
  change spectrum ℂ (f C) = _
  rw [hCplx, spectrum.units_conjugate, hDiag, spectrum_diagonal]

/-- The complexified RPA and Casida eigenspaces are linearly isomorphic
at the frequency and its square, including frequency zero. -/
theorem rpa_complex_casida_eigenspaces
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (ω : ℂ) :
    Nonempty
      (eigenspace ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).mulVecLin ω ≃ₗ[ℂ]
        eigenspace ((QM.ManyBody.casidaMatrix A B).map Complex.ofReal).mulVecLin (ω ^ 2)) := by
  let R := QM.ManyBody.rpaMatrix A B
  let C := QM.ManyBody.casidaMatrix A B
  let K := fromBlocks (0 : Matrix m m ℝ) (1 : Matrix m m ℝ) C 0
  obtain ⟨T, hT⟩ := (rpa_casida_intertwining hS).1
  have hInter : (T : Matrix (m ⊕ m) (m ⊕ m) ℝ) * R = K * (T : Matrix (m ⊕ m) (m ⊕ m) ℝ) := by
    rw [hT]
    exact (rpa_casida_intertwining hS).2
  let f : Matrix (m ⊕ m) (m ⊕ m) ℝ →+* Matrix (m ⊕ m) (m ⊕ m) ℂ :=
    Complex.ofRealHom.mapMatrix
  let U := Units.map f.toMonoidHom T
  have hComplex : (U : Matrix (m ⊕ m) (m ⊕ m) ℂ) * f R =
      f K * (U : Matrix (m ⊕ m) (m ⊕ m) ℂ) := by
    change f (↑T) * f R = f K * f (↑T)
    simpa only [map_mul] using congrArg f hInter
  have hBlock : f K = fromBlocks 0 1 (C.map Complex.ofReal) 0 := by
    change K.map Complex.ofRealHom = _
    simp [K, fromBlocks_map]
    rfl
  obtain ⟨e⟩ := matrix_intertwining_eigenspaces (f R) (f K) U hComplex ω
  rw [hBlock] at e
  obtain ⟨k⟩ := casida_block_eigenspace_equiv (C.map Complex.ofReal) ω
  exact ⟨e.trans k⟩


/-- Under semidefinite stability all complex RPA frequencies are signed
real roots of nonnegative Casida eigenvalues. -/
theorem rpa_semidefinite_spectrum_signed_roots
    (A B : Matrix m m ℝ) (hP : (A + B).PosSemidef) (hS : (A - B).PosDef) (ω : ℂ) :
    let R := (QM.ManyBody.rpaMatrix A B).map Complex.ofReal
    let C := QM.ManyBody.casidaMatrix A B
    (ω ∈ spectrum ℂ R ↔ ω ^ 2 ∈ spectrum ℂ (C.map Complex.ofReal)) ∧
    (ω ∈ spectrum ℂ R ↔
      ∃ μ ∈ spectrum ℝ C, 0 ≤ μ ∧ (ω = (Real.sqrt μ : ℂ) ∨ ω = -(Real.sqrt μ : ℂ))) := by
  dsimp only
  let R := (QM.ManyBody.rpaMatrix A B).map Complex.ofReal
  let C := QM.ManyBody.casidaMatrix A B
  let J := CFC.sqrt (A - B)
  have hJ : J.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A - B))).isHermitian
  have hC : C.PosSemidef := by
    simpa only [C, QM.ManyBody.casidaMatrix, J, hJ.eq] using hP.conjTranspose_mul_mul_same J
  obtain ⟨e⟩ := rpa_complex_casida_eigenspaces A B hS ω
  have hMem : ω ∈ spectrum ℂ R ↔ ω ^ 2 ∈ spectrum ℂ (C.map Complex.ofReal) := by
    rw [← Matrix.spectrum_mulVecLin R, ← Matrix.spectrum_mulVecLin (C.map Complex.ofReal),
      ← hasEigenvalue_iff_mem_spectrum, ← hasEigenvalue_iff_mem_spectrum,
      hasEigenvalue_iff, hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
      ← Submodule.nontrivial_iff_ne_bot, ← Module.finrank_pos_iff (R := ℂ),
      ← Module.finrank_pos_iff (R := ℂ), e.finrank_eq]
  refine ⟨hMem, ?_⟩
  change (ω ∈ spectrum ℂ R) ↔ _
  rw [hMem, real_hermitian_complexified_spectrum C hC.isHermitian]
  constructor
  · rintro ⟨i, hi⟩
    let μ := hC.isHermitian.eigenvalues i
    have hμ : 0 ≤ μ := hC.eigenvalues_nonneg i
    have hSquare : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
      exact_mod_cast Real.sq_sqrt hμ
    have hωsq : ω ^ 2 = (Real.sqrt μ : ℂ) ^ 2 := hi.symm.trans hSquare.symm
    exact ⟨μ, hC.isHermitian.eigenvalues_mem_spectrum_real i, hμ,
      sq_eq_sq_iff_eq_or_eq_neg.mp hωsq⟩
  · rintro ⟨μ, hμC, hμ, hω⟩
    obtain ⟨i, hi⟩ := hC.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hμC
    have hSquare : (Real.sqrt μ : ℂ) ^ 2 = (μ : ℂ) := by
      exact_mod_cast Real.sq_sqrt hμ
    refine ⟨i, ?_⟩
    change (hC.isHermitian.eigenvalues i : ℂ) = ω ^ 2
    rw [hi]
    exact hSquare.symm.trans (sq_eq_sq_iff_eq_or_eq_neg.mpr hω).symm


end Coelestis.Response
