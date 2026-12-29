import Coelestis.Response.RPACasidaAlgebraicMultiplicity
import Coelestis.Response.RPASemidefiniteSpectrum
import Coelestis.Response.RPAZeroModes
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-! # RS-09 · Primary spaces of the complexified RPA matrix

For finite real input blocks with positive-definite difference block and
symmetric sum block, every nonzero primary space of the actual complexified
RPA matrix equals its ordinary eigenspace. This follows by equating its
algebraic and geometric multiplicities through the Hermitian Casida matrix.
The zero primary space is the kernel of the square, and the RPA operator maps
it onto the ordinary zero eigenspace. These two properties characterize size-two
zero Jordan blocks whenever zero modes exist. Real signed frequencies under
semidefinite stability are proved separately. -/

set_option autoImplicit false

open Matrix Module.End
open scoped MatrixOrder

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem hermitian_finrank_eigenspace (D : Matrix m m ℂ)
    (hD : D.IsHermitian) (μ : ℂ) :
    Module.finrank ℂ (eigenspace D.mulVecLin μ) = D.charpoly.rootMultiplicity μ := by
  let b := (hD.eigenvectorBasis).toBasis.map (WithLp.linearEquiv 2 ℂ (m → ℂ))
  let d : m → ℂ := fun i => hD.eigenvalues i
  have hDiag : D.mulVecLin = (diagonal d).toLin b b := by
    apply b.ext
    intro i
    have hBasis : D.mulVecLin (b i) = d i • b i := by
      simp only [b, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, WithLp.coe_linearEquiv,
        Matrix.mulVecLin_apply, d]
      rw [hD.mulVec_eigenvectorBasis i, RCLike.real_smul_eq_coe_smul (K := ℂ)]
      rfl
    rw [hBasis, Matrix.toLin_self]
    simp [Matrix.diagonal_apply, eq_comm]
  have hPrimary : maxGenEigenspace D.mulVecLin μ = eigenspace D.mulVecLin μ := by
    rw [hDiag, Matrix.maxGenEigenspace_toLin_diagonal_eq_eigenspace]
  rw [← hPrimary, LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin]

/-- Away from zero, generalized RPA eigenvectors are ordinary eigenvectors. -/
theorem rpa_complex_nonzero_primary_eq_eigenspace
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (hP : (A + B).IsSymm)
    (ω : ℂ) (hω : ω ≠ 0) :
    let f := ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).mulVecLin
    maxGenEigenspace f ω = eigenspace f ω := by
  dsimp only
  let f := ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).mulVecLin
  let C := QM.ManyBody.casidaMatrix A B
  let D := C.map Complex.ofReal
  let J := CFC.sqrt (A - B)
  have hJ : J.IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A - B))).isHermitian
  have hC : C.IsHermitian := by
    simpa only [C, QM.ManyBody.casidaMatrix, J, hJ.eq] using
      Matrix.isHermitian_conjTranspose_mul_mul J (Matrix.isHermitian_iff_isSymm.mpr hP)
  have hD : D.IsHermitian := hC.map Complex.ofReal (fun r => (Complex.conj_ofReal r).symm)
  obtain ⟨e⟩ := rpa_complex_casida_eigenspaces A B hS ω
  change maxGenEigenspace f ω = eigenspace f ω
  symm
  apply Submodule.eq_of_le_of_finrank_le eigenspace_le_maxGenEigenspace
  rw [LinearMap.finrank_maxGenEigenspace_eq, Matrix.charpoly_mulVecLin,
    rpa_complex_rootMultiplicity A B hS ω, ite_eq_right hω, one_mul, e.finrank_eq,
    hermitian_finrank_eigenspace D hD]

private theorem complexified_mulVec_parts {n : Type*} [Fintype n]
    (R : Matrix n n ℝ) (u : n → ℂ) :
    (fun i => ((R.map Complex.ofReal) *ᵥ u) i |>.re) = R *ᵥ (fun i => (u i).re) ∧
    (fun i => ((R.map Complex.ofReal) *ᵥ u) i |>.im) = R *ᵥ (fun i => (u i).im) := by
  constructor <;> funext i <;>
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.mul_re, Complex.mul_im]

private theorem complexified_mulVec_zero_iff {n : Type*} [Fintype n]
    (R : Matrix n n ℝ) (u : n → ℂ) :
    (R.map Complex.ofReal) *ᵥ u = 0 ↔
      R *ᵥ (fun i => (u i).re) = 0 ∧ R *ᵥ (fun i => (u i).im) = 0 := by
  rw [← (complexified_mulVec_parts R u).1, ← (complexified_mulVec_parts R u).2]
  constructor
  · intro h
    simp [h, Pi.zero_def]
  · rintro ⟨hRe, hIm⟩
    funext i
    apply Complex.ext
    · simpa using congrFun hRe i
    · simpa using congrFun hIm i

private theorem complexified_mulVec_pow {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (k : ℕ) :
    ((R ^ k).map Complex.ofReal).mulVecLin = ((R.map Complex.ofReal).mulVecLin) ^ k := by
  change ((Complex.ofRealHom.mapMatrix) (R ^ k)).mulVecLin =
    ((Complex.ofRealHom.mapMatrix R).mulVecLin) ^ k
  rw [map_pow, Matrix.mulVecLin_pow]

private theorem real_zero_lift (A B : Matrix m m ℝ) (hS : (A - B).PosDef)
    (u : m ⊕ m → ℝ) (hu : QM.ManyBody.rpaMatrix A B *ᵥ u = 0) :
    ∃ v, QM.ManyBody.rpaMatrix A B *ᵥ v = u := by
  by_cases h : u = 0
  · exact ⟨0, by simp [h]⟩
  · exact ⟨_, (rpa_zero_mode_length_two_lift A B hS u hu h).1⟩

/-- Over the complex scalars, the zero primary space stabilizes at the square
and the RPA operator takes it onto the ordinary zero eigenspace. -/
theorem rpa_complex_zero_primary_and_lift
    (A B : Matrix m m ℝ) (hS : (A - B).PosDef) (hP : (A + B).IsSymm) :
    let f := ((QM.ManyBody.rpaMatrix A B).map Complex.ofReal).mulVecLin
    maxGenEigenspace f 0 = genEigenspace f 0 2 ∧
      ∀ u ∈ eigenspace f 0, ∃ v ∈ genEigenspace f 0 2, f v = u := by
  dsimp only
  let R := QM.ManyBody.rpaMatrix A B
  let f := (R.map Complex.ofReal).mulVecLin
  have hAll := (rpa_zero_generalized_kernels A B hS hP).2.2
  have hGen (k : ℕ) (u : m ⊕ m → ℂ) :
      u ∈ genEigenspace f 0 k ↔ (R ^ k).map Complex.ofReal *ᵥ u = 0 := by
    rw [mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero]
    change (f ^ k) u = 0 ↔ ((R ^ k).map Complex.ofReal).mulVecLin u = 0
    rw [complexified_mulVec_pow]
  change maxGenEigenspace f 0 = genEigenspace f 0 2 ∧
    ∀ u ∈ eigenspace f 0, ∃ v ∈ genEigenspace f 0 2, f v = u
  refine ⟨le_antisymm ?_ (genEigenspace_le_maximal f 0 2), ?_⟩
  · intro u hu
    obtain ⟨k, hk⟩ := (mem_maxGenEigenspace f 0 u).mp hu
    rw [zero_smul, sub_zero] at hk
    have hBig : u ∈ genEigenspace f 0 (max k 2 : ℕ) :=
      (genEigenspace f 0).monotone (by exact_mod_cast le_max_left k 2)
        ((hGen k u).mpr (by rwa [← complexified_mulVec_pow R k] at hk))
    have hParts := (complexified_mulVec_zero_iff (R ^ max k 2) u).mp
      ((hGen (max k 2) u).mp hBig)
    exact (hGen 2 u).mpr ((complexified_mulVec_zero_iff (R ^ 2) u).mpr
      ⟨(hAll (max k 2) (le_max_right k 2) _).mp hParts.1,
        (hAll (max k 2) (le_max_right k 2) _).mp hParts.2⟩)
  · intro u hu
    have hZero : (R.map Complex.ofReal) *ᵥ u = 0 := by
      simpa [f] using (mem_eigenspace_iff.mp hu)
    obtain ⟨hRe, hIm⟩ := (complexified_mulVec_zero_iff R u).mp hZero
    obtain ⟨vRe, hvRe⟩ := real_zero_lift A B hS _ hRe
    obtain ⟨vIm, hvIm⟩ := real_zero_lift A B hS _ hIm
    let v : m ⊕ m → ℂ := fun i => ⟨vRe i, vIm i⟩
    have hV : f v = u := by
      change (R.map Complex.ofReal) *ᵥ v = u
      funext i
      apply Complex.ext
      · have h := congrFun (complexified_mulVec_parts R v).1 i
        exact h.trans (congrFun hvRe i)
      · have h := congrFun (complexified_mulVec_parts R v).2 i
        exact h.trans (congrFun hvIm i)
    refine ⟨v, (hGen 2 v).mpr ?_, hV⟩
    rw [← Matrix.mulVecLin_apply, complexified_mulVec_pow R 2]
    change (f ^ 2) v = 0
    rw [pow_two, mul_apply_eq_comp, hV]
    exact hZero

end Coelestis.Response
