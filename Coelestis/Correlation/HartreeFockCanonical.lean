import Coelestis.Correlation.HartreeFockMinimum
import QM.ManyBody.HartreeFockAufbau
import Mathlib.Analysis.Matrix.Spectrum

/-!
# CR-04 · Canonical orbitals at a finite Hartree–Fock minimum

For Hermitian one- and two-body integrals, a minimizing reference admits canonical orbitals with
real Fock eigenvalues. The occupied and virtual blocks diagonalize independently, preserving the
reference density and its minimizing energy. If these eigenvalues have a strict occupied–virtual
gap, the second-order Rayleigh–Schrödinger coefficient is the spin-orbital MP2 sum.

Proof sketch: Brillouin stationarity eliminates the cross blocks. The Hermitian matrix spectral
theorem supplies the two unitary changes of basis. The Fock matrix is covariant under a simultaneous
rotation of its integrals and density because it is the coefficient of the linear term of the
Hartree–Fock functional. CR-04.16 then gives the energy coefficient in the canonical basis.

The gap is an explicit condition. Zero one- and two-body integrals give a flat Fock spectrum.

Catalogue: CR-04.21–.23.
-/

set_option autoImplicit false

namespace Coelestis.Correlation

open Matrix QM.ManyBody Coelestis.ManyBody Coelestis.QuantumFoundations
open scoped Kronecker

variable {M N : ℕ}

set_option maxHeartbeats 800000 in
private theorem hermitian_ham_of_integrals (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) : (ham h V).IsHermitian := by
  have h₁ : (oneBody h)ᴴ = oneBody h := by
    simp only [oneBody, conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, hh.apply,
      ann, conjTranspose_conjTranspose]
    exact Finset.sum_comm
  have h₂ : (twoBody V)ᴴ = twoBody V := by
    rw [twoBody_eq_pair]
    simp only [conjTranspose_smul, star_inv₀, star_ofNat, conjTranspose_sum,
      conjTranspose_mul, hV.apply]
    apply congrArg ((2⁻¹ : ℂ) • ·)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [ann, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [IsHermitian, ham, conjTranspose_add, h₁, h₂]

private theorem fockMatrix_eq_fockMat_ref (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) (s : Finset (Fin M)) :
    fockMatrix h V s = fockMat h V (rdm1 (slaterState 1 s)) := by
  rw [slaterState_one, show det s = EuclideanSpace.single s 1 from rfl, rdm1_single]
  ext p q
  simp only [fockMatrix, fockMat, of_apply, diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem pairForm_rotate (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (u A B : Matrix (Fin M) (Fin M) ℂ) :
    pairForm V (u.map star * A * uᵀ) (u.map star * B * uᵀ) =
      pairForm ((u ⊗ₖ u)ᴴ * V * (u ⊗ₖ u)) A B := by
  have hkr : (u.map star * A * uᵀ) ⊗ₖ (u.map star * B * uᵀ) =
      (u.map star ⊗ₖ u.map star) * (A ⊗ₖ B) * (uᵀ ⊗ₖ uᵀ) := by
    rw [mul_kronecker_mul, mul_kronecker_mul]
  rw [pairForm_eq_kronecker, pairForm_eq_kronecker, hkr, sum_mul_apply_conj,
    sum_mul_apply_conj, kronecker_map_star_transpose, kronecker_transpose_transpose,
    Matrix.mul_assoc _ (V.submatrix id Prod.swap), submatrix_swap_mul_kronecker,
    mul_submatrix_id_swap, ← Matrix.mul_assoc]

private theorem fockMat_rotate (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (u A : Matrix (Fin M) (Fin M) ℂ) :
    fockMat (uᴴ * h * u) ((u ⊗ₖ u)ᴴ * V * (u ⊗ₖ u)) A =
      uᴴ * fockMat h V (u.map star * A * uᵀ) * u := by
  have hstar : (u.map star)ᵀ = uᴴ := by ext; simp
  have hpair (B : Matrix (Fin M) (Fin M) ℂ) :
      (∑ a, ∑ b, fockMat (uᴴ * h * u) ((u ⊗ₖ u)ᴴ * V * (u ⊗ₖ u)) A a b * B a b) =
        ∑ a, ∑ b, (uᴴ * fockMat h V (u.map star * A * uᵀ) * u) a b * B a b := by
    conv_rhs =>
      rw [← hstar, ← transpose_transpose u, ← sum_mul_apply_conj, transpose_transpose,
        ← linear_eq_fockMat, pairForm_rotate, pairForm_rotate, sum_mul_apply_conj,
        hstar, transpose_transpose, linear_eq_fockMat]
  ext i j
  classical
  simpa only [Matrix.single_apply, ite_and, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero] using
    hpair (Matrix.single i j 1)

set_option maxHeartbeats 800000 in
private theorem canonical_block_rotation (F : Matrix (Fin M) (Fin M) ℂ) (s : Finset (Fin M))
    (hF : F.IsHermitian) (hcross : ∀ i ∈ s, ∀ a ∉ s, F a i = 0) :
    ∃ u ∈ unitaryGroup (Fin M) ℂ, ∃ ε : Fin M → ℝ,
      uᴴ * F * u = diagonal (fun i => (ε i : ℂ)) ∧
      u.map star * rdm1 (slaterState 1 s) * uᵀ = rdm1 (slaterState 1 s) := by
  let e := Equiv.sumCompl (fun i : Fin M => i ∈ s)
  let A : Matrix {i // i ∈ s} {i // i ∈ s} ℂ := F.submatrix Subtype.val Subtype.val
  let B : Matrix {i // i ∉ s} {i // i ∉ s} ℂ := F.submatrix Subtype.val Subtype.val
  have hA : A.IsHermitian := hF.submatrix _
  have hB : B.IsHermitian := hF.submatrix _
  let U : Matrix {i // i ∈ s} {i // i ∈ s} ℂ := hA.eigenvectorUnitary
  let W : Matrix {i // i ∉ s} {i // i ∉ s} ℂ := hB.eigenvectorUnitary
  let R := fromBlocks U 0 0 W
  let u := R.submatrix e.symm e.symm
  let d := Sum.elim hA.eigenvalues hB.eigenvalues
  have hUW : U * Uᴴ = 1 := (mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property)
  have hWW : W * Wᴴ = 1 := (mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.property)
  have huR : R * Rᴴ = 1 := by
    simp [R, fromBlocks_conjTranspose, fromBlocks_multiply, hUW, hWW]
  have hu : u ∈ unitaryGroup (Fin M) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    change R.submatrix e.symm e.symm * (R.submatrix e.symm e.symm)ᴴ = 1
    rw [conjTranspose_submatrix, submatrix_mul_equiv, huR, submatrix_one_equiv]
  have hFblk : F.submatrix e e = fromBlocks A 0 0 B := by
    ext (i | a) (j | b)
    · rfl
    · change F i b = 0
      rw [← hF.apply, hcross i i.property b b.property, star_zero]
    · exact hcross j j.property a a.property
    · rfl
  have hAr : Uᴴ * A * U = diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
    simpa only [U, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hBr : Wᴴ * B * W = diagonal (fun i => (hB.eigenvalues i : ℂ)) := by
    simpa only [W, Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using
      hB.conjStarAlgAut_star_eigenvectorUnitary
  have hd : Rᴴ * F.submatrix e e * R = diagonal (fun i => (d i : ℂ)) := by
    rw [hFblk]
    simp [R, fromBlocks_conjTranspose, fromBlocks_multiply, hAr, hBr,
      fromBlocks_diagonal, d]
  have hD₀ : rdm1 (slaterState 1 s) = diagonal (fun i => if i ∈ s then 1 else 0) := by
    rw [slaterState_one, show det s = EuclideanSpace.single s 1 from rfl, rdm1_single]
  let D := rdm1 (slaterState 1 s)
  have hDb : D.submatrix e e = fromBlocks 1 0 0 0 := by
    change (rdm1 (slaterState 1 s)).submatrix e e = _
    rw [hD₀, submatrix_diagonal_equiv]
    have hblocks : (fromBlocks 1 0 0 0 : Matrix ({i // i ∈ s} ⊕ {i // i ∉ s})
        ({i // i ∈ s} ⊕ {i // i ∉ s}) ℂ) =
        diagonal (Sum.elim (fun _ => 1) (fun _ => 0)) := by
      rw [← fromBlocks_diagonal, diagonal_one, diagonal_zero]
    rw [hblocks]
    apply congrArg diagonal
    funext i
    cases i with
    | inl i => simp [e, i.property]
    | inr i => simp [e, i.property]
  have hu' : u.submatrix e e = R := by
    ext i j
    change R (e.symm (e i)) (e.symm (e j)) = R i j
    rw [e.symm_apply_apply, e.symm_apply_apply]
  have heq {P Q : Matrix (Fin M) (Fin M) ℂ} (hPQ : P.submatrix e e = Q.submatrix e e) : P = Q := by
    ext i j
    have hij := congrArg (fun X => X (e.symm i) (e.symm j)) hPQ
    simpa only [submatrix_apply, e.apply_symm_apply] using hij
  have hDcomm : u * D = D * u := by
    apply heq
    rw [← submatrix_mul_equiv u D e e e, ← submatrix_mul_equiv D u e e e, hu', hDb]
    simp [R, fromBlocks_multiply]
  have hDt : Dᵀ = D := by
    change (rdm1 (slaterState 1 s))ᵀ = rdm1 (slaterState 1 s)
    rw [hD₀, diagonal_transpose]
  refine ⟨u, hu, d ∘ e.symm, ?_, ?_⟩
  · apply heq
    rw [← submatrix_mul_equiv (uᴴ * F) u e e e, ← submatrix_mul_equiv uᴴ F e e e,
      ← conjTranspose_submatrix, hu', hd, submatrix_diagonal_equiv]
    apply congrArg diagonal
    funext i
    change (d i : ℂ) = (d (e.symm (e i)) : ℂ)
    rw [e.symm_apply_apply]
  · apply transpose_injective
    have hs : (u.map star)ᵀ = uᴴ := by ext; simp
    rw [transpose_mul, transpose_mul, transpose_transpose, hs, hDt, ← Matrix.mul_assoc, hDcomm,
      Matrix.mul_assoc, show u * uᴴ = 1 from mem_unitaryGroup_iff.mp hu, Matrix.mul_one]

/-- A finite Hartree–Fock minimizer has an orthonormal orbital basis with the same occupied
density and a diagonal Fock matrix. -/
theorem exists_canonical_hartreeFock_minimum (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) (s : Finset (Fin M)) :
    ∃ w ∈ unitaryGroup (Fin M) ℂ, ∃ ε : Fin M → ℝ,
      (∀ u ∈ unitaryGroup (Fin M) ℂ,
        hfEnergy h V (rdm1 (slaterState w s)) ≤ hfEnergy h V (rdm1 (slaterState u s))) ∧
      fockMatrix (wᴴ * h * w) ((w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)) s =
        diagonal (fun i => (ε i : ℂ)) := by
  obtain ⟨w, hw, hmin, -, -, hstat, -⟩ := hartreeFock_min_rotated h V s
  let h' := wᴴ * h * w
  let V' := (w ⊗ₖ w)ᴴ * V * (w ⊗ₖ w)
  have hh' : h'.IsHermitian := by simpa [h', Matrix.mul_assoc] using
    isHermitian_conjTranspose_mul_mul w hh
  have hV' : V'.IsHermitian := by simpa [V', Matrix.mul_assoc] using
    isHermitian_conjTranspose_mul_mul (w ⊗ₖ w) hV
  have hF : (fockMatrix h' V' s).IsHermitian := by
    rw [fockMatrix_eq_fockMat_ref]
    exact fockMat_isHermitian h' V' hh' hV' (rdm1_isHermitian _)
  obtain ⟨u, hu, ε, hdiag, hρ⟩ := canonical_block_rotation _ s hF (fun _ hi _ ha =>
    fockMatrix_eq_zero h' V' (hermitian_ham_of_integrals h' V' hh' hV') hstat hi ha)
  have hmin' : rdm1 (slaterState (w * u) s) = rdm1 (slaterState w s) := by
    have hr' : rdm1 (slaterState u s) = rdm1 (slaterState 1 s) := by
      rw [← hρ, ← rdm1_modeRotOp hu, ← slaterState_mul hu, Matrix.mul_one]
    rw [slaterState_mul hw, rdm1_modeRotOp hw, hr', ← rdm1_modeRotOp hw, ← slaterState_mul hw,
      Matrix.mul_one]
  refine ⟨w * u, Submonoid.mul_mem _ hw hu, ε, ?_, ?_⟩
  · simpa only [hmin'] using hmin
  · rw [conjTranspose_mul, mul_kronecker_mul, conjTranspose_mul]
    have hrot : fockMatrix (uᴴ * h' * u) ((u ⊗ₖ u)ᴴ * V' * (u ⊗ₖ u)) s =
        uᴴ * fockMatrix h' V' s * u := by
      rw [fockMatrix_eq_fockMat_ref, fockMatrix_eq_fockMat_ref, fockMat_rotate, hρ]
    simpa only [h', V', Matrix.mul_assoc] using hrot.trans hdiag

/-- For an arbitrary canonical Hartree–Fock reference with strictly separated occupied and virtual
Fock eigenvalues, the recursive coefficients recover the reference energy through first order and
the nonpositive spin-orbital MP2 sum at second order. -/
theorem moller_plesset_of_canonical_hartreeFock (h : Matrix (Fin M) (Fin M) ℂ)
    (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
    (hh : h.IsHermitian) (hV : V.IsHermitian) (g : Determinant (Fin M) N) (ε : Fin M → ℝ)
    (hcanon : fockMatrix h V g.val = diagonal (fun i => (ε i : ℂ)))
    (hgap : ∀ i ∈ g.val, ∀ a ∉ g.val, ε i < ε a) :
    let E := rsEnergy (detEnergy ε) (mpFluctuation h V ε) g
    let E₂ := (1 / 4 : ℝ) * ∑ i ∈ g.val, ∑ j ∈ g.val, ∑ a ∈ g.valᶜ, ∑ b ∈ g.valᶜ,
      Complex.normSq (antisymmetrizedIntegral V i j a b) / (ε i + ε j - ε a - ε b)
    E 0 = ((∑ i ∈ g.val, ε i : ℝ) : ℂ) ∧
      E 0 + E 1 = ∑ i ∈ g.val, h i i +
        2⁻¹ * ∑ i ∈ g.val, ∑ j ∈ g.val, (V (i, j) (i, j) - V (i, j) (j, i)) ∧
      E 2 = (E₂ : ℂ) ∧ E₂ ≤ 0 := by
  have hFockBlock : ∀ i ∈ g.val, ∀ a ∉ g.val, fockMatrix h V g.val a i = 0 := by
    intro i hi a ha
    have hne : a ≠ i := fun e => ha (e.symm ▸ hi)
    rw [hcanon, diagonal_apply_ne _ hne]
  exact moller_plesset_of_slaterCondon h V ε g (hermitian_ham_of_integrals h V hh hV) hgap hFockBlock _ _
    (mp_rsEquations_existsUnique ε (mpFluctuation h V ε) g hgap).1

/-- With both occupied and virtual orbitals, zero integrals give no strict canonical Fock gap. -/
theorem zero_integrals_no_canonical_gap (s : Finset (Fin M))
    (i a : Fin M) (hi : i ∈ s) (ha : a ∉ s) (ε : Fin M → ℝ)
    (hcanon : fockMatrix 0 0 s = diagonal (fun p => (ε p : ℂ))) :
    ¬ (∀ j ∈ s, ∀ b ∉ s, ε j < ε b) := by
  intro hg
  have hz (j : Fin M) : ε j = 0 := by
    have he := congrArg (fun F : Matrix (Fin M) (Fin M) ℂ => (F j j).re) hcanon
    simpa [fockMatrix] using he.symm
  simpa [hz i, hz a] using hg i hi a ha

end Coelestis.Correlation
