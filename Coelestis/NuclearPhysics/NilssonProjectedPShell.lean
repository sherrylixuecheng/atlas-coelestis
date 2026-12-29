import Coelestis.NuclearPhysics.AxialRotorNilsson
import QM.AngularMomentum.Orbital
import Physlib.Relativity.PauliMatrices.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# NP-17 · The projected Nilsson Hamiltonian in the spherical N = 1 shell

Use dimensionless spherical oscillator units. In the polynomial Fock representation the creation
operator multiplies by `X i`, and the annihilation operator is `∂ᵢ`. The three monomials of total
occupation one are the orthonormal Cartesian p states (their factorial norms are one). Selecting
those coefficients compresses the operators to that shell. The native polynomial angular
momentum and Pauli spin matrices give the actual spin–orbit operator on the six product states.
The projected axial quadrupole `2 z² − x² − y²` has diagonal `(-1,-1,2)`; the orbital square is
`2 I`, so the centered orbital term vanishes for every coupling strength.

The signed deformation and spin–orbit couplings are arbitrary real parameters. Circular p
orbitals and spin labels give the axial blocks and the full characteristic polynomial. Setting
the deformation to zero recovers the four `j = 3/2` and two `j = 1/2` levels in the spherical limit,
with coincidence when the spin–orbit strength vanishes. This is the compression to the spherical
p shell, without oscillator shells of higher occupation or a change to anisotropic eigenfunctions.

Catalogue id: NP-17. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex Matrix MvPolynomial
open scoped BigOperators Kronecker

/-- Compress a polynomial operator between the three occupation-one monomials. -/
noncomputable def nilssonPCompression (F : QM.AngularMomentum.Poly3 → QM.AngularMomentum.Poly3) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => (F (MvPolynomial.X j)).coeff (Finsupp.single i 1)

/-- The coordinate in oscillator length units is `(a + a†)/√2`; its square is represented
here without first introducing a square-root denominator. -/
noncomputable def nilssonBargmannCoordinateSquared (a : Fin 3) (p : QM.AngularMomentum.Poly3) :
    QM.AngularMomentum.Poly3 :=
  let q := MvPolynomial.X a * p + MvPolynomial.pderiv a p
  (1 / 2 : ℂ) • (MvPolynomial.X a * q + MvPolynomial.pderiv a q)

/-- The dimensionless quadrupole on the full polynomial oscillator domain. -/
noncomputable def nilssonBargmannQuadrupole (p : QM.AngularMomentum.Poly3) :
    QM.AngularMomentum.Poly3 :=
  (2 : ℂ) • nilssonBargmannCoordinateSquared 2 p - nilssonBargmannCoordinateSquared 0 p -
    nilssonBargmannCoordinateSquared 1 p

/-- Compress `N + 3/2` and the axial quadrupole together. -/
noncomputable def nilssonPDeformedOscillator (deformation : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  nilssonPCompression fun p => (∑ a : Fin 3, MvPolynomial.X a * MvPolynomial.pderiv a p) +
    (3 / 2 : ℂ) • p + (deformation : ℂ) • nilssonBargmannQuadrupole p

/-- The three compressed orbital angular momenta obtained from the native polynomial action. -/
noncomputable def nilssonPOrbital (a : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  nilssonPCompression fun p => (![QM.AngularMomentum.Lx, QM.AngularMomentum.Ly,
    QM.AngularMomentum.Lz] a) p

/-- The spin operator is one half the corresponding Pauli matrix. -/
noncomputable def nilssonPSpin (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • PauliMatrix.pauliMatrix (Sum.inr a)

/-- Six Cartesian occupation-one states for a single spin-1/2 nucleon. -/
abbrev NilssonPCartesianIndex := Fin 3 × Fin 2

/-- Projected product-basis Hamiltonian, including `L² − N(N+3)/2` at `N=1`. -/
noncomputable def nilssonPProjected (deformation spinStrength orbitalStrength : ℝ) :
    Matrix NilssonPCartesianIndex NilssonPCartesianIndex ℂ :=
  axialNilssonHamiltonian ((nilssonPDeformedOscillator deformation) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (∑ a : Fin 3, nilssonPOrbital a ⊗ₖ nilssonPSpin a)
    (((∑ a : Fin 3, nilssonPOrbital a * nilssonPOrbital a) - (2 : ℂ) • 1) ⊗ₖ
      (1 : Matrix (Fin 2) (Fin 2) ℂ)) spinStrength orbitalStrength

/-- Twice the axial projection operator in the original Cartesian basis. -/
noncomputable def nilssonPAxialProjection : Matrix NilssonPCartesianIndex NilssonPCartesianIndex ℂ :=
  (2 : ℂ) • (nilssonPOrbital 2 ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (1 : Matrix (Fin 3) (Fin 3) ℂ) ⊗ₖ nilssonPSpin 2)

/-- Index the two extreme projections, then the two ordered states at each of the two inner
projections. Within each inner block the circular in-plane state precedes the axial orbital. -/
abbrev NilssonPAxialIndex := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)

/-- Circular orbitals are numbered `p₊, p₋, p_z`; spin is numbered up, down. -/
def nilssonPAxialColumn : NilssonPAxialIndex → Fin 3 × Fin 2
  | Sum.inl j => if j = 0 then (0, 0) else (1, 1)
  | Sum.inr (Sum.inl j) => if j = 0 then (0, 1) else (2, 0)
  | Sum.inr (Sum.inr j) => if j = 0 then (1, 0) else (2, 1)

/-- The common normalization of `p₊` and `p₋`. -/
noncomputable def nilssonPCircularNorm : ℝ := (Real.sqrt 2)⁻¹

/-- The columns of the Cartesian-to-axial change of basis. -/
noncomputable def nilssonPAxialBasis : Matrix NilssonPCartesianIndex NilssonPAxialIndex ℂ :=
  fun i j =>
    let u : ℂ := (nilssonPCircularNorm : ℂ)
    let circular : Matrix (Fin 3) (Fin 3) ℂ := !![-u, u, 0; -Complex.I * u, -Complex.I * u, 0; 0, 0, 1]
    circular i.1 (nilssonPAxialColumn j).1 * (if i.2 = (nilssonPAxialColumn j).2 then 1 else 0)

/-- The pair of extreme axial states has a common energy. -/
noncomputable def nilssonPExtremeEnergy (deformation spinStrength : ℝ) : ℝ := 5 / 2 - deformation + spinStrength / 2

/-- A single `|Ω| = 1/2` block in the circular basis. -/
noncomputable def nilssonPInnerBlock (deformation spinStrength : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((5 / 2 - deformation - spinStrength / 2 : ℝ) : ℂ),
    ((spinStrength * nilssonPCircularNorm : ℝ) : ℂ);
    ((spinStrength * nilssonPCircularNorm : ℝ) : ℂ), ((5 / 2 + 2 * deformation : ℝ) : ℂ)]

private theorem nilsson_p_coeff_X (i j : Fin 3) :
    (MvPolynomial.X j : QM.AngularMomentum.Poly3).coeff (Finsupp.single i 1) =
      if i = j then 1 else 0 := by
  rw [MvPolynomial.coeff_X]
  by_cases h : i = j
  · subst j; simp
  · simp [Finsupp.single_eq_single_iff, h, Ne.symm h]

private theorem nilsson_p_coordinate_squared_X (a j : Fin 3) :
    nilssonBargmannCoordinateSquared a (MvPolynomial.X j) =
      (1 / 2 : ℂ) • (MvPolynomial.X a * (MvPolynomial.X a * MvPolynomial.X j) + MvPolynomial.X j +
        if a = j then MvPolynomial.X a + MvPolynomial.X a else 0) := by
  unfold nilssonBargmannCoordinateSquared
  by_cases h : a = j
  · subst j
    congr 1
    simp [MvPolynomial.pderiv_X, Derivation.leibniz, smul_eq_mul, mul_add]
  · congr 1
    simp [MvPolynomial.pderiv_X, Derivation.leibniz, smul_eq_mul, h, Ne.symm h]

private theorem nilsson_p_coordinate_squared_project (a i j : Fin 3) :
    (nilssonBargmannCoordinateSquared a (MvPolynomial.X j)).coeff (Finsupp.single i 1) =
      if i = j then (1 / 2 : ℂ) + (if i = a then 1 else 0) else 0 := by
  have hCubic : (MvPolynomial.X a * (MvPolynomial.X a * MvPolynomial.X j) :
      QM.AngularMomentum.Poly3).coeff (Finsupp.single i 1) = 0 := by
    by_cases h : a = i
    · subst i
      rw [MvPolynomial.coeff_X_mul']
      simp [MvPolynomial.coeff_X_mul']
    · rw [MvPolynomial.coeff_X_mul']
      simp [h]
  rw [nilsson_p_coordinate_squared_X]
  by_cases h : i = j
  · subst j
    by_cases ha : i = a
    · subst a
      norm_num [hCubic, MvPolynomial.coeff_add, MvPolynomial.coeff_smul]
    · simp [hCubic, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, ha, Ne.symm ha]
  · by_cases ha : a = j
    · subst a
      simp [hCubic, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, nilsson_p_coeff_X, h, Ne.symm h]
    · simp [hCubic, MvPolynomial.coeff_add, MvPolynomial.coeff_smul, nilsson_p_coeff_X, h, Ne.symm h, ha]

private theorem nilsson_p_number_X (j : Fin 3) :
    (∑ a : Fin 3, (MvPolynomial.X a : QM.AngularMomentum.Poly3) *
      MvPolynomial.pderiv a (MvPolynomial.X j)) = MvPolynomial.X j := by
  have h (a : Fin 3) : (MvPolynomial.X a : QM.AngularMomentum.Poly3) *
      MvPolynomial.pderiv a (MvPolynomial.X j) = if a = j then MvPolynomial.X j else 0 := by
    by_cases h : a = j
    · subst a; simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X, h, Ne.symm h]
  simp_rw [h]
  simp

/-- Selecting the occupation-one coefficients gives the quadrupole and oscillator projections. -/
theorem nilsson_pQuadrupole_projection (deformation : ℝ) :
    nilssonPCompression nilssonBargmannQuadrupole = diagonal ![(-1 : ℂ), -1, 2] ∧
    nilssonPDeformedOscillator deformation = diagonal (fun i : Fin 3 =>
      ((5 / 2 + deformation * (![-1, -1, 2] : Fin 3 → ℝ) i : ℝ) : ℂ)) := by
  have hQ : nilssonPCompression nilssonBargmannQuadrupole = diagonal ![(-1 : ℂ), -1, 2] := by
    ext i j
    simp only [nilssonPCompression, nilssonBargmannQuadrupole, MvPolynomial.coeff_sub,
      MvPolynomial.coeff_smul, nilsson_p_coordinate_squared_project, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  refine ⟨hQ, ?_⟩
  ext i j
  have hj := congrFun (congrFun hQ i) j
  change (nilssonBargmannQuadrupole (MvPolynomial.X j)).coeff (Finsupp.single i 1) = _ at hj
  simp only [nilssonPDeformedOscillator, nilssonPCompression, nilsson_p_number_X,
    MvPolynomial.coeff_add, MvPolynomial.coeff_smul, nilsson_p_coeff_X, hj]
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply] <;> push_cast <;> ring

/-- The three polynomial orbital generators within the p shell have Casimir `ℓ(ℓ+1)=2`. -/
theorem nilsson_pOrbital_projection :
    nilssonPOrbital 0 = !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0] ∧
    nilssonPOrbital 1 = !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0] ∧
    nilssonPOrbital 2 = !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] ∧
    (∑ a : Fin 3, nilssonPOrbital a * nilssonPOrbital a) =
      (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hx : nilssonPOrbital 0 = !![0, 0, 0; 0, 0, -Complex.I; 0, Complex.I, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nilssonPOrbital, nilssonPCompression,
      QM.AngularMomentum.Lx_X, MvPolynomial.coeff_smul, nilsson_p_coeff_X]
  have hy : nilssonPOrbital 1 = !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nilssonPOrbital, nilssonPCompression,
      QM.AngularMomentum.Ly_X, MvPolynomial.coeff_smul, nilsson_p_coeff_X]
  have hz : nilssonPOrbital 2 = !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [nilssonPOrbital, nilssonPCompression,
      QM.AngularMomentum.Lz_X, MvPolynomial.coeff_smul, nilsson_p_coeff_X]
  refine ⟨hx, hy, hz, ?_⟩
  rw [Fin.sum_univ_three, hx, hy, hz]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply,
    smul_eq_mul, Complex.I_mul_I]

private theorem nilsson_p_norm_sq : nilssonPCircularNorm ^ 2 = (1 / 2 : ℝ) := by
  rw [nilssonPCircularNorm, inv_pow, Real.sq_sqrt (by norm_num), one_div]

private theorem nilsson_p_norm_sq_complex : (nilssonPCircularNorm : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_pow, nilsson_p_norm_sq]
  norm_num

private theorem nilsson_p_axial_basis_unitary :
    nilssonPAxialBasisᴴ * nilssonPAxialBasis = 1 ∧ nilssonPAxialBasis * nilssonPAxialBasisᴴ = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [nilssonPAxialBasis, nilssonPAxialColumn, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]
    all_goals ring_nf <;> norm_num [nilsson_p_norm_sq_complex, Complex.I_sq] <;> ring
  · ext i j
    rcases i with ⟨i, s⟩
    rcases j with ⟨j, t⟩
    fin_cases i <;> fin_cases s <;> fin_cases j <;> fin_cases t <;>
      norm_num [nilssonPAxialBasis, nilssonPAxialColumn, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.one_apply, Complex.I_mul_I]
    all_goals ring_nf <;> norm_num [nilsson_p_norm_sq_complex, Complex.I_sq] <;> ring

private theorem nilsson_p_intertwine_hamiltonian (deformation spinStrength orbitalStrength : ℝ) :
    let D := diagonal (fun _ : Fin 2 => (nilssonPExtremeEnergy deformation spinStrength : ℂ))
    let B := nilssonPInnerBlock deformation spinStrength
    nilssonPProjected deformation spinStrength orbitalStrength * nilssonPAxialBasis =
      nilssonPAxialBasis * fromBlocks D 0 0 (fromBlocks B 0 0 B) := by
  dsimp only
  obtain ⟨hx, hy, hz, hCasimir⟩ := nilsson_pOrbital_projection
  rw [nilssonPProjected, hCasimir, sub_self, Fin.sum_univ_three, hx, hy, hz,
    (nilsson_pQuadrupole_projection deformation).2, axialNilssonHamiltonian]
  ext i j
  rcases i with ⟨i, s⟩
  fin_cases i <;> fin_cases s <;> fin_cases j <;>
    norm_num [nilssonPInnerBlock, nilssonPExtremeEnergy,
      nilssonPAxialBasis, nilssonPAxialColumn, nilssonPSpin, PauliMatrix.pauliMatrix,
      Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.kroneckerMap, Matrix.kronecker, Matrix.diagonal_apply,
      Matrix.one_apply, Matrix.fromBlocks, smul_eq_mul, Complex.I_mul_I] <;> push_cast
  all_goals ring_nf <;> norm_num [nilsson_p_norm_sq_complex, Complex.I_sq] <;> ring

private theorem nilsson_p_intertwine_axial_projection :
    nilssonPAxialProjection * nilssonPAxialBasis = nilssonPAxialBasis * diagonal
      (fun j : NilssonPAxialIndex => match j with
      | Sum.inl i => if i = 0 then (3 : ℂ) else -3
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr _) => -1) := by
  obtain ⟨_, _, hz, _⟩ := nilsson_pOrbital_projection
  rw [nilssonPAxialProjection, hz]
  ext i j
  rw [Matrix.mul_diagonal]
  rcases i with ⟨i, s⟩
  fin_cases i <;> fin_cases s <;> fin_cases j <;>
    norm_num [nilssonPAxialBasis, nilssonPAxialColumn, nilssonPSpin, PauliMatrix.pauliMatrix,
      Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_two, Matrix.kroneckerMap, Matrix.kronecker, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul, Complex.I_mul_I] <;>
    ring_nf <;> norm_num [Complex.I_sq] <;> ring

/-- The exact six-state change of basis is unitary in both directions. It identifies the
extreme axial pair and the two identical two-state blocks, with the stated projections. -/
theorem nilsson_pAxial_blocks (deformation spinStrength orbitalStrength : ℝ) :
    let U := nilssonPAxialBasis
    let D := diagonal (fun _ : Fin 2 => (nilssonPExtremeEnergy deformation spinStrength : ℂ))
    let B := nilssonPInnerBlock deformation spinStrength
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    Uᴴ * nilssonPProjected deformation spinStrength orbitalStrength * U =
      fromBlocks D 0 0 (fromBlocks B 0 0 B) ∧
    Uᴴ * nilssonPAxialProjection * U = diagonal (fun j : NilssonPAxialIndex =>
      match j with
      | Sum.inl i => if i = 0 then 3 else -3
      | Sum.inr (Sum.inl _) => 1
      | Sum.inr (Sum.inr _) => -1) := by
  dsimp only
  obtain ⟨hU, hU'⟩ := nilsson_p_axial_basis_unitary
  refine ⟨hU, hU', ?_, ?_⟩
  · rw [Matrix.mul_assoc, nilsson_p_intertwine_hamiltonian deformation spinStrength orbitalStrength,
      ← Matrix.mul_assoc, hU, one_mul]
  · rw [Matrix.mul_assoc, nilsson_p_intertwine_axial_projection, ← Matrix.mul_assoc, hU, one_mul]

private theorem nilsson_p_charpoly_of_blocks (deformation spinStrength orbitalStrength : ℝ) :
    (nilssonPProjected deformation spinStrength orbitalStrength).charpoly =
      (Polynomial.X - Polynomial.C (nilssonPExtremeEnergy deformation spinStrength : ℂ)) ^ 2 *
      (nilssonPInnerBlock deformation spinStrength).charpoly ^ 2 := by
  let U := nilssonPAxialBasis
  let H := nilssonPProjected deformation spinStrength orbitalStrength
  let B := nilssonPInnerBlock deformation spinStrength
  let D := diagonal (fun _ : Fin 2 => (nilssonPExtremeEnergy deformation spinStrength : ℂ))
  obtain ⟨_, hU', hH, _⟩ := nilsson_pAxial_blocks deformation spinStrength orbitalStrength
  have hCard : Fintype.card NilssonPCartesianIndex = Fintype.card NilssonPAxialIndex := by
    simp [NilssonPCartesianIndex, NilssonPAxialIndex]
  have hComm := Matrix.charpoly_mul_comm_of_le (Uᴴ * H) U hCard.le
  have hCyclic : U * (Uᴴ * H) = H := by rw [← Matrix.mul_assoc, hU', one_mul]
  have hH' : Uᴴ * H * U = fromBlocks D 0 0 (fromBlocks B 0 0 B) := hH
  rw [hCyclic, hCard, Nat.sub_self, pow_zero, one_mul, hH', Matrix.charpoly_fromBlocks_zero₂₁,
    Matrix.charpoly_fromBlocks_zero₂₁] at hComm
  change H.charpoly = _
  rw [← hComm, show D.charpoly =
    (Polynomial.X - Polynomial.C (nilssonPExtremeEnergy deformation spinStrength : ℂ)) ^ 2 by
      rw [show D = diagonal (fun _ : Fin 2 => (nilssonPExtremeEnergy deformation spinStrength : ℂ)) from rfl,
        Matrix.charpoly_diagonal, Fin.prod_univ_two, ← pow_two]]
  simp only [B, pow_two]

private theorem nilsson_p_inner_factor (deformation spinStrength r s : ℝ)
    (hSum : r + s = (5 / 2 - deformation - spinStrength / 2) + (5 / 2 + 2 * deformation))
    (hProd : r * s = (5 / 2 - deformation - spinStrength / 2) * (5 / 2 + 2 * deformation) -
      (spinStrength * nilssonPCircularNorm) ^ 2) :
    (nilssonPInnerBlock deformation spinStrength).charpoly =
      (Polynomial.X - Polynomial.C (r : ℂ)) * (Polynomial.X - Polynomial.C (s : ℂ)) := by
  let a : ℝ := 5 / 2 - deformation - spinStrength / 2
  let b : ℝ := 5 / 2 + 2 * deformation
  let t := spinStrength * nilssonPCircularNorm
  have hTrace : (nilssonPInnerBlock deformation spinStrength).trace = (r : ℂ) + (s : ℂ) := by
    rw [← Complex.ofReal_add, hSum, Complex.ofReal_add, Matrix.trace_fin_two]
    rfl
  have hDet : (nilssonPInnerBlock deformation spinStrength).det = (r : ℂ) * (s : ℂ) := by
    rw [← Complex.ofReal_mul, hProd, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
      Matrix.det_fin_two]
    change (a : ℂ) * (b : ℂ) - (t : ℂ) * (t : ℂ) = _
    ring
  rw [Matrix.charpoly_fin_two, hTrace, hDet, map_add, map_mul]
  ring

/-- The exact characteristic polynomial in the projected p shell, with the two inner-block roots
written using their mean and discriminant. It retains multiplicities even at coincident levels. -/
theorem nilsson_pAxial_charpoly (deformation spinStrength orbitalStrength : ℝ) :
    let a := 5 / 2 - deformation - spinStrength / 2
    let b := 5 / 2 + 2 * deformation
    let t := spinStrength * nilssonPCircularNorm
    let mid := (a + b) / 2
    let gap := Real.sqrt (((a - b) / 2) ^ 2 + t ^ 2)
    (nilssonPProjected deformation spinStrength orbitalStrength).charpoly =
      (Polynomial.X - Polynomial.C (nilssonPExtremeEnergy deformation spinStrength : ℂ)) ^ 2 *
      (Polynomial.X - Polynomial.C ((mid + gap : ℝ) : ℂ)) ^ 2 *
      (Polynomial.X - Polynomial.C ((mid - gap : ℝ) : ℂ)) ^ 2 := by
  let a : ℝ := 5 / 2 - deformation - spinStrength / 2
  let b : ℝ := 5 / 2 + 2 * deformation
  let t := spinStrength * nilssonPCircularNorm
  let mid := (a + b) / 2
  let gap := Real.sqrt (((a - b) / 2) ^ 2 + t ^ 2)
  have hSum : (mid + gap) + (mid - gap) = a + b := by dsimp only [mid]; ring
  have hSq : gap ^ 2 = ((a - b) / 2) ^ 2 + t ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hProd : (mid + gap) * (mid - gap) = a * b - t ^ 2 := by
    calc
      _ = mid ^ 2 - gap ^ 2 := by ring
      _ = _ := by rw [hSq]; dsimp only [mid]; ring
  change (nilssonPProjected deformation spinStrength orbitalStrength).charpoly = _
  rw [nilsson_p_charpoly_of_blocks, nilsson_p_inner_factor deformation spinStrength (mid + gap) (mid - gap) hSum hProd]
  ring

/-- At zero deformation the spherical `j = 3/2` and `j = 1/2` energies occur four and two times,
respectively, with the contributions of coincident factors added when the coupling is zero. -/
theorem nilsson_pSpherical_charpoly (spinStrength orbitalStrength : ℝ) :
    (nilssonPProjected 0 spinStrength orbitalStrength).charpoly =
      (Polynomial.X - Polynomial.C ((5 / 2 + spinStrength / 2 : ℝ) : ℂ)) ^ 4 *
      (Polynomial.X - Polynomial.C ((5 / 2 - spinStrength : ℝ) : ℂ)) ^ 2 := by
  have hSum : (5 / 2 + spinStrength / 2) + (5 / 2 - spinStrength) =
      (5 / 2 - 0 - spinStrength / 2) + (5 / 2 + 2 * 0) := by ring
  have hProd : (5 / 2 + spinStrength / 2) * (5 / 2 - spinStrength) =
      (5 / 2 - 0 - spinStrength / 2) * (5 / 2 + 2 * 0) - (spinStrength * nilssonPCircularNorm) ^ 2 := by
    rw [mul_pow, nilsson_p_norm_sq]
    ring
  rw [nilsson_p_charpoly_of_blocks,
    nilsson_p_inner_factor 0 spinStrength (5 / 2 + spinStrength / 2) (5 / 2 - spinStrength) hSum hProd]
  simp only [nilssonPExtremeEnergy, sub_zero]
  ring

end Coelestis.NuclearPhysics
