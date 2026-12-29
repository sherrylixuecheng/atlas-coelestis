import Coelestis.Response.RPADrivenPolarizability

/-!
# RS-09 · Spectral mode sum and residues of the real Casida response

For positive-definite supplied real RPA blocks, the weighted Casida
resolvent has a finite spectral mode sum away from its eigenvalues.
At a real mode energy, multiplication by μ − λ and passage to the
punctured limit gives the aggregate squared drive weight of all modes
at that energy. The result includes repeated eigenvalues.

The proof diagonalizes the real Casida matrix and takes scalar limits of
the finite sum. The spectral variable λ equals the square of the real
driving frequency when used with the preceding driven RPA equations.
-/

set_option autoImplicit false

open Filter Matrix
open scoped MatrixOrder Topology

namespace Coelestis.Response

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- The weighted Casida resolvent, used at spectral parameters where its
shifted matrix is invertible. The matrix inverse supplies a totalized value. -/
noncomputable def rpaCasidaSpectralResponse (A B : Matrix m m ℝ) (b : m → ℝ) (shift : ℝ) : ℝ :=
  let c := CFC.sqrt (A - B) *ᵥ b
  4 * (c ⬝ᵥ ((QM.ManyBody.casidaMatrix A B - shift • (1 : Matrix m m ℝ))⁻¹ *ᵥ c))

private lemma real_hermitian_shift_response
    (C : Matrix m m ℝ) (hC : C.IsHermitian) (c : m → ℝ) (shift : ℝ)
    (hOff : ∀ i, hC.eigenvalues i ≠ shift) :
    let U : Matrix m m ℝ := hC.eigenvectorUnitary
    let w := Uᵀ *ᵥ c
    IsUnit (C - shift • (1 : Matrix m m ℝ)) ∧
      c ⬝ᵥ ((C - shift • (1 : Matrix m m ℝ))⁻¹ *ᵥ c) =
        ∑ i, (w i) ^ 2 / (hC.eigenvalues i - shift) := by
  dsimp only
  let U : Matrix m m ℝ := hC.eigenvectorUnitary
  let e : m → ℝ := hC.eigenvalues
  let d : m → ℝ := fun i => e i - shift
  let K := C - shift • (1 : Matrix m m ℝ)
  let R := U * diagonal (fun i => (d i)⁻¹) * Uᵀ
  have hUTU : Uᵀ * U = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hC.eigenvectorUnitary
  have hUUT : U * Uᵀ = 1 := by
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hC.eigenvectorUnitary
  have hSpectral : C = U * diagonal e * Uᵀ := by
    simpa only [U, e, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def, id_eq] using
      hC.spectral_theorem
  have hScalarDiagonal : diagonal (fun _ : m => shift) = shift • (1 : Matrix m m ℝ) := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul]
    congr 1
    funext i
    simp
  have hScalar : shift • (1 : Matrix m m ℝ) = U * diagonal (fun _ => shift) * Uᵀ := by
    rw [hScalarDiagonal, mul_smul_comm, Matrix.mul_one, smul_mul_assoc, hUUT]
  have hShift : K = U * diagonal d * Uᵀ := by
    change C - shift • (1 : Matrix m m ℝ) = _
    rw [hSpectral, hScalar, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  have hDiagInv : diagonal d * diagonal (fun i => (d i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (sub_ne_zero.mpr (hOff i))
  have hKR : K * R = 1 := by
    calc
      K * R = U * (diagonal d * (Uᵀ * U) * diagonal (fun i => (d i)⁻¹)) * Uᵀ := by
        rw [hShift]
        dsimp only [R]
        noncomm_ring
      _ = 1 := by rw [hUTU, Matrix.mul_one, hDiagInv, Matrix.mul_one, hUUT]
  have hKRunit : IsUnit (K * R) := by rw [hKR]; exact isUnit_one
  have hKinv : K⁻¹ = R := Matrix.inv_eq_right_inv hKR
  refine ⟨isUnit_of_mul_isUnit_left hKRunit, ?_⟩
  change c ⬝ᵥ (K⁻¹ *ᵥ c) = ∑ i, ((Uᵀ *ᵥ c) i) ^ 2 / (d i)
  have hRow : c ᵥ* U = Uᵀ *ᵥ c := by
    simpa only [transpose_transpose] using vecMul_transpose Uᵀ c
  rw [hKinv]
  change c ⬝ᵥ ((U * diagonal (fun i => (d i)⁻¹) * Uᵀ) *ᵥ c) = _
  rw [← mulVec_mulVec c (U * diagonal (fun i => (d i)⁻¹)) Uᵀ,
    ← mulVec_mulVec (Uᵀ *ᵥ c) U (diagonal (fun i => (d i)⁻¹)), dotProduct_mulVec, hRow]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring

private lemma finite_pole_sum_residue (e weight : m → ℝ) (μ : ℝ) :
    Tendsto (fun shift => (μ - shift) * (4 * ∑ i, weight i / (e i - shift)))
      (𝓝[≠] μ) (𝓝 (4 * ∑ i, if e i = μ then weight i else 0)) := by
  have hTerm (i : m) :
      Tendsto (fun shift => ((μ - shift) * weight i) / (e i - shift)) (𝓝[≠] μ)
        (𝓝 (if e i = μ then weight i else 0)) := by
    by_cases he : e i = μ
    · rw [ite_eq_left he]
      refine tendsto_const_nhds.congr' ?_
      have hNear : ∀ᶠ shift in 𝓝[≠] μ, shift ≠ μ := self_mem_nhdsWithin
      filter_upwards [hNear] with shift hz
      have hNe : μ - shift ≠ 0 := sub_ne_zero.mpr hz.symm
      rw [he, mul_comm (μ - shift), mul_div_cancel_right₀ _ hNe]
    · rw [ite_eq_right he]
      have hId : Tendsto (fun shift : ℝ => shift) (𝓝 μ) (𝓝 μ) := tendsto_id
      have hNum : Tendsto (fun shift => (μ - shift) * weight i) (𝓝 μ) (𝓝 0) := by
        simpa only [sub_self, zero_mul] using
          ((tendsto_const_nhds (x := μ)).sub hId).mul (tendsto_const_nhds (x := weight i))
      have hDen : Tendsto (fun shift => e i - shift) (𝓝 μ) (𝓝 (e i - μ)) :=
        (tendsto_const_nhds (x := e i)).sub hId
      have hDiv := (hNum.div hDen (sub_ne_zero.mpr he)).mono_left
        (nhdsWithin_le_nhds : 𝓝[≠] μ ≤ 𝓝 μ)
      change Tendsto (fun shift => (μ - shift) * weight i / (e i - shift))
        (𝓝[≠] μ) (𝓝 (0 / (e i - μ))) at hDiv
      simpa only [zero_div] using hDiv
  have hSum := tendsto_finsetSum Finset.univ (fun i _ => hTerm i)
  refine (tendsto_const_nhds.mul hSum).congr ?_
  intro shift
  simp only [mul_div_assoc, ← Finset.mul_sum]
  ring

/-- Away from all Casida eigenvalues the actual shifted inverse exists and
the response equals the weighted finite mode sum. -/
theorem rpaCasidaSpectralResponse_eq_mode_sum
    (A B : Matrix m m ℝ) (b : m → ℝ) (shift : ℝ)
    (hP : (A + B).PosDef) (hS : (A - B).PosDef) :
    let C := QM.ManyBody.casidaMatrix A B
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix m m ℝ := hC.eigenvectorUnitary
    let w := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    (∀ i, hC.eigenvalues i ≠ shift) →
      IsUnit (C - shift • (1 : Matrix m m ℝ)) ∧
        rpaCasidaSpectralResponse A B b shift = 4 * ∑ i, (w i) ^ 2 / (hC.eigenvalues i - shift) := by
  dsimp only
  intro hOff
  obtain ⟨hShift, hQuadratic⟩ := real_hermitian_shift_response (QM.ManyBody.casidaMatrix A B)
    (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian (CFC.sqrt (A - B) *ᵥ b) shift hOff
  exact ⟨hShift, congrArg (fun x : ℝ => 4 * x) hQuadratic⟩

/-- The punctured spectral residue is the total squared drive weight in
the whole eigenspace at μ, in the sign convention μ − λ. -/
theorem rpaCasidaSpectralResponse_residue
    (A B : Matrix m m ℝ) (b : m → ℝ) (μ : ℝ)
    (hP : (A + B).PosDef) (hS : (A - B).PosDef) :
    let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
    let U : Matrix m m ℝ := hC.eigenvectorUnitary
    let w := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
    Tendsto (fun shift => (μ - shift) * rpaCasidaSpectralResponse A B b shift)
      (𝓝[≠] μ) (𝓝 (4 * ∑ i, if hC.eigenvalues i = μ then (w i) ^ 2 else 0)) := by
  dsimp only
  let hC := (QM.ManyBody.casidaMatrix_posDef hP hS).isHermitian
  let U : Matrix m m ℝ := hC.eigenvectorUnitary
  let w := Uᵀ *ᵥ (CFC.sqrt (A - B) *ᵥ b)
  let e := hC.eigenvalues
  have hNear : ∀ᶠ shift in 𝓝[≠] μ, ∀ i, e i ≠ shift := Filter.eventually_all.2 fun i => by
    by_cases he : e i = μ
    · have hPuncture : ∀ᶠ shift in 𝓝[≠] μ, shift ≠ μ := self_mem_nhdsWithin
      exact hPuncture.mono fun shift hz => he.symm ▸ hz.symm
    · have hAway : ∀ᶠ shift : ℝ in 𝓝[≠] μ, shift ≠ e i := eventually_ne_nhdsWithin (Ne.symm he)
      exact hAway.mono fun _ hz => Ne.symm hz
  change Tendsto (fun shift => (μ - shift) * rpaCasidaSpectralResponse A B b shift)
    (𝓝[≠] μ) (𝓝 (4 * ∑ i, if e i = μ then (w i) ^ 2 else 0))
  refine (finite_pole_sum_residue e (fun i => (w i) ^ 2) μ).congr' ?_
  filter_upwards [hNear] with shift hz
  rw [(rpaCasidaSpectralResponse_eq_mode_sum A B b shift hP hS hz).2]

end Coelestis.Response
