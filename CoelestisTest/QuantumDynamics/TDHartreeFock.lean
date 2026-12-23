import Coelestis.QuantumDynamics.TDHartreeFock

/-!
# Tests for QD-06 · Time-dependent Hartree–Fock as Dirac–Frenkel on the Slater manifold

1. **The hypotheses can hold together** (the statements are not vacuous).
   * One electron in two spin orbitals, orbital `φ₀ = e₀`: `IsSlaterDet 1` holds (phase `1`).
   * QD-06.5 and QD-06.6: for `h = ε · 1` and `V = 0` (Hermitian), the moving determinant
     `Ψ(t) = e^{−i ε t} c†(e₀)|vac⟩` with velocity `−i ε Ψ(t)` is a Dirac–Frenkel solution on the
     Slater manifold that stays a determinant, so both theorems apply to it.
   * QD-06.1: a constant curve of determinants (orthonormal orbital, prefactor `1`).
   * QD-06.3: the Dirac–Frenkel velocity `−i P_T H Ψ` (QD-04.1) exists for `T = slaterTangent Ψ`.
   * QD-06.8: `P = diag(1, 0)` and `δ = [[0, 1], [1, 0]]` satisfy the hypotheses.
   * QD-06.9: a constant density matrix solves TDHF when `h = 0`, `V = 0`.
2. **Known answers.**
   * For `V = 0` the Fock matrix is `h`.
   * Hopping `h = [[0, 1], [1, 0]]`, `V = 0`, `γ = diag(1, 0)`: the TDHF velocity of `P = γᵀ` is
     `Ṗ = −i [h, P] = [[0, i], [−i, 0]]`: the electron starts to leak into the second orbital.
   * The moving determinant above has a constant density matrix `γ(t) = diag(1, 0)` (QD-06.5 gives
     `γ̇ = 0`, consistent with `[ε · 1, P] = 0`).
-/

namespace Coelestis.QuantumDynamics.TDHFTest

open scoped InnerProductSpace
open Matrix QM.ManyBody Set

/-- One orbital: the first basis vector of `ℂ²`. -/
private def φ₀ : Fin 1 → Fin 2 → ℂ := fun _ => Pi.single 0 1

private theorem φ₀_orth : ∀ a b, star (φ₀ a) ⬝ᵥ φ₀ b = if a = b then 1 else 0 := by
  intro a b
  fin_cases a; fin_cases b
  simp [φ₀, dotProduct, Fin.sum_univ_two]

/-- The one-electron determinant `c†(e₀)|vac⟩`. -/
private noncomputable def Ψ₀ : Fock 2 := WithLp.toLp 2 (strV φ₀)

/-- Test 1a: a one-electron determinant. -/
private theorem isSlaterDet_Ψ₀ (c : ℂ) (hc : ‖c‖ = 1) : IsSlaterDet 1 (c • Ψ₀) :=
  ⟨φ₀, φ₀_orth, c, hc, rfl⟩

/-! ### A moving Dirac–Frenkel solution on the Slater manifold -/

private theorem numTot_eq_oneBody_one : (numTot : FockOp 2) = oneBody 1 := by
  simp [numTot, num, oneBody, Matrix.one_apply, ite_smul, Finset.sum_ite_eq]

/-- `ham (ε · 1) 0 = ε N̂`. -/
private theorem ham_eps (ε : ℝ) : ham ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 = (ε : ℂ) • numTot := by
  have h0 : twoBody (0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) = 0 := by simp [twoBody]
  rw [ham, h0, add_zero, numTot_eq_oneBody_one]
  simp [oneBody]

private theorem ham_eps_hermitian (ε : ℝ) :
    (ham ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0).IsHermitian := by
  rw [ham_eps]
  change ((ε : ℂ) • numTot)ᴴ = (ε : ℂ) • numTot
  rw [conjTranspose_smul, numTot_isHermitian.eq]
  simp

/-- `H Ψ₀ = ε Ψ₀` for `H = ε N̂` and the one-electron determinant. -/
private theorem ham_Ψ₀ (ε : ℝ) (c : ℂ) :
    hamLin ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 (c • Ψ₀) = (ε : ℂ) • (c • Ψ₀) := by
  rw [hamLin, ContinuousLinearMap.coe_coe, ham_eps, map_smul, map_smul]
  change c • (ε : ℂ) • toFockCLM numTot (WithLp.toLp 2 (strV φ₀)) = _
  rw [toEuclideanCLM_toLp, numTot_mulVec_strV, Ψ₀, smul_comm c]
  simp

/-- A state with `N̂ Ψ = Ψ` lies in its own tangent space: `Ψ = Σ_i c_i† c_i Ψ`. -/
private theorem self_mem_slaterTangent {Ψ : Fock 2} (hN : (numTotOp : Fock 2 →L[ℂ] Fock 2) Ψ = Ψ) :
    Ψ ∈ slaterTangent Ψ := by
  have h : ∑ i, creOp i (annOp i Ψ) = Ψ := by
    rw [numTotOp_eq_sum, _root_.sum_apply] at hN
    exact hN
  have hs : ∑ i, creOp i (annOp i Ψ) ∈ slaterTangent Ψ :=
    Submodule.sum_mem _ fun i _ => Submodule.subset_span (Set.mem_range_self (i, i))
  rwa [h] at hs

/-- The phase `e^{−i ε t}`. -/
private noncomputable def ph (ε t : ℝ) : ℂ := Complex.exp (-(Complex.I * ε * t))

private theorem norm_ph (ε t : ℝ) : ‖ph ε t‖ = 1 := by
  rw [ph, Complex.norm_exp]
  simp

private theorem hasDerivAt_ph (ε t : ℝ) : HasDerivAt (ph ε) (-(Complex.I * ε) * ph ε t) t := by
  have h := (((hasDerivAt_id t).ofReal_comp).const_mul (Complex.I * ε)).neg.cexp
  unfold ph
  convert h using 1
  · funext x; simp
  · simp; ring

/-- Test 1b: `Ψ(t) = e^{−i ε t} Ψ₀` is a Dirac–Frenkel solution on the Slater manifold. -/
private theorem moving_solution (ε a b : ℝ) :
    IsDiracFrenkelSolution slaterTangent (hamLin ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0) a b
      (fun t => ph ε t • Ψ₀) (fun t => (-(Complex.I * ε) * ph ε t) • Ψ₀) := by
  intro t _
  refine ⟨((hasDerivAt_ph ε t).smul_const Ψ₀).hasDerivWithinAt, ?_, ?_⟩
  · -- `Ψ ∈ T(Ψ)` because `Ψ = N̂ Ψ = Σ_i c_i† c_i Ψ` for one electron
    have hN : (numTotOp : Fock 2 →L[ℂ] Fock 2) (ph ε t • Ψ₀) = ph ε t • Ψ₀ := by
      rw [map_smul, numTotOp]
      change ph ε t • toFockCLM numTot (WithLp.toLp 2 (strV φ₀)) = _
      rw [toEuclideanCLM_toLp, numTot_mulVec_strV, Ψ₀]
      simp
    have hmem := self_mem_slaterTangent hN
    have h := (slaterTangent (ph ε t • Ψ₀)).smul_mem (-(Complex.I * ε)) hmem
    rwa [smul_smul, mul_comm (-(Complex.I * ε)) (ph ε t), ← smul_smul, smul_smul,
      mul_comm (ph ε t)] at h
  · intro w _
    have hres : residual (hamLin ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0) (ph ε t • Ψ₀)
        ((-(Complex.I * ε) * ph ε t) • Ψ₀) = 0 := by
      have hc : Complex.I * (-(Complex.I * ε) * ph ε t) - ε * ph ε t = 0 := by
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [residual, ham_Ψ₀, smul_smul, smul_smul, ← sub_smul, hc, zero_smul]
    rw [hres, inner_zero_right]

/-- Test 1b': the moving solution stays a determinant. -/
private theorem moving_det (ε : ℝ) (t : ℝ) : IsSlaterDet 1 (ph ε t • Ψ₀) := isSlaterDet_Ψ₀ _ (norm_ph ε t)

/-- Test 1b'': QD-06.5 and QD-06.6 apply to the moving solution. -/
example (ε a b : ℝ) :
    IsTDHFSolution ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 a b
      (fun t => rdm1 (ph ε t • Ψ₀)) :=
  tdhf_of_diracFrenkel _ _ (ham_eps_hermitian ε) (moving_solution ε a b)
    (fun t _ => moving_det ε t)

example (ε a b : ℝ) : ∀ t ∈ Icc a b,
    hfEnergy ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 (rdm1 (ph ε t • Ψ₀)) =
      hfEnergy ((ε : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 (rdm1 (ph ε a • Ψ₀)) ∧
    (rdm1 (ph ε t • Ψ₀))ᴴ = rdm1 (ph ε t • Ψ₀) ∧
    rdm1 (ph ε t • Ψ₀) * rdm1 (ph ε t • Ψ₀) = rdm1 (ph ε t • Ψ₀) ∧
    (rdm1 (ph ε t • Ψ₀)).rank = 1 :=
  diracFrenkel_slater_conserved _ _ (ham_eps_hermitian ε) (moving_solution ε a b)
    (fun t _ => moving_det ε t)

/-- Test 2c (known answer): the moving determinant has `γ(t) = diag(1, 0)` at every time. -/
example (ε t : ℝ) : rdm1 (ph ε t • Ψ₀) = diagonal ![1, 0] := by
  obtain ⟨-, hT, -, -⟩ :=
    Coelestis.ManyBody.rdm1_idempotent_of_slater φ₀ φ₀_orth (ph ε t) (norm_ph ε t) rfl
  have hT' : (rdm1 (ph ε t • Ψ₀))ᵀ = orbProj φ₀ := hT
  rw [← transpose_transpose (rdm1 _), hT']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [orbProj, φ₀]

/-! ### The other hypotheses -/

/-- Test 1c (QD-06.1): a constant curve of determinants satisfies the hypotheses, and its velocity
`0` is tangent. -/
example : (0 : Fock 2) ∈ slaterTangent ((fun _ : ℝ => (1 : ℂ)) 0 •
    WithLp.toLp 2 (strV ((fun _ : ℝ => φ₀) 0))) :=
  velocity_mem_slaterTangent (Φ := fun _ => φ₀) (Φ' := 0) (c := fun _ => 1) (c' := 0) (t₀ := 0)
    Nat.one_pos (fun _ _ => hasDerivAt_const _ _) (hasDerivAt_const _ _) one_ne_zero φ₀_orth
    (by simpa using hasDerivAt_const (0 : ℝ) ((1 : ℂ) • WithLp.toLp 2 (strV φ₀)))

/-- Test 1d (QD-06.3): the Dirac–Frenkel velocity at `Ψ₀` exists for `T = slaterTangent Ψ₀` and
any `H`, so the hypotheses can hold together. -/
example (H : Fock 2 →ₗ[ℂ] Fock 2) :
    rdm1Velocity Ψ₀ (-(Complex.I • (slaterTangent Ψ₀).starProjection (H Ψ₀))) =
      rdm1Velocity Ψ₀ (-(Complex.I • H Ψ₀)) := by
  obtain ⟨hv, hDF⟩ := (diracFrenkel_iff_eq_projection (slaterTangent Ψ₀) H Ψ₀ _).2 rfl
  exact rdm1Velocity_diracFrenkel _ H
    (fun i j => Submodule.subset_span (Set.mem_range_self (i, j))) hv hDF

/-! ### Known answers for the TDHF matrix equation -/

/-- Test 2a: with no interaction the Fock matrix is the one-body matrix. -/
private theorem fockMat_V0 (h γ : Matrix (Fin 2) (Fin 2) ℂ) : fockMat h 0 γ = h := by
  ext a b
  simp [fockMat]

/-- Test 2b: hopping `h = [[0, 1], [1, 0]]`, `V = 0`, `γ = diag(1, 0)`: the TDHF velocity of `P = γᵀ`
is `[[0, i], [−i, 0]]`. -/
example : -(Complex.I • (fockMat !![0, 1; 1, 0] 0 (diagonal ![1, 0]) * (diagonal ![1, 0])ᵀ -
      (diagonal ![1, 0])ᵀ * fockMat !![0, 1; 1, 0] 0 (diagonal ![(1 : ℂ), 0]))) =
    !![0, Complex.I; -Complex.I, 0] := by
  rw [fockMat_V0, diagonal_transpose]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

/-- Test 1e (QD-06.8): `P = diag(1, 0)` and `δ = [[0, 1], [1, 0]]` satisfy the hypotheses. -/
example : ∃ X : Matrix (Fin 2) (Fin 2) ℂ, Xᴴ = -X ∧
    !![0, 1; 1, 0] = X * diagonal ![1, 0] - diagonal ![1, 0] * X := by
  refine projector_tangent_hermitian (P := diagonal ![(1 : ℂ), 0]) ?_ ?_ ?_ ?_
  · rw [diagonal_mul_diagonal]; congr 1; funext i; fin_cases i <;> simp
  · rw [diagonal_conjTranspose]; congr 1; funext i; fin_cases i <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecMul_diagonal]

/-- Test 1f (QD-06.9): a constant density matrix solves TDHF for `h = 0`, `V = 0`. -/
example (γ₀ : Matrix (Fin 2) (Fin 2) ℂ) : IsTDHFSolution 0 0 0 1 (fun _ => γ₀) := by
  intro t _ i j
  have h0 : fockMat (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 γ₀ = 0 := fockMat_V0 0 γ₀
  simp only [h0, Matrix.zero_mul, Matrix.mul_zero, sub_zero, smul_zero, neg_zero,
    Matrix.zero_apply]
  exact hasDerivWithinAt_const _ _ _

end Coelestis.QuantumDynamics.TDHFTest
