import Coelestis.ParticlePhysics.AxialAnomalyIndex
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Tests for the index derivation of the axial anomaly (PP-10)

Known answers of the mode-space chirality, Dirac square, chiral rotation determinant and kernel
dimensions; the Berezin Jacobian for one chirality-`+` mode; a Fock-space model (number states
in `ℓ²(ℕ)`, as in the spectral-flow tests) in which the ladder hypotheses hold, `ker a` is
spanned by the vacuum, and every Landau level and the heat sum have the value `1`; and a
clock–shift pair (`ω = −1`, `N = 2`) witnessing the magnetic-translation hypotheses.
-/

set_option autoImplicit false

namespace CoelestisTest.ParticlePhysics

open Coelestis.ParticlePhysics Matrix Module.End

/-! ### Mode-space known answers -/

/-- `tr γ⁵ = #(+) − #(−) = 2 − 1`. -/
example : trace (modeChirality (Fin 2) (Fin 1)) = 1 := by
  simp [modeChirality, trace, Fintype.sum_sum_type]
  norm_num

/-- For `A = 1` on one mode of each chirality, `D̸ = [[0, 1], [1, 0]]` squares to `1`. -/
example : modeDirac (1 : Matrix (Fin 1) (Fin 1) ℂ) ^ 2 = 1 := by
  rw [sq, modeDirac, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

/-- One chirality-`+` mode: `det e^{iαγ⁵} = e^{iα}`. -/
example (α : ℝ) : (chiralRotation (Fin 1) (Fin 0) α).det = Complex.exp (α * Complex.I) := by
  simp [chiralRotation, Matrix.det_diagonal, Fintype.prod_sum_type]

/-- `A = 0 : ℂ² → ℂ¹` has a two-dimensional kernel, `A† = 0` a one-dimensional one. -/
example : (Module.finrank ℂ (LinearMap.ker (0 : Matrix (Fin 1) (Fin 2) ℂ).mulVecLin) : ℤ) -
    Module.finrank ℂ (LinearMap.ker (0 : Matrix (Fin 1) (Fin 2) ℂ)ᴴ.mulVecLin) = 1 := by
  rw [← index_eq_kernel_dims]
  simp

/-- Berezin Jacobian for one chirality-`+` mode: `det(e^{iα})⁻² = e^{−2iα}`. -/
example (α : ℝ) :
    ((Pi.basisFun ℂ (Fin 1 ⊕ Fin 0)).map (chiralRotationEquiv (Fin 1) (Fin 0) α)).det
        (Pi.basisFun ℂ (Fin 1 ⊕ Fin 0)) *
      ((Pi.basisFun ℂ (Fin 1 ⊕ Fin 0)).map (chiralRotationEquiv (Fin 1) (Fin 0) α)).det
        (Pi.basisFun ℂ (Fin 1 ⊕ Fin 0)) = Complex.exp (-2 * ((α : ℂ) * Complex.I)) := by
  have h := chiral_berezin_jacobian (0 : Matrix (Fin 0) (Fin 1) ℂ) α 1
    (Pi.basisFun ℂ (Fin 1 ⊕ Fin 0)) (Pi.basisFun ℂ (Fin 1 ⊕ Fin 0))
  rw [chiral_supertrace_heat, Module.Basis.det_self, mul_one] at h
  rw [h]
  simp

/-! ### Landau levels in the Fock model -/

open scoped InnerProductSpace

open scoped InnerProductSpace

/-- Number states `|n⟩` as unit vectors of `ℓ²(ℕ)`. -/
private noncomputable def fockVec (n : ℕ) : lp (fun _ : ℕ => ℂ) 2 := lp.single 2 n (1 : ℂ)

private lemma fockVec_orthonormal : Orthonormal ℂ fockVec := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [fockVec, fockVec, lp.inner_single_left, lp.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, Pi.single_eq_of_ne hij]; simp

/-- The finite-particle Fock space: the span of the number states. -/
private noncomputable abbrev Fock : Submodule ℂ (lp (fun _ : ℕ => ℂ) 2) :=
  Submodule.span ℂ (Set.range fockVec)

private noncomputable def fockBasis : Module.Basis ℕ ℂ Fock :=
  Module.Basis.span fockVec_orthonormal.linearIndependent

private lemma fockBasis_inner' (i j : ℕ) :
    ⟪(fockBasis i : lp (fun _ : ℕ => ℂ) 2), (fockBasis j : lp (fun _ : ℕ => ℂ) 2)⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [fockBasis, Module.Basis.coe_span_apply, Module.Basis.coe_span_apply]
  exact orthonormal_iff_ite.mp fockVec_orthonormal i j

/-- Annihilation operator `a|n⟩ = √n |n − 1⟩`. -/
private noncomputable def annih : Fock →ₗ[ℂ] Fock :=
  fockBasis.constr ℂ fun n => match n with
    | 0 => 0
    | k + 1 => ((Real.sqrt (k + 1) : ℝ) : ℂ) • fockBasis k

/-- Creation operator `a†|n⟩ = √(n + 1) |n + 1⟩`. -/
private noncomputable def creat : Fock →ₗ[ℂ] Fock :=
  fockBasis.constr ℂ fun n => ((Real.sqrt (n + 1) : ℝ) : ℂ) • fockBasis (n + 1)

private lemma sqrt_mul_self_complex (x : ℝ) (hx : 0 ≤ x) :
    ((Real.sqrt x : ℝ) : ℂ) * ((Real.sqrt x : ℝ) : ℂ) = (x : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx]

private lemma fock_comm (v : Fock) : annih (creat v) - creat (annih v) = v := by
  have hL : annih.comp creat - creat.comp annih = LinearMap.id := by
    refine fockBasis.ext fun n => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, creat, annih,
      Module.Basis.constr_basis, map_smul, smul_smul]
    cases n with
    | zero => simp
    | succ k =>
      simp only [map_smul, Module.Basis.constr_basis, smul_smul]
      rw [sqrt_mul_self_complex _ (by positivity), sqrt_mul_self_complex _ (by positivity),
        ← sub_smul]
      push_cast
      ring_nf
      exact one_smul _ _
  exact LinearMap.congr_fun hL v

private lemma fock_adj (x y : Fock) : ⟪annih x, y⟫_ℂ = ⟪x, creat y⟫_ℂ := by
  have hL : (innerₛₗ ℂ).comp annih = (innerₛₗ ℂ).compl₂ creat := by
    refine fockBasis.ext fun m => fockBasis.ext fun n => ?_
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, innerₛₗ_apply_apply, innerₛₗ_apply_apply]
    unfold annih creat
    rw [Module.Basis.constr_basis, Module.Basis.constr_basis]
    cases m with
    | zero =>
      simp only [Submodule.coe_inner, Submodule.coe_smul, inner_zero_left,
        inner_smul_right, fockBasis_inner']
      simp
    | succ k =>
      simp only [Submodule.coe_inner, Submodule.coe_smul, inner_smul_left, inner_smul_right,
        fockBasis_inner', Complex.conj_ofReal]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn]
  exact congrArg (fun f => f y) (LinearMap.congr_fun hL x)

private lemma fock_adj' (x y : Fock) : ⟪creat x, y⟫_ℂ = ⟪x, annih y⟫_ℂ := by
  rw [← inner_conj_symm, ← fock_adj, inner_conj_symm]


/-- In the Fock model `ker a` is spanned by the vacuum. -/
private lemma fock_ker_eq : LinearMap.ker annih = Submodule.span ℂ {fockBasis 0} := by
  apply le_antisymm
  · intro v hv
    rw [LinearMap.mem_ker] at hv
    let w : Fock := v - ⟪(fockBasis 0 : Fock), v⟫_ℂ • fockBasis 0
    have hcoord : ∀ j, ⟪(fockBasis j : Fock), w⟫_ℂ = 0 := by
      intro j
      cases j with
      | zero =>
        simp only [w, Submodule.coe_inner, Submodule.coe_smul, inner_sub_right,
          inner_smul_right, fockBasis_inner']
        simp
      | succ k =>
        have hc : ⟪creat (fockBasis k), v⟫_ℂ = 0 := by rw [fock_adj', hv, inner_zero_right]
        simp only [creat, Module.Basis.constr_basis, Submodule.coe_inner, Submodule.coe_smul,
          inner_smul_left, Complex.conj_ofReal] at hc
        have hs : ((Real.sqrt (k + 1) : ℝ) : ℂ) ≠ 0 := by
          rw [Complex.ofReal_ne_zero]; positivity
        have hv' : ⟪(fockBasis (k + 1) : lp (fun _ : ℕ => ℂ) 2), (v : lp (fun _ : ℕ => ℂ) 2)⟫_ℂ =
            0 := (mul_eq_zero.mp hc).resolve_left hs
        simp only [w, Submodule.coe_inner, Submodule.coe_smul, inner_sub_right,
          inner_smul_right, fockBasis_inner', hv']
        simp
    have hf : (innerₛₗ ℂ).flip w = 0 := fockBasis.ext fun j => by
      rw [LinearMap.flip_apply, innerₛₗ_apply_apply, hcoord j, LinearMap.zero_apply]
    have hw : w = 0 := by
      have h := LinearMap.congr_fun hf w
      rw [LinearMap.flip_apply, innerₛₗ_apply_apply, LinearMap.zero_apply] at h
      exact inner_self_eq_zero.mp h
    have hv0 : v = ⟪(fockBasis 0 : Fock), v⟫_ℂ • fockBasis 0 := sub_eq_zero.mp hw
    rw [hv0]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker]
    simp [annih, Module.Basis.constr_basis]

private instance : FiniteDimensional ℂ (LinearMap.ker annih) := by
  rw [fock_ker_eq]; infer_instance

private lemma fock_ker_finrank : Module.finrank ℂ (LinearMap.ker annih) = 1 := by
  rw [fock_ker_eq]
  exact finrank_span_singleton (fockBasis.ne_zero 0)

/-- Witness and known answer: every Landau level of the Fock model is nondegenerate. -/
example (n : ℕ) : Module.finrank ℂ (eigenspace (creat * annih) (n : ℂ)) = 1 := by
  rw [(landau_level_finrank annih creat fock_adj fock_comm n).2, fock_ker_finrank]

/-- Witness: the partner chirality has no zero mode and nondegenerate excited levels. -/
example (n : ℕ) : eigenspace (annih * creat) 0 = ⊥ ∧
    Module.finrank ℂ (eigenspace (annih * creat) ((n + 1 : ℕ) : ℂ)) = 1 := by
  obtain ⟨h0, h1⟩ := landau_partner_finrank annih creat fock_adj fock_comm n
  exact ⟨h0, h1.trans fock_ker_finrank⟩

/-- Index from the spectrum in the Fock model: the heat sum is `1` for every `s`, `λ`, `M`. -/
example (s lam : ℝ) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1), Real.exp (-(s * lam * m)) *
        ((Module.finrank ℂ (eigenspace (creat * annih) (m : ℂ)) : ℝ) -
          Module.finrank ℂ (eigenspace (annih * creat) (m : ℂ))) = 1 := by
  rw [landau_heat_supertrace annih creat fock_adj fock_comm, fock_ker_finrank]
  norm_num

/-! ### Clock–shift pair -/

private noncomputable def clockOp : Module.End ℂ (Fin 2 → ℂ) :=
  (!![1, 0; 0, -1] : Matrix _ _ ℂ).mulVecLin
private noncomputable def shiftOp : Module.End ℂ (Fin 2 → ℂ) :=
  (!![0, 1; 1, 0] : Matrix _ _ ℂ).mulVecLin

private lemma clockOp_sq : clockOp * clockOp = 1 := by
  rw [clockOp, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul]
  convert Matrix.mulVecLin_one (R := ℂ) (n := Fin 2)
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma shiftOp_sq : shiftOp * shiftOp = 1 := by
  rw [shiftOp, Module.End.mul_eq_comp, ← Matrix.mulVecLin_mul]
  convert Matrix.mulVecLin_one (R := ℂ) (n := Fin 2)
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma clock_shift_rel : clockOp * shiftOp = (-1 : ℂ) • (shiftOp * clockOp) := by
  refine LinearMap.ext fun v => funext fun i => ?_
  fin_cases i <;>
    simp [clockOp, shiftOp, mul_apply_eq_comp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Witness: the clock and shift matrices with `ω = −1` satisfy the magnetic-translation
hypotheses for `N = 2`, and `2 ∣ dim ℂ² = 2`. -/
example : 2 ∣ Module.finrank ℂ (Fin 2 → ℂ) :=
  clock_shift_finrank_dvd 2 (-1) (IsPrimitiveRoot.neg_one 0 (by norm_num)) clockOp shiftOp
    ⟨⟨clockOp, clockOp, clockOp_sq, clockOp_sq⟩, rfl⟩
    ⟨⟨shiftOp, shiftOp, shiftOp_sq, shiftOp_sq⟩, rfl⟩ clock_shift_rel

end CoelestisTest.ParticlePhysics
