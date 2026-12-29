import Coelestis.Response.CoupledPerturbedHF
import CoelestisShared.SimpleEigenpairBranch
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# RS-08 · A local stationary closed-shell Hartree–Fock branch

In a finite real canonical orbital basis, an invertible coupled-perturbed
Hartree–Fock Hessian gives a local C¹ branch of stationary RHF densities.
The occupied–virtual graph chart gives orthogonal projectors of the
reference rank. Graph invariance under the actual self-consistent Fock
operator determines the implicit equation and its reference Jacobian.

The perturbation is a real symmetric one-body perturbation in a fixed
orthonormal basis. The conclusion is stationarity with the prescribed
density response. No positivity of the Hessian, minimizing property,
basis response or branch at a singular Hessian is asserted.
-/

set_option autoImplicit false

open Filter Matrix
open scoped Matrix Topology ContDiff

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

private lemma rhf_matrix_mul_contDiff {P a b c : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype b] {x : P} {M : P → Matrix a b ℝ} {N : P → Matrix b c ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 1 (fun p => M p i j) x)
    (hN : ∀ i j, ContDiffAt ℝ 1 (fun p => N p i j) x) (i : a) (j : c) :
    ContDiffAt ℝ 1 (fun p => (M p * N p) i j) x := by
  simpa only [Matrix.mul_apply] using
    (ContDiffAt.sum (s := Finset.univ) fun k _ => (hM i k).mul (hN k j))

private lemma rhf_matrix_mul_hasDerivAt {a b c : Type*} [Fintype b]
    {M : ℝ → Matrix a b ℝ} {N : ℝ → Matrix b c ℝ} {M' : Matrix a b ℝ} {N' : Matrix b c ℝ}
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' i j) 0)
    (hN : ∀ i j, HasDerivAt (fun t => N t i j) (N' i j) 0) (i : a) (j : c) :
    HasDerivAt (fun t => (M t * N t) i j) ((M' * N 0 + M 0 * N') i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hM i k).fun_mul (hN k j)

private lemma rhf_matrix_det_contDiff {P a : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype a] [DecidableEq a] {x : P} {M : P → Matrix a a ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 1 (fun p => M p i j) x) :
    ContDiffAt ℝ 1 (fun p => (M p).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul
    (contDiffAt_prod fun i _ => hM (σ i) i)

private lemma rhf_matrix_inv_contDiff {P a : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [Fintype a] [DecidableEq a] {x : P} {M : P → Matrix a a ℝ}
    (hM : ∀ i j, ContDiffAt ℝ 1 (fun p => M p i j) x) (h0 : IsUnit (M x).det)
    (i j : a) : ContDiffAt ℝ 1 (fun p => ((M p)⁻¹) i j) x := by
  have hInv : ContDiffAt ℝ 1 (fun p => (M p).det⁻¹) x :=
    (rhf_matrix_det_contDiff hM).inv (isUnit_iff_ne_zero.mp h0)
  have hAdj : ContDiffAt ℝ 1 (fun p => (M p).adjugate i j) x := by
    simp only [Matrix.adjugate_apply]
    apply rhf_matrix_det_contDiff
    intro k b
    by_cases hk : k = j
    · subst k
      simpa only [Matrix.updateRow_self] using
        (contDiffAt_const (c := (Pi.single i (1 : ℝ) : a → ℝ) b) (x := x))
    · simpa only [Matrix.updateRow_ne hk] using hM k b
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul] using
    hInv.mul hAdj

private def rhfGraphFrame (U : v × o → ℝ) : Matrix (o ⊕ v) o ℝ :=
  Matrix.of fun p i => p.elim (fun j => (1 : Matrix o o ℝ) j i) (fun a => U (a, i))

private def rhfGraphGram (U : v × o → ℝ) : Matrix o o ℝ :=
  (rhfGraphFrame U)ᵀ * rhfGraphFrame U

private noncomputable def rhfGraphDensity (U : v × o → ℝ) : Matrix (o ⊕ v) (o ⊕ v) ℝ :=
  rhfGraphFrame U * (rhfGraphGram U)⁻¹ * (rhfGraphFrame U)ᵀ

private lemma rhfGraphGram_zero : rhfGraphGram (0 : v × o → ℝ) = 1 := by
  ext i j
  simp only [rhfGraphGram, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
    rhfGraphFrame, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  change (((1 : Matrix o o ℝ)ᵀ * (1 : Matrix o o ℝ)) i j) = _
  rw [Matrix.transpose_one, Matrix.one_mul]

private lemma rhfGraphDensity_zero : rhfGraphDensity (0 : v × o → ℝ) =
    (occProj : Matrix (o ⊕ v) (o ⊕ v) ℝ) := by
  rw [rhfGraphDensity, rhfGraphGram_zero, inv_one, Matrix.mul_one]
  ext p q
  rcases p with i | a <;> rcases q with j | b <;>
    simp [occProj, rhfGraphFrame, Matrix.mul_apply, Matrix.one_apply, Function.swap, eq_comm]

private lemma rhfGraphFrame_contDiff (i : o ⊕ v) (j : o) (U : v × o → ℝ) :
    ContDiffAt ℝ 1 (fun X : v × o → ℝ => rhfGraphFrame X i j) U := by
  rcases i with i | a
  · exact contDiffAt_const
  · exact (contDiff_pi.mp contDiff_id (a, j)).contDiffAt

private lemma rhfGraphGram_contDiff (i j : o) (U : v × o → ℝ) :
    ContDiffAt ℝ 1 (fun X : v × o → ℝ => rhfGraphGram X i j) U :=
  rhf_matrix_mul_contDiff (fun r s => rhfGraphFrame_contDiff s r U)
    (fun r s => rhfGraphFrame_contDiff r s U) i j

private lemma rhfGraphGram_eventually_unit :
    ∀ᶠ U : v × o → ℝ in 𝓝 0, IsUnit (rhfGraphGram U).det := by
  have hG : Continuous fun U : v × o → ℝ => rhfGraphGram U := by
    exact continuous_matrix fun i j =>
      continuous_iff_continuousAt.mpr fun V => (rhfGraphGram_contDiff i j V).continuousAt
  have h0 : (rhfGraphGram (0 : v × o → ℝ)).det ≠ 0 := by simp [rhfGraphGram_zero]
  filter_upwards [hG.matrix_det.continuousAt.eventually_ne h0] with U hU
  exact isUnit_iff_ne_zero.mpr hU

private lemma rhfGraphDensity_contDiff (p q : o ⊕ v) :
    ContDiffAt ℝ 1 (fun U : v × o → ℝ => rhfGraphDensity U p q) 0 :=
  rhf_matrix_mul_contDiff
    (fun i j => rhf_matrix_mul_contDiff (fun r s => rhfGraphFrame_contDiff r s 0)
      (rhf_matrix_inv_contDiff (fun r s => rhfGraphGram_contDiff r s 0)
        (by simp [rhfGraphGram_zero])) i j)
    (fun i j => rhfGraphFrame_contDiff j i 0) p q

private lemma rhfGraphDensity_symm (U : v × o → ℝ) : (rhfGraphDensity U).IsSymm := by
  have hg : (rhfGraphGram U)ᵀ = rhfGraphGram U := by
    simp only [rhfGraphGram, transpose_mul, transpose_transpose]
  have hgInv : ((rhfGraphGram U)⁻¹)ᵀ = (rhfGraphGram U)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hg]
  change (rhfGraphDensity U)ᵀ = rhfGraphDensity U
  simp only [rhfGraphDensity, transpose_mul, transpose_transpose, hgInv, Matrix.mul_assoc]

private lemma rhfGraphDensity_mul_frame (U : v × o → ℝ) (hU : IsUnit (rhfGraphGram U).det) :
    rhfGraphDensity U * rhfGraphFrame U = rhfGraphFrame U := by
  change (rhfGraphFrame U * (rhfGraphGram U)⁻¹ * (rhfGraphFrame U)ᵀ) * rhfGraphFrame U = _
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← rhfGraphGram, nonsing_inv_mul _ hU, Matrix.mul_one]

private lemma rhfGraphDensity_idem (U : v × o → ℝ) (hU : IsUnit (rhfGraphGram U).det) :
    rhfGraphDensity U * rhfGraphDensity U = rhfGraphDensity U := by
  calc
    _ = rhfGraphDensity U * rhfGraphFrame U * (rhfGraphGram U)⁻¹ * (rhfGraphFrame U)ᵀ := by
      simp only [rhfGraphDensity, Matrix.mul_assoc]
    _ = _ := by rw [rhfGraphDensity_mul_frame U hU]; rfl

private lemma rhfGraphDensity_trace (U : v × o → ℝ) (hU : IsUnit (rhfGraphGram U).det) :
    (rhfGraphDensity U).trace = Fintype.card o := by
  rw [rhfGraphDensity, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← rhfGraphGram, mul_nonsing_inv _ hU,
    Matrix.trace_one]

private def rhfGraphTangent (U : v × o → ℝ) : Matrix (o ⊕ v) o ℝ :=
  Matrix.of fun p i => p.elim (fun _ => 0) (fun a => U (a, i))

private lemma rhfGraphFrame_hasDerivAt (U : v × o → ℝ) (p : o ⊕ v) (i : o) :
    HasDerivAt (fun t : ℝ => rhfGraphFrame (t • U) p i) (rhfGraphTangent U p i) 0 := by
  rcases p with j | a
  · exact hasDerivAt_const 0 _
  · simpa only [rhfGraphFrame, rhfGraphTangent, Matrix.of_apply, Sum.elim_inr, Pi.smul_apply,
      smul_eq_mul, one_mul, id_eq] using (hasDerivAt_id (0 : ℝ)).mul_const (U (a, i))

private lemma rhf_mul_zero_frame (M : Matrix (o ⊕ v) (o ⊕ v) ℝ) (p : o ⊕ v) (i : o) :
    (M * rhfGraphFrame (0 : v × o → ℝ)) p i = M p (Sum.inl i) := by
  simp [rhfGraphFrame, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, mul_ite]

private lemma rhfGraphDensity_hasDerivAt (U : v × o → ℝ) (p q : o ⊕ v) :
    HasDerivAt (fun t : ℝ => rhfGraphDensity (t • U) p q) (ovDensity U p q) 0 := by
  let D (t : ℝ) := rhfGraphDensity (t • U)
  let J (t : ℝ) := rhfGraphFrame (t • U)
  let D' := Matrix.of fun p q => deriv (fun t => D t p q) 0
  have hLine : ContDiff ℝ 1 (fun t : ℝ => t • U) := contDiff_id.smul contDiff_const
  have hLine0 : (0 : ℝ) • U = 0 := zero_smul _ _
  have hD (p q : o ⊕ v) : HasDerivAt (fun t => D t p q) (D' p q) 0 := by
    have hD₀ : ContDiffAt ℝ 1 (fun W => rhfGraphDensity W p q) ((0 : ℝ) • U) := by
      rw [hLine0]
      exact rhfGraphDensity_contDiff p q
    exact ((hD₀.comp 0 hLine.contDiffAt).differentiableAt (by norm_num)).hasDerivAt
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), IsUnit (rhfGraphGram (t • U)).det := by
    have hT : Tendsto (fun t : ℝ => t • U) (𝓝 0) (𝓝 0) := by
      simpa only [hLine0] using (hLine.continuous.continuousAt (x := (0 : ℝ))).tendsto
    exact hT.eventually rhfGraphGram_eventually_unit
  have hSym : D'.IsSymm := deriv_isSymm hD
    (Eventually.of_forall fun t => rhfGraphDensity_symm (t • U))
  have hIdem := deriv_idem hD (hNear.mono fun t ht => rhfGraphDensity_idem (t • U) ht)
  have hD0 : D 0 = occProj := by simp only [D, hLine0, rhfGraphDensity_zero]
  rw [hD0] at hIdem
  have hVo : voBlock D' = U := by
    funext ai
    obtain ⟨a, i⟩ := ai
    have hDJ := rhf_matrix_mul_hasDerivAt hD (rhfGraphFrame_hasDerivAt U) (Sum.inr a) i
    have hSame : (fun t => (D t * J t) (Sum.inr a) i) =ᶠ[𝓝 0]
        fun t => J t (Sum.inr a) i := by
      filter_upwards [hNear] with t ht
      exact congrArg (fun M : Matrix (o ⊕ v) o ℝ => M (Sum.inr a) i)
        (rhfGraphDensity_mul_frame (t • U) ht)
    have heq := hDJ.unique
      ((rhfGraphFrame_hasDerivAt U (Sum.inr a) i).congr_of_eventuallyEq hSame)
    simp only [hD0, zero_smul, Matrix.add_apply, rhf_mul_zero_frame] at heq
    simpa [voBlock, occProj, rhfGraphTangent, Matrix.mul_apply, Fintype.sum_sum_type] using heq
  have hDO := (isOV_iff hSym).mp hIdem
  rw [hVo] at hDO
  rw [← hDO]
  exact hD p q

private noncomputable def rhfGraphColumns (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (p : ℝ × (v × o → ℝ)) :
    Matrix (o ⊕ v) o ℝ :=
  rhfFock h V eri p.1 (rhfGraphDensity p.2) * rhfGraphFrame p.2

private noncomputable def rhfGraphResidual (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (p : ℝ × (v × o → ℝ)) :
    v × o → ℝ :=
  fun ai => rhfGraphColumns h V eri p (Sum.inr ai.1) ai.2 -
    ∑ j, p.2 (ai.1, j) * rhfGraphColumns h V eri p (Sum.inl j) ai.2

private lemma rhfGraphResidual_contDiff (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) :
    ContDiffAt ℝ 1 (rhfGraphResidual h V eri) (0, 0) := by
  have hD (p q : o ⊕ v) : ContDiffAt ℝ 1
      (fun x : ℝ × (v × o → ℝ) => rhfGraphDensity x.2 p q) (0, 0) :=
    show ContDiffAt ℝ 1 ((fun U : v × o → ℝ => rhfGraphDensity U p q) ∘
        (Prod.snd : ℝ × (v × o → ℝ) → v × o → ℝ)) (0, 0) from
      (rhfGraphDensity_contDiff p q).comp (0, 0) contDiffAt_snd
  have hJ (p : o ⊕ v) (i : o) : ContDiffAt ℝ 1
      (fun x : ℝ × (v × o → ℝ) => rhfGraphFrame x.2 p i) (0, 0) :=
    show ContDiffAt ℝ 1 ((fun U : v × o → ℝ => rhfGraphFrame U p i) ∘
        (Prod.snd : ℝ × (v × o → ℝ) → v × o → ℝ)) (0, 0) from
      (rhfGraphFrame_contDiff p i 0).comp (0, 0) contDiffAt_snd
  have hF (p q : o ⊕ v) : ContDiffAt ℝ 1
      (fun x : ℝ × (v × o → ℝ) => rhfFock h V eri x.1 (rhfGraphDensity x.2) p q) (0, 0) := by
    simp only [rhfFock, rhfTwoElectron, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply]
    exact (contDiffAt_const.add (contDiffAt_fst.mul contDiffAt_const)).add
      (ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ => (hD r s).mul contDiffAt_const)
  have hM (p : o ⊕ v) (i : o) : ContDiffAt ℝ 1
      (fun x : ℝ × (v × o → ℝ) => rhfGraphColumns h V eri x p i) (0, 0) :=
    rhf_matrix_mul_contDiff hF hJ p i
  refine contDiffAt_pi.mpr fun ai => (hM (Sum.inr ai.1) ai.2).sub ?_
  exact ContDiffAt.sum fun j _ =>
    ((contDiff_pi.mp contDiff_id (ai.1, j)).contDiffAt.comp (0, 0) contDiffAt_snd).mul
      (hM (Sum.inl j) ai.2)

private lemma rhfGraphResidual_zero (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hCanon : rhfFock h V eri 0 occProj = diagonal ε) :
    rhfGraphResidual h V eri (0, 0) = 0 := by
  funext ai
  simp [rhfGraphResidual, rhfGraphColumns, rhfGraphDensity_zero, hCanon, rhfGraphFrame]

private lemma rhfGraphResidual_column_hasDerivAt (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hERI : IsRealERI eri) (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (U : v × o → ℝ) (a : v) (i : o) :
    HasDerivAt (fun t : ℝ => rhfGraphResidual h V eri (0, t • U) (a, i))
      ((cphfMatrix ε eri *ᵥ U) (a, i)) 0 := by
  let F (t : ℝ) := rhfFock h V eri 0 (rhfGraphDensity (t • U))
  let M (t : ℝ) := rhfGraphColumns h V eri (0, t • U)
  let M' := rhfTwoElectron eri (ovDensity U) * rhfGraphFrame (0 : v × o → ℝ) +
    diagonal ε * rhfGraphTangent U
  have hF (p q : o ⊕ v) :
      HasDerivAt (fun t => F t p q) (rhfTwoElectron eri (ovDensity U) p q) 0 := by
    simpa only [F, rhfFock, zero_smul, add_zero, Matrix.add_apply] using
      (hasDerivAt_rhfTwoElectron_apply eri (rhfGraphDensity_hasDerivAt U) p q).const_add (h p q)
  have hF0 : F 0 = diagonal ε := by simpa only [F, zero_smul, rhfGraphDensity_zero] using hCanon
  have hM (p : o ⊕ v) (q : o) : HasDerivAt (fun t => M t p q) (M' p q) 0 := by
    simpa only [M, rhfGraphColumns, Prod.fst, Prod.snd, zero_smul, hF0, M'] using
      rhf_matrix_mul_hasDerivAt hF (rhfGraphFrame_hasDerivAt U) p q
  have hM0 (j : o) : M 0 (Sum.inl j) i = ε (Sum.inl j) * (1 : Matrix o o ℝ) j i := by
    change (F 0 * rhfGraphFrame ((0 : ℝ) • U)) (Sum.inl j) i = _
    simp [hF0, rhfGraphFrame]
  have hExtra : HasDerivAt
      (fun t : ℝ => ∑ j, (t • U) (a, j) * M t (Sum.inl j) i)
      (∑ j, U (a, j) * M 0 (Sum.inl j) i) 0 := by
    simp only [Pi.smul_apply, smul_eq_mul]
    refine (HasDerivAt.fun_sum fun j _ =>
      ((hasDerivAt_id (0 : ℝ)).mul_const (U (a, j))).fun_mul (hM (Sum.inl j) i)).congr_deriv ?_
    simp
  refine ((hM (Sum.inr a) i).fun_sub hExtra).congr_deriv ?_
  have hSum : (∑ j, U (a, j) * M 0 (Sum.inl j) i) = ε (Sum.inl i) * U (a, i) := by
    simp [hM0, Matrix.one_apply, mul_ite, mul_assoc, mul_comm, mul_left_comm]
  change ((rhfTwoElectron eri (ovDensity U) * rhfGraphFrame (0 : v × o → ℝ) +
      diagonal ε * rhfGraphTangent U) (Sum.inr a) i) -
    (∑ j, U (a, j) * M 0 (Sum.inl j) i) = _
  rw [hSum, cphfMatrix_mulVec_apply hERI, Matrix.add_apply, rhf_mul_zero_frame, Matrix.diagonal_mul]
  change rhfTwoElectron eri (ovDensity U) (Sum.inr a) (Sum.inl i) +
      ε (Sum.inr a) * U (a, i) - ε (Sum.inl i) * U (a, i) = _
  ring

private lemma rhfGraph_isRHFSolution (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hh : h.IsSymm) (hV : V.IsSymm)
    (hERI : IsRealERI eri) (t : ℝ) (U : v × o → ℝ)
    (hU : IsUnit (rhfGraphGram U).det) (hZero : rhfGraphResidual h V eri (t, U) = 0) :
    IsRHFSolution (rhfFock h V eri t (rhfGraphDensity U)) (rhfGraphDensity U) (Fintype.card o) := by
  let D := rhfGraphDensity U
  let F := rhfFock h V eri t D
  let J := rhfGraphFrame U
  let L := (F * J).submatrix Sum.inl id
  have hDJ : D * J = J := rhfGraphDensity_mul_frame U hU
  have hD : D.IsSymm := rhfGraphDensity_symm U
  have hF : F.IsSymm := by
    ext p q
    simp only [F, rhfFock, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      hh.apply p q, hV.apply p q, rhfTwoElectron_symm_apply hERI hD p q]
  have hInv : F * J = J * L := by
    ext p i
    rcases p with j | a
    · simp [J, L, rhfGraphFrame, Matrix.mul_apply, Matrix.one_apply]
    · have hr := congrFun hZero ((a, i) : v × o)
      change (F * J) (Sum.inr a) i - (∑ j, U (a, j) * (F * J) (Sum.inl j) i) = 0 at hr
      rw [sub_eq_zero] at hr
      simpa [J, L, rhfGraphFrame, Matrix.mul_apply] using hr
  have hDFJ : D * (F * J) = F * J := by rw [hInv, ← Matrix.mul_assoc, hDJ]
  have hMiddle : D * F * D = F * D := by
    calc
      _ = (D * (F * J)) * (rhfGraphGram U)⁻¹ * Jᵀ := by
        simp only [D, J, rhfGraphDensity, Matrix.mul_assoc]
      _ = _ := by rw [hDFJ]; simp only [D, J, rhfGraphDensity, Matrix.mul_assoc]
  have hTrans := congrArg Matrix.transpose hMiddle
  change Dᵀ = D at hD
  change Fᵀ = F at hF
  simp only [Matrix.transpose_mul, hD, hF, ← Matrix.mul_assoc] at hTrans
  exact ⟨rhfGraphDensity_symm U, rhfGraphDensity_idem U hU, rhfGraphDensity_trace U hU,
    hMiddle.symm.trans hTrans⟩


/-- An invertible CPHF Hessian at a canonical real RHF reference gives a
local stationary density branch with the exact CPHF response. -/
theorem exists_rhf_stationary_branch_of_nonsingular_cphf
    (h V : Matrix (o ⊕ v) (o ⊕ v) ℝ)
    (eri : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (ε : o ⊕ v → ℝ)
    (hh : h.IsSymm) (hV : V.IsSymm) (hERI : IsRealERI eri)
    (hCanon : rhfFock h V eri 0 occProj = diagonal ε)
    (hDet : (cphfMatrix ε eri).det ≠ 0) :
    ∃ D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℝ, D 0 = occProj ∧
      (∀ p q, ContDiffAt ℝ 1 (fun t => D t p q) 0) ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), IsRHFSolution (rhfFock h V eri t (D t)) (D t) (Fintype.card o)) ∧
      ∀ p q, HasDerivAt (fun t => D t p q)
        (ovDensity (-((cphfMatrix ε eri)⁻¹ *ᵥ voBlock V)) p q) 0 := by
  let R := rhfGraphResidual h V eri
  have hR : ContDiffAt ℝ 1 R (0, 0) := rhfGraphResidual_contDiff h V eri
  have hR0 : R (0, 0) = 0 := rhfGraphResidual_zero h V eri ε hCanon
  let T := fderiv ℝ R (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (v × o → ℝ)
  have hJac (U : v × o → ℝ) : T U = cphfMatrix ε eri *ᵥ U := by
    funext ai
    rcases ai with ⟨a, i⟩
    have hAxis : HasDerivAt (fun t : ℝ => ((0 : ℝ), t • U)) (0, U) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk
        ((hasDerivAt_id (0 : ℝ)).smul_const U)
      simpa only [id_eq, one_smul] using h
    have hAtAxis : HasFDerivAt R (fderiv ℝ R (0, 0)) (0, (0 : ℝ) • U) := by
      simpa only [zero_smul] using (hR.differentiableAt (by norm_num)).hasFDerivAt
    let ev : (v × o → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (a, i)
    have hCoord := (ev.hasFDerivAt.comp (0, (0 : ℝ) • U) hAtAxis).comp_hasDerivAt 0 hAxis
    -- The composed Fréchet derivative and the coordinate calculation use the
    -- same real difference quotient, whose limit determines the Jacobian entry.
    have hCoordLimit := hCoord.tendsto_slope_zero
    have hColumnLimit :=
      (rhfGraphResidual_column_hasDerivAt h V eri ε hERI hCanon U a i).tendsto_slope_zero
    change Tendsto (fun t : ℝ => t⁻¹ * (R (0, (0 + t) • U) (a, i) - R (0, 0 • U) (a, i)))
      (𝓝[≠] 0) (𝓝 (T U (a, i))) at hCoordLimit
    change Tendsto (fun t : ℝ => t⁻¹ * (R (0, (0 + t) • U) (a, i) - R (0, 0 • U) (a, i)))
      (𝓝[≠] 0) (𝓝 ((cphfMatrix ε eri *ᵥ U) (a, i))) at hColumnLimit
    exact tendsto_nhds_unique hCoordLimit hColumnLimit
  have hInvertible : T.IsInvertible := by
    apply Coelestis.Shared.isInvertible_of_injective_finiteDimensional
    intro X Y hXY
    rw [hJac, hJac] at hXY
    have hEq := congrArg ((cphfMatrix ε eri)⁻¹ *ᵥ ·) hXY
    simpa only [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDet),
      one_mulVec] using hEq
  have hOne : (1 : ℕ∞ω) ≠ 0 := by norm_num
  let U := hR.implicitFunction hOne hInvertible
  have hU0 : U 0 = 0 := hR.implicitFunction_apply_self hOne hInvertible
  have hU : ContDiffAt ℝ 1 U 0 := hR.contDiffAt_implicitFunction hOne hInvertible
  have hUnear : Tendsto U (𝓝 0) (𝓝 0) := by
    simpa only [hU0] using hU.continuousAt.tendsto
  let D (t : ℝ) := rhfGraphDensity (U t)
  have hD0 : D 0 = occProj := by simp only [D, hU0, rhfGraphDensity_zero]
  have hD (p q : o ⊕ v) : ContDiffAt ℝ 1 (fun t => D t p q) 0 := by
    have h := rhfGraphDensity_contDiff (o := o) (v := v) p q
    rw [← hU0] at h
    exact h.comp 0 hU
  have hSolutions : ∀ᶠ t in 𝓝 (0 : ℝ),
      IsRHFSolution (rhfFock h V eri t (D t)) (D t) (Fintype.card o) := by
    filter_upwards [hR.eventually_apply_implicitFunction hOne hInvertible,
      hUnear.eventually rhfGraphGram_eventually_unit] with t ht hGram
    exact rhfGraph_isRHFSolution h V eri hh hV hERI t (U t) hGram (ht.trans hR0)
  let D' := Matrix.of fun p q => deriv (fun t => D t p q) 0
  have hD' (p q : o ⊕ v) : HasDerivAt (fun t => D t p q) (D' p q) 0 :=
    ((hD p q).differentiableAt (by norm_num)).hasDerivAt
  have hResponse := rhf_density_derivative_eq h V eri ε (Fintype.card o) D D'
    hERI hV hD' hSolutions hD0 hCanon hDet
  refine ⟨D, hD0, hD, hSolutions, fun p q => ?_⟩
  simpa only [← hResponse] using hD' p q

end Coelestis.Response
