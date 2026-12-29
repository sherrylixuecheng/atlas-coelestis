import Coelestis.Response.ClosedShellTDHFLinearization
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.ODE.ExistUnique

/-!
# RS-09 · Local nonlinear closed-shell TDHF projector flow

The autonomous finite electronic TDHF equation uses the closed-shell
Fock contraction with real permutationally symmetric two-electron
integrals and a Hermitian one-body matrix. A Hermitian idempotent initial
density determines a differentiable trajectory for sufficiently small
positive and negative times. The density remains Hermitian and
idempotent with the same trace. Any other differentiable solution of the
same equation near zero and with the same initial density agrees as a
germ at zero. Existence and uniqueness use the differentiable polynomial
commutator field. The adjoint solves the same equation, the idempotence
defect obeys a homogeneous commutator, and the trace derivative vanishes.

Catalogue ID RS-09. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set Coelestis.MeanField
open scoped Matrix Matrix.Norms.Operator Topology

namespace Coelestis.Response

variable {o v : Type*} [Fintype o] [Fintype v] [DecidableEq o] [DecidableEq v]

private theorem flow_germ_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (hf : ContDiff ℝ 1 f) {D D' : ℝ → E} (hStart : D 0 = D' 0)
    (hD : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt D (f (D t)) t)
    (hD' : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt D' (f (D' t)) t) :
    D =ᶠ[𝓝 (0 : ℝ)] D' := by
  obtain ⟨K, U, hU, hLip⟩ := hf.contDiffAt.exists_lipschitzOnWith (x := D 0)
  have hStay : ∀ᶠ t in 𝓝 (0 : ℝ), D t ∈ U :=
    (hD.self_of_nhds.continuousAt.tendsto.eventually hU)
  have hStay' : ∀ᶠ t in 𝓝 (0 : ℝ), D' t ∈ U :=
    hD'.self_of_nhds.continuousAt.tendsto.eventually (hStart ▸ hU)
  exact ODE_solution_unique_of_eventually (v := fun _ => f) (s := fun _ => U)
    (Eventually.of_forall fun _ => hLip) (hD.and hStay) (hD'.and hStay') hStart

private abbrev Density (o v : Type*) := Matrix (o ⊕ v) (o ⊕ v) ℂ

private noncomputable def twoElectronLinear
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) : Density o v →ₗ[ℝ] Density o v where
  toFun := closedShellTwoElectron (fun p q r s => (g p q r s : ℂ))
  map_add' A B := by
    ext p q
    simp only [closedShellTwoElectron, Matrix.of_apply, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' a A := by
    ext p q
    simp only [closedShellTwoElectron, Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_mul_assoc,
      Finset.smul_sum]

private noncomputable def flowFock (h : Density o v)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (D : Density o v) : Density o v :=
  closedShellFock h (fun p q r s => (g p q r s : ℂ)) D

omit [DecidableEq o] [DecidableEq v] in
private theorem flowFock_contDiff (h : Density o v)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) : ContDiff ℝ 1 (flowFock h g) := by
  let G : Density o v →L[ℝ] Density o v := LinearMap.toContinuousLinearMap (twoElectronLinear g)
  change ContDiff ℝ 1 (fun D => h + G D)
  exact contDiff_const.add G.contDiff

omit [DecidableEq o] [DecidableEq v] in
private theorem flowFock_adjoint (h : Density o v) (hh : h.IsHermitian)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hg : IsRealERI g) (D : Density o v) :
    (flowFock h g D)ᴴ = flowFock h g Dᴴ := by
  have hPair (p q r s : o ⊕ v) : (g p q r s : ℂ) = (g r s p q : ℂ) := by
    rw [(hg p q r s).2]
  have hConj (p q r s : o ⊕ v) : star (g p q r s : ℂ) = (g q p s r : ℂ) := by
    rw [(hg p q r s).1, hg.swap34 q p r s]
    simp
  unfold flowFock closedShellFock
  rw [Matrix.conjTranspose_add, hh]
  congr 1
  ext p q
  simp only [Matrix.conjTranspose_apply, closedShellTwoElectron, Matrix.of_apply, star_sum,
    star_mul', star_sub, hConj]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [hPair s q p r, show star (2 : ℂ) = 2 by simp]

private theorem flowField_adjoint (h : Density o v) (hh : h.IsHermitian)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (hg : IsRealERI g) (D : Density o v) :
    (closedShellTDHFField h g D)ᴴ = closedShellTDHFField h g Dᴴ := by
  change ((-Complex.I) • (flowFock h g D * D - D * flowFock h g D))ᴴ =
    (-Complex.I) • (flowFock h g Dᴴ * Dᴴ - Dᴴ * flowFock h g Dᴴ)
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, flowFock_adjoint h hh g hg, star_neg, Complex.star_def, Complex.conj_I,
    neg_neg, neg_smul, ← smul_neg, neg_sub]

private noncomputable def commutatorAt (h : Density o v)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (D X : Density o v) : Density o v :=
  let A := (-Complex.I) • flowFock h g D
  A * X - X * A

private theorem flowField_eq_commutator (h : Density o v)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) (D : Density o v) :
    closedShellTDHFField h g D = commutatorAt h g D D := by
  change (-Complex.I) • (flowFock h g D * D - D * flowFock h g D) = _
  simp only [commutatorAt, smul_mul_assoc, mul_smul_comm, smul_sub]

private theorem commutatorAt_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : Density o v) (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    {D X : E → Density o v} (hD : ContDiff ℝ 1 D) (hX : ContDiff ℝ 1 X) :
    ContDiff ℝ 1 (fun p => commutatorAt h g (D p) (X p)) := by
  have hA := ((flowFock_contDiff h g).comp hD).const_smul (-Complex.I)
  exact (hA.mul hX).sub (hX.mul hA)

private theorem commutator_defect_product_rule {R : Type*} [Ring R] (A X : R) :
    (A * X - X * A) * X + X * (A * X - X * A) - (A * X - X * A) =
      A * (X * X - X) - (X * X - X) * A := by
  noncomm_ring

private theorem flow_defect_derivative (h : Density o v)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ) {D : ℝ → Density o v} {t : ℝ}
    (hD : HasDerivAt D (closedShellTDHFField h g (D t)) t) :
    HasDerivAt (fun s => D s * D s - D s)
      (commutatorAt h g (D t) (D t * D t - D t)) t := by
  have hDeriv := (hD.fun_mul hD).fun_sub hD
  rw [flowField_eq_commutator h g] at hDeriv
  have hCoeff :
      commutatorAt h g (D t) (D t) * D t + D t * commutatorAt h g (D t) (D t) -
          commutatorAt h g (D t) (D t) =
        commutatorAt h g (D t) (D t * D t - D t) := by
    exact commutator_defect_product_rule ((-Complex.I) • flowFock h g (D t)) (D t)
  rw [hCoeff] at hDeriv
  exact hDeriv

/-- The local autonomous TDHF flow preserves the Hermitian projector and
its electron-count convention. Uniqueness compares the germs through the
common initial time, including solutions defined on smaller intervals. -/
theorem closedShellTDHF_local_projector_flow
    (h : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (g : o ⊕ v → o ⊕ v → o ⊕ v → o ⊕ v → ℝ)
    (D₀ : Matrix (o ⊕ v) (o ⊕ v) ℂ)
    (hh : h.IsHermitian) (hg : IsRealERI g)
    (hHerm : D₀.IsHermitian) (hIdem : D₀ * D₀ = D₀) :
    ∃ (D : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ) (ε : ℝ),
      0 < ε ∧ D 0 = D₀ ∧
      (∀ t ∈ Ioo (-ε) ε,
        HasDerivAt D (closedShellTDHFField h g (D t)) t ∧
        (D t).IsHermitian ∧ D t * D t = D t ∧ trace (D t) = trace D₀) ∧
      (∀ D' : ℝ → Matrix (o ⊕ v) (o ⊕ v) ℂ,
        D' 0 = D₀ →
        (∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt D' (closedShellTDHFField h g (D' t)) t) →
        D' =ᶠ[𝓝 (0 : ℝ)] D) := by
  let f := closedShellTDHFField h g
  have hf : ContDiff ℝ 1 f := by
    have hFieldEq : f = fun D => commutatorAt h g D D :=
      funext (flowField_eq_commutator h g)
    rw [hFieldEq]
    exact commutatorAt_contDiff h g contDiff_id contDiff_id
  obtain ⟨D, hD₀, δ, hδ, hDerivative⟩ :=
    hf.contDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀
      (x₀ := D₀) (0 : ℝ)
  have hLocal : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt D (f (D t)) t := by
    filter_upwards [Ioo_mem_nhds (show -δ < 0 by linarith) hδ] with t ht
    exact hDerivative t (by simpa only [zero_sub, zero_add] using ht)
  let adjoint : Density o v →L[ℝ] Density o v :=
    LinearMap.toContinuousLinearMap (Matrix.conjTransposeLinearEquiv (o ⊕ v) (o ⊕ v) ℝ ℂ).toLinearMap
  have hAdjoint₀ : (D 0)ᴴ = D 0 := by rw [hD₀]; exact hHerm
  have hAdjoint : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => (D s)ᴴ) (f ((D t)ᴴ)) t := by
    filter_upwards [hLocal] with t ht
    have hDeriv := adjoint.hasFDerivAt.comp_hasDerivAt t ht
    change HasDerivAt (fun s => (D s)ᴴ) (f (D t))ᴴ t at hDeriv
    simpa only [f, flowField_adjoint h hh g hg] using hDeriv
  have hHermLocal : ∀ᶠ t in 𝓝 (0 : ℝ), (D t).IsHermitian :=
    flow_germ_unique f hf hAdjoint₀ hAdjoint hLocal
  let coupled (X : Density o v × Density o v) : Density o v × Density o v :=
    (f X.1, commutatorAt h g X.1 X.2)
  have hCoupled : ContDiff ℝ 1 coupled :=
    (hf.comp contDiff_fst).prodMk (commutatorAt_contDiff h g contDiff_fst contDiff_snd)
  let defect (t : ℝ) := D t * D t - D t
  have hDefect₀ : (D 0, defect 0) = (D 0, (0 : Density o v)) := by
    simp only [defect, hD₀, hIdem, sub_self]
  have hDefect : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => (D s, defect s)) (coupled (D t, defect t)) t := by
    filter_upwards [hLocal] with t ht
    exact ht.prodMk (flow_defect_derivative h g ht)
  have hZeroDefect : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => (D s, (0 : Density o v))) (coupled (D t, 0)) t := by
    filter_upwards [hLocal] with t ht
    have hZero : commutatorAt h g (D t) 0 = 0 := by simp [commutatorAt]
    change HasDerivAt (fun s => (D s, (0 : Density o v)))
      (f (D t), commutatorAt h g (D t) 0) t
    rw [hZero]
    have hConst : HasDerivAt (fun _ : ℝ => (0 : Density o v)) (0 : Density o v) t :=
      hasDerivAt_const t _
    exact ht.prodMk hConst
  have hIdemLocal : ∀ᶠ t in 𝓝 (0 : ℝ), D t * D t = D t := by
    filter_upwards [flow_germ_unique coupled hCoupled hDefect₀ hDefect hZeroDefect] with t ht
    exact sub_eq_zero.mp (congrArg Prod.snd ht)
  let tr : Density o v →L[ℝ] ℂ := LinearMap.toContinuousLinearMap (traceLinearMap (o ⊕ v) ℝ ℂ)
  have hTraceDeriv : ∀ᶠ t in 𝓝 (0 : ℝ),
      HasDerivAt (fun s => trace (D s)) (0 : ℂ) t := by
    filter_upwards [hLocal] with t ht
    have hDeriv := tr.hasFDerivAt.comp_hasDerivAt t ht
    change HasDerivAt (fun s => trace (D s)) (trace (f (D t))) t at hDeriv
    have hTraceZero : trace (f (D t)) = 0 := by
      change trace (closedShellTDHFField h g (D t)) = 0
      rw [flowField_eq_commutator, commutatorAt, trace_sub, trace_mul_comm, sub_self]
    simpa only [hTraceZero] using hDeriv
  have hTraceLocal : ∀ᶠ t in 𝓝 (0 : ℝ), trace (D t) = trace D₀ := by
    have hZeroField : ContDiff ℝ 1 (fun _ : ℂ => (0 : ℂ)) := contDiff_const
    exact flow_germ_unique (fun _ : ℂ => (0 : ℂ)) hZeroField (congrArg trace hD₀)
      hTraceDeriv (Eventually.of_forall fun t => hasDerivAt_const t _)
  obtain ⟨ε, hε, hProps⟩ :=
    Metric.eventually_nhds_iff_ball.mp (hLocal.and (hHermLocal.and (hIdemLocal.and hTraceLocal)))
  refine ⟨D, ε, hε, hD₀, ?_, ?_⟩
  · intro t ht
    exact hProps t (by simpa only [Real.ball_eq_Ioo, zero_sub, zero_add] using ht)
  · intro D' hD' hLocal'
    exact flow_germ_unique f hf (hD'.trans hD₀.symm) hLocal' hLocal

end Coelestis.Response
