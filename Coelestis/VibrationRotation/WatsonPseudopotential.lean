import Coelestis.VibrationRotation.WatsonPseudopotentialAlgebra
import Coelestis.VibrationRotation.WatsonQuantumOrdering
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Watson's pseudopotential `U = −(ħ²/8) Σ_a μ_aa` (VR-13)

**Theory.** Watson (1968) simplifies the Darling–Dennison vibration-rotation Hamiltonian
`H = ½ μ^{1/4} Σ_ab (J_a − π_a) μ_ab μ^{-1/2} (J_b − π_b) μ^{1/4} + ½ μ^{1/4} Σ_k P_k μ^{-1/2}
P_k μ^{1/4} + V` to `½ Σ_ab (J_a − π_a) μ_ab (J_b − π_b) + ½ Σ_k P_k² + U + V` with the
mass-dependent scalar `U = −(ħ²/8) Σ_a μ_aa`. `VibrationRotation.WatsonQuantumOrdering` shows
that the reordering leaves exactly the scalar `orderingPotential`. This file evaluates that scalar
and proves it equals `−(ħ²/8) Σ_a μ_aa`.

**Setting.** The function algebra is instantiated concretely: complex-valued functions of the
normal coordinates `Q : κ → ℝ`, with `∂_k f(Q) = d/dt f(Q + t e_k)|₀` (`modeDeriv`), the
coordinates `Q_k` (`modeCoord`), the Coriolis constants `ζ^a_kl` (`zetaComplex`),
`μ(Q) = I'(Q)⁻¹` (`reciprocalInertiaFn`, with `I'` = `effectiveInertia`) and the weight
`s = (det μ)^{1/4}` (`darlingDennisonFn`), `s⁻¹` its pointwise inverse. The molecule satisfies
the hypotheses of `VibrationRotation.WatsonSumRules` (`hCOM`, `hTrans`, `hOrtho`, `hEckart`,
completeness `hSpan`, `hM : Σ m ≠ 0`), with `hIePos : 0 < det I_e` (nonlinear reference geometry;
positive for positive masses). The configuration `Q` only needs `det I''(Q) ≠ 0`; this holds on a
neighbourhood of the reference geometry (`watson_pseudopotential_eventually`). Nothing about `U`
is assumed.

**Proof.** `∂_l` of `(X + tB)⁻¹` is `−X⁻¹ B X⁻¹` (`hasDerivAt_inv_line`, from the adjugate formula
and the derivative of `(X + tB)⁻¹(X + tB) = 1`). With `I'' = I_e + Σ Q_k B_k`, `K = I''⁻¹`,
`μ = K I_e K` (Watson's factorisation) and `s⁻¹ ∂_l s = −½ tr(K B_l)`
(`hasDerivAt_log_darlingDennisonWeight`), the three groups of terms of `orderingPotential`
become explicit: `s⁻¹ D_i s = −½ ((I_e⁻¹ I'')ᵀ ω(K))_i`, `Σ_j μ_ij s⁻¹ D_j s = −½ (K ω(K))_i`,
whose derivative is `omegaVariation`, and `∂_k(s⁻¹ ∂_k s) = ½ tr(K B_k K B_k)`.
`watson_pseudopotential_pointwise` (`VibrationRotation.WatsonPseudopotentialAlgebra`, which uses
the Coriolis action and the tensor sum rule of the normal modes) adds them up to
`−¼ tr(K I_e K) = −¼ Σ_a μ_aa`.

**Not covered.** Linear molecules (`det I_e = 0`) and configurations with `det I'' = 0`. The
operator algebra of `WatsonQuantumOrdering` (`φ`, `J_a`, `P_k`) is not instantiated by
unbounded operators on `L²`; this file evaluates the scalar `orderingPotential` it produces.

Catalogue id: VR-13. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.VibrationRotation

open Matrix Filter

/-! ### Derivatives of matrix entries along a line -/

theorem hasDerivAt_matrix_mul {A C : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' C' : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : ∀ p q, HasDerivAt (fun t => A t p q) (A' p q) 0)
    (hC : ∀ p q, HasDerivAt (fun t => C t p q) (C' p q) 0) (p q : Fin 3) :
    HasDerivAt (fun t => (A t * C t) p q) ((A' * C 0 + A 0 * C') p q) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun r _ => (hA p r).fun_mul (hC r q)

theorem hasDerivAt_matrix_trace {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' : Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ p q, HasDerivAt (fun t => A t p q) (A' p q) 0) :
    HasDerivAt (fun t => (A t).trace) A'.trace 0 := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun r _ => hA r r

theorem hasDerivAt_matrix_const (M : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) :
    HasDerivAt (fun _ : ℝ => M p q) ((0 : Matrix (Fin 3) (Fin 3) ℝ) p q) 0 := by
  simpa using hasDerivAt_const (0 : ℝ) (M p q)

theorem hasDerivAt_matrix_line (N B : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) :
    HasDerivAt (fun t : ℝ => (N + t • B) p q) (B p q) 0 := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (B p q)).const_add (N p q)

theorem differentiableAt_inv_line (N B : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det ≠ 0)
    (p q : Fin 3) : DifferentiableAt ℝ (fun t : ℝ => (N + t • B)⁻¹ p q) 0 := by
  have hInv : (fun t : ℝ => (N + t • B)⁻¹ p q) =
      fun t => ((N + t • B).det)⁻¹ * adjugate (N + t • B) p q := by
    funext t; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hInv]
  refine ((hasDerivAt_det_line N B).differentiableAt.inv (by simpa using hN)).mul ?_
  fin_cases p <;> fin_cases q <;>
    simp only [adjugate_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_fin_const, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
    fun_prop

/-- `d/dt (N + t B)⁻¹ = −N⁻¹ B N⁻¹` at `t = 0`, entrywise. -/
theorem hasDerivAt_inv_line (N B : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det ≠ 0) (p q : Fin 3) :
    HasDerivAt (fun t : ℝ => (N + t • B)⁻¹ p q) ((-(N⁻¹ * B * N⁻¹)) p q) 0 := by
  set K' : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun p q => deriv (fun t : ℝ => (N + t • B)⁻¹ p q) 0 with hK'def
  have hK : ∀ p q, HasDerivAt (fun t : ℝ => (N + t • B)⁻¹ p q) (K' p q) 0 := fun p q =>
    (differentiableAt_inv_line N B hN p q).hasDerivAt
  have hNe : ∀ᶠ t in nhds (0 : ℝ), (N + t • B).det ≠ 0 :=
    (hasDerivAt_det_line N B).continuousAt.eventually_ne (by simpa using hN)
  have hEq : K' * N + N⁻¹ * B = 0 := by
    ext p q
    have hL := hasDerivAt_matrix_mul hK (hasDerivAt_matrix_line N B) p q
    have hC : HasDerivAt (fun t : ℝ => ((N + t • B)⁻¹ * (N + t • B)) p q) 0 0 := by
      apply (hasDerivAt_const (0 : ℝ) ((1 : Matrix (Fin 3) (Fin 3) ℝ) p q)).congr_of_eventuallyEq
      filter_upwards [hNe] with t ht
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)]
    simpa using hL.unique hC
  have hK'v : K' = -(N⁻¹ * B * N⁻¹) := by
    have hR : K' = K' * N * N⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN), Matrix.mul_one]
    rw [hR, eq_neg_of_add_eq_zero_left hEq, Matrix.neg_mul]
  rw [← hK'v]
  exact hK p q

theorem hasDerivAt_bodyOmega_path (J : Matrix (Fin 3) (Fin 3) ℝ) {K : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {K' : Matrix (Fin 3) (Fin 3) ℝ} (hK : ∀ p q, HasDerivAt (fun t => K t p q) (K' p q) 0)
    (r : Fin 3) : HasDerivAt (fun t => bodyOmega J (K t) r) (bodyOmega J K' r) 0 := by
  have hM : ∀ p q, HasDerivAt (fun t => (J * K t - K t * J) p q) ((J * K' - K' * J) p q) 0 :=
    fun p q => by
      have h1 := hasDerivAt_matrix_mul (A := fun _ => J) (hasDerivAt_matrix_const J) hK p q
      have h2 := hasDerivAt_matrix_mul (C := fun _ => J) hK (hasDerivAt_matrix_const J) p q
      simpa using h1.fun_sub h2
  fin_cases r <;> simpa [bodyOmega, axialVec] using hM _ _

theorem hasDerivAt_omega_path (J : Matrix (Fin 3) (Fin 3) ℝ) {K : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {K' : Matrix (Fin 3) (Fin 3) ℝ} (hK : ∀ p q, HasDerivAt (fun t => K t p q) (K' p q) 0)
    (i : Fin 3) :
    HasDerivAt (fun t => -(1 / 2 : ℝ) * (K t *ᵥ bodyOmega J (K t)) i)
      (omegaVariation J (K 0) i K') 0 := by
  have hV : HasDerivAt (fun t => (K t *ᵥ bodyOmega J (K t)) i)
      ((K' *ᵥ bodyOmega J (K 0)) i + (K 0 *ᵥ bodyOmega J K') i) 0 := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun r _ => (hK i r).fun_mul (hasDerivAt_bodyOmega_path J hK r)
  exact hV.const_mul _

theorem hasDerivAt_trace_inv_line (N B C : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det ≠ 0) :
    HasDerivAt (fun t : ℝ => ((N + t • B)⁻¹ * C).trace) (-(N⁻¹ * B * N⁻¹ * C).trace) 0 := by
  have h := hasDerivAt_matrix_trace
    (hasDerivAt_matrix_mul (hasDerivAt_inv_line N B hN) (hasDerivAt_matrix_const C))
  simpa [Matrix.neg_mul, Matrix.trace_neg] using h

/-! ### The concrete model: complex functions of the normal coordinates -/

section Model

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- `∂_k f(Q) = d/dt f(Q + t e_k)|₀` on complex functions of the normal coordinates. -/
noncomputable def modeDeriv (k : κ) (f : (κ → ℝ) → ℂ) : (κ → ℝ) → ℂ :=
  fun Q => deriv (fun t : ℝ => f (Q + t • Pi.single k 1)) 0

/-- The coordinate function `Q ↦ Q_k`. -/
noncomputable def modeCoord (k : κ) : (κ → ℝ) → ℂ := fun Q => (Q k : ℂ)

/-- The Coriolis constants `ζ^i_kl` as complex numbers. -/
noncomputable def zetaComplex (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ) : Fin 3 → κ → κ → ℂ :=
  fun i k l => (coriolisZeta m c k l i : ℂ)

/-- The reciprocal inertia tensor `μ(Q) = I'(Q)⁻¹` as a matrix of functions. -/
noncomputable def reciprocalInertiaFn (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ) :
    Fin 3 → Fin 3 → (κ → ℝ) → ℂ :=
  fun i j Q => ((effectiveInertia m a c Q)⁻¹ i j : ℂ)

/-- The Darling–Dennison weight `s(Q) = (det μ(Q))^{1/4}`. -/
noncomputable def darlingDennisonFn (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ) :
    (κ → ℝ) → ℂ :=
  fun Q => ((((effectiveInertia m a c Q)⁻¹).det ^ (1 / 4 : ℝ) : ℝ) : ℂ)

/-- `y_il(Q) = Σ_k ζ^i_kl Q_k`, so that `D_i = Σ_l y_il ∂_l`. -/
noncomputable def coriolisWeight (m : ι → ℝ) (c : ι → κ → Fin 3 → ℝ) (i : Fin 3) (l : κ)
    (Q : κ → ℝ) : ℝ :=
  ∑ k, coriolisZeta m c k l i * Q k

/-- `v_l(Q) = −½ tr(I''(Q)⁻¹ B_l) = s⁻¹ ∂_l s`. -/
noncomputable def logWeightDeriv (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (l : κ) (Q : κ → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ * modeInertia m a c l).trace

theorem watsonHalfInertia_line' (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) (l : κ) (t : ℝ) :
    watsonHalfInertia m a c (Q + t • Pi.single l 1) =
      watsonHalfInertia m a c Q + t • modeInertia m a c l :=
  watsonHalfInertia_line m a c Q l t

theorem watsonHalfInertia_det_eventually (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) (l : κ) (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    ∀ᶠ t in nhds (0 : ℝ), (watsonHalfInertia m a c (Q + t • Pi.single l 1)).det ≠ 0 := by
  simp only [watsonHalfInertia_line']
  exact (hasDerivAt_det_line _ _).continuousAt.eventually_ne (by simpa using hN)

theorem inertiaField_symm (a : ι → Fin 3 → ℝ) (i j : Fin 3) :
    inertiaField a j i = inertiaField a i j := by
  funext α
  simp only [inertiaField, eq_comm (a := j), add_comm (a α j • _)]

theorem watsonHalfInertia_transpose (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) : (watsonHalfInertia m a c Q)ᵀ = watsonHalfInertia m a c Q := by
  ext i j
  rw [Matrix.transpose_apply, watsonHalfInertia, Matrix.add_apply, Matrix.add_apply,
    halfFirstOrder_apply, halfFirstOrder_apply, inertiaField_symm, ← Matrix.transpose_apply
      (inertiaTensor m a) j i, inertiaTensor_transpose]

theorem watsonHalfInertia_inv_transpose (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) :
    ((watsonHalfInertia m a c Q)⁻¹)ᵀ = (watsonHalfInertia m a c Q)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, watsonHalfInertia_transpose]

/-- `μ = I''⁻¹ I_e I''⁻¹` (from Watson's factorisation). -/
theorem reciprocalInertia_eq (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (Q : κ → ℝ) :
    (effectiveInertia m a c Q)⁻¹ = (watsonHalfInertia m a c Q)⁻¹ * inertiaTensor m a *
      (watsonHalfInertia m a c Q)⁻¹ := by
  rw [effectiveInertia_factorization m a c hCOM hTrans hOrtho hEckart hSpan hIe Q,
    Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hIe), Matrix.mul_assoc]

theorem reciprocalInertia_det_pos (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    0 < ((effectiveInertia m a c Q)⁻¹).det := by
  have hDet := effectiveInertia_det m a c hCOM hTrans hOrtho hEckart hSpan hIePos.ne' Q
  have hI' : (effectiveInertia m a c Q).det = (watsonHalfInertia m a c Q).det ^ 2 /
      (inertiaTensor m a).det := by
    rw [eq_div_iff hIePos.ne', hDet]
  rw [det_nonsing_inv, Ring.inverse_eq_inv', hI']
  positivity

/-- `∂_l s = s v_l` along the line `Q + t e_l`. -/
theorem hasDerivAt_darlingDennison (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (Q : κ → ℝ) (l : κ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    HasDerivAt (fun t : ℝ => ((effectiveInertia m a c (Q + t • Pi.single l 1))⁻¹).det ^ (1 / 4 : ℝ))
      (((effectiveInertia m a c Q)⁻¹).det ^ (1 / 4 : ℝ) * logWeightDeriv m a c l Q) 0 := by
  have hPos := reciprocalInertia_det_pos m a c hCOM hTrans hOrtho hEckart hSpan hIePos
  have hE := (hasDerivAt_log_darlingDennisonWeight m a c hCOM hTrans hOrtho hEckart hSpan
    hIePos.ne' Q l hN).exp
  refine (hE.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [watsonHalfInertia_det_eventually m a c Q l hN] with t ht
    rw [Real.rpow_def_of_pos (hPos _ ht)]
    ring_nf
  · rw [Real.rpow_def_of_pos (hPos Q hN), logWeightDeriv, modeInertia, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    simp only [zero_smul, add_zero]
    ring_nf

theorem darlingDennisonFn_ne_zero (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) : darlingDennisonFn m a c Q ≠ 0 := by
  have hPos := reciprocalInertia_det_pos m a c hCOM hTrans hOrtho hEckart hSpan hIePos Q hN
  simp only [darlingDennisonFn, ne_eq, Complex.ofReal_eq_zero]
  exact (Real.rpow_pos_of_pos hPos _).ne'

/-- `s⁻¹ ∂_l s = v_l`. -/
theorem logDeriv_darlingDennisonFn (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (Q : κ → ℝ) (l : κ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    ((darlingDennisonFn m a c)⁻¹ * modeDeriv l (darlingDennisonFn m a c)) Q =
      (logWeightDeriv m a c l Q : ℂ) := by
  have hD := (hasDerivAt_darlingDennison m a c hCOM hTrans hOrtho hEckart hSpan hIePos Q l
    hN).ofReal_comp
  have hne := darlingDennisonFn_ne_zero m a c hCOM hTrans hOrtho hEckart hSpan hIePos Q hN
  simp only [Pi.mul_apply, Pi.inv_apply, modeDeriv]
  rw [show (fun t : ℝ => darlingDennisonFn m a c (Q + t • Pi.single l 1)) = fun t : ℝ =>
    ((((effectiveInertia m a c (Q + t • Pi.single l 1))⁻¹).det ^ (1 / 4 : ℝ) : ℝ) : ℂ) from rfl,
    hD.deriv]
  simp only [darlingDennisonFn] at hne ⊢
  push_cast
  field_simp

/-- `s⁻¹ D_i s = w_i = Σ_l y_il v_l`. -/
theorem coriolisLogDeriv_eq (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (Q : κ → ℝ) (i : Fin 3)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    ((darlingDennisonFn m a c)⁻¹ * coriolisDerivation (zetaComplex m c) modeCoord modeDeriv i
      (darlingDennisonFn m a c)) Q =
      ((∑ l, coriolisWeight m c i l Q * logWeightDeriv m a c l Q : ℝ) : ℂ) := by
  have hL := fun l => logDeriv_darlingDennisonFn m a c hCOM hTrans hOrtho hEckart hSpan hIePos
    Q l hN
  simp only [Pi.mul_apply, Pi.inv_apply] at hL
  simp only [coriolisDerivation, Pi.mul_apply, Pi.inv_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, modeCoord, zetaComplex, coriolisWeight, Finset.mul_sum, Finset.sum_mul]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [← hL l]
  ring

end Model

/-! ### Final substitution -/

section Substitution

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- `w_i = Σ_l y_il v_l = −½ ((I_e⁻¹ I'')ᵀ ω(K))_i` with `K = I''⁻¹`. -/
theorem coriolisLogWeight_closed (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) (i : Fin 3) :
    ∑ l, coriolisWeight m c i l Q * logWeightDeriv m a c l Q =
      -(1 / 2 : ℝ) * (((inertiaTensor m a)⁻¹ * watsonHalfInertia m a c Q)ᵀ *ᵥ
        bodyOmega (inertiaTensor m a) (watsonHalfInertia m a c Q)⁻¹) i := by
  have hKX := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN)
  have hXK := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN)
  have hLJ := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hIe)
  rw [← trace_rotDir _ _ _ _ (inertiaTensor_transpose m a) (watsonHalfInertia_inv_transpose m a c Q)
    hKX hXK hLJ i, ← coriolis_modeInertia_sum m a c hCOM hTrans hOrtho hEckart hSpan hIe hM Q i,
    Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [logWeightDeriv, coriolisWeight, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- `Σ_j μ_ij w_j = −½ (K ω(K))_i`. -/
theorem reciprocalInertia_coriolisLogWeight (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIe : (inertiaTensor m a).det ≠ 0) (hM : ∑ α, m α ≠ 0) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) (i : Fin 3) :
    ∑ j, ((watsonHalfInertia m a c Q)⁻¹ * inertiaTensor m a * (watsonHalfInertia m a c Q)⁻¹) i j *
        (∑ l, coriolisWeight m c j l Q * logWeightDeriv m a c l Q) =
      -(1 / 2 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ *ᵥ
        bodyOmega (inertiaTensor m a) (watsonHalfInertia m a c Q)⁻¹) i := by
  have hKX := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN)
  have hJL := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hIe)
  simp only [coriolisLogWeight_closed m a c hCOM hTrans hOrtho hEckart hSpan hIe hM Q hN]
  rw [← sandwich_mulVec _ _ _ _ _ (watsonHalfInertia_transpose m a c Q)
    (inertiaTensor_inv_transpose m a) hKX hJL]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `Σ_j ∂_l(μ_ij w_j) = Ψ_i(−K B_l K)`. -/
theorem modeDeriv_reciprocalInertia_sum (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (hM : ∑ α, m α ≠ 0) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) (i : Fin 3) (l : κ) :
    ∑ b, modeDeriv l (reciprocalInertiaFn m a c i b * ((darlingDennisonFn m a c)⁻¹ *
      coriolisDerivation (zetaComplex m c) modeCoord modeDeriv b (darlingDennisonFn m a c))) Q =
      (omegaVariation (inertiaTensor m a) (watsonHalfInertia m a c Q)⁻¹ i
        (-((watsonHalfInertia m a c Q)⁻¹ * modeInertia m a c l *
          (watsonHalfInertia m a c Q)⁻¹)) : ℂ) := by
  have hIe := hIePos.ne'
  set X := watsonHalfInertia m a c Q with hX
  set J := inertiaTensor m a with hJ
  set B := modeInertia m a c l with hB
  have hKt := hasDerivAt_inv_line X B hN
  have hEv := watsonHalfInertia_det_eventually m a c Q l hN
  let H : Fin 3 → (κ → ℝ) → ℝ := fun b Q' =>
    ((watsonHalfInertia m a c Q')⁻¹ * J * (watsonHalfInertia m a c Q')⁻¹) i b *
      ∑ l', coriolisWeight m c b l' Q' * logWeightDeriv m a c l' Q'
  have hev : ∀ b, (fun t : ℝ => (reciprocalInertiaFn m a c i b * ((darlingDennisonFn m a c)⁻¹ *
      coriolisDerivation (zetaComplex m c) modeCoord modeDeriv b (darlingDennisonFn m a c)))
        (Q + t • Pi.single l 1)) =ᶠ[nhds 0] fun t => ((H b (Q + t • Pi.single l 1) : ℝ) : ℂ) :=
    fun b => by
      filter_upwards [hEv] with t ht
      rw [Pi.mul_apply, coriolisLogDeriv_eq m a c hCOM hTrans hOrtho hEckart hSpan hIePos _ b ht]
      simp only [reciprocalInertiaFn, H]
      rw [reciprocalInertia_eq m a c hCOM hTrans hOrtho hEckart hSpan hIe]
      push_cast
      rfl
  have hdiff : ∀ b, DifferentiableAt ℝ (fun t : ℝ => ((H b (Q + t • Pi.single l 1) : ℝ) : ℂ)) 0 :=
    fun b => by
      have hR : DifferentiableAt ℝ (fun t : ℝ => H b (Q + t • Pi.single l 1)) 0 := by
        simp only [H, watsonHalfInertia_line', ← hX, ← hB]
        refine DifferentiableAt.fun_mul ?_ (DifferentiableAt.fun_sum fun l' _ => ?_)
        · exact (hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hKt (hasDerivAt_matrix_const J))
            hKt i b).differentiableAt
        · refine DifferentiableAt.fun_mul ?_ ?_
          · simp only [coriolisWeight, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            fun_prop
          · simp only [logWeightDeriv, watsonHalfInertia_line', ← hX, ← hB]
            exact ((hasDerivAt_trace_inv_line X B _ hN).const_mul _).differentiableAt
      exact hR.hasDerivAt.ofReal_comp.differentiableAt
  have hG := (hasDerivAt_omega_path J (K := fun t : ℝ => (X + t • B)⁻¹) hKt i).ofReal_comp
  simp only [zero_smul, add_zero] at hG
  calc ∑ b, modeDeriv l (reciprocalInertiaFn m a c i b * ((darlingDennisonFn m a c)⁻¹ *
        coriolisDerivation (zetaComplex m c) modeCoord modeDeriv b (darlingDennisonFn m a c))) Q
      = ∑ b, deriv (fun t : ℝ => ((H b (Q + t • Pi.single l 1) : ℝ) : ℂ)) 0 :=
        Finset.sum_congr rfl fun b _ => (hev b).deriv_eq
    _ = deriv (fun t : ℝ => ∑ b, ((H b (Q + t • Pi.single l 1) : ℝ) : ℂ)) 0 :=
        (deriv_fun_sum fun b _ => hdiff b).symm
    _ = deriv (fun t : ℝ => (((-(1 / 2 : ℝ) * ((X + t • B)⁻¹ *ᵥ bodyOmega J (X + t • B)⁻¹) i) : ℝ)
          : ℂ)) 0 := by
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [hEv] with t ht
        rw [← watsonHalfInertia_line', ← reciprocalInertia_coriolisLogWeight m a c hCOM hTrans
          hOrtho hEckart hSpan hIe hM _ ht]
        simp only [H]
        push_cast
        rfl
    _ = _ := hG.deriv

omit [Fintype ι] in
theorem sum_coriolisDerivation_apply (ζ : Fin 3 → κ → κ → ℂ) (h : Fin 3 → (κ → ℝ) → ℂ)
    (i : Fin 3) (Q : κ → ℝ) :
    ∑ b, coriolisDerivation ζ modeCoord modeDeriv i (h b) Q =
      ∑ l, (∑ k, ζ i k l * (Q k : ℂ)) * ∑ b, modeDeriv l (h b) Q := by
  simp only [coriolisDerivation, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
    modeCoord, Finset.sum_mul, Finset.mul_sum]
  calc ∑ b, ∑ k, ∑ l, ζ i k l * ((Q k : ℂ) * modeDeriv l (h b) Q)
      = ∑ b, ∑ l, ∑ k, ζ i k l * ((Q k : ℂ) * modeDeriv l (h b) Q) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = ∑ l, ∑ b, ∑ k, ζ i k l * ((Q k : ℂ) * modeDeriv l (h b) Q) := Finset.sum_comm
    _ = ∑ l, ∑ b, ∑ k, ζ i k l * (Q k : ℂ) * modeDeriv l (h b) Q :=
        Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun k _ => by ring

/-- `∂_k v_k = ½ tr(K B_k K B_k)`, so `v_k² − ∂_k v_k` is explicit. -/
theorem vibrational_term_eq (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) (k : κ) :
    ((darlingDennisonFn m a c)⁻¹ * modeDeriv k (darlingDennisonFn m a c)) Q ^ 2 -
        modeDeriv k ((darlingDennisonFn m a c)⁻¹ * modeDeriv k (darlingDennisonFn m a c)) Q =
      (((-(1 / 2 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ * modeInertia m a c k).trace) ^ 2 -
        (1 / 2) * ((watsonHalfInertia m a c Q)⁻¹ * modeInertia m a c k *
          (watsonHalfInertia m a c Q)⁻¹ * modeInertia m a c k).trace : ℝ) : ℂ) := by
  have hEv := watsonHalfInertia_det_eventually m a c Q k hN
  have hd : modeDeriv k ((darlingDennisonFn m a c)⁻¹ * modeDeriv k (darlingDennisonFn m a c)) Q =
      ((1 / 2 : ℝ) * ((watsonHalfInertia m a c Q)⁻¹ * modeInertia m a c k *
          (watsonHalfInertia m a c Q)⁻¹ * modeInertia m a c k).trace : ℝ) := by
    have hT := ((hasDerivAt_trace_inv_line (watsonHalfInertia m a c Q) (modeInertia m a c k)
      (modeInertia m a c k) hN).const_mul (-(1 / 2 : ℝ))).ofReal_comp
    rw [modeDeriv]
    rw [Filter.EventuallyEq.deriv_eq (f := fun t : ℝ => ((-(1 / 2 : ℝ) *
      ((watsonHalfInertia m a c Q + t • modeInertia m a c k)⁻¹ * modeInertia m a c k).trace : ℝ)
        : ℂ)), hT.deriv]
    · push_cast; ring
    · filter_upwards [hEv] with t ht
      rw [logDeriv_darlingDennisonFn m a c hCOM hTrans hOrtho hEckart hSpan hIePos _ k ht,
        logWeightDeriv, watsonHalfInertia_line']
  rw [hd, logDeriv_darlingDennisonFn m a c hCOM hTrans hOrtho hEckart hSpan hIePos Q k hN,
    logWeightDeriv]
  push_cast
  ring

/-- **Watson's pseudopotential.** In the concrete model (complex functions of the normal
coordinates, `∂_k` the directional derivative, `μ = I'⁻¹`, `s = (det μ)^{1/4}`), the scalar left by
the Darling–Dennison ordering is `U = −(ħ²/8) Σ_a μ_aa` at every configuration with
`det I'' ≠ 0`. -/
theorem watson_pseudopotential (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (hM : ∑ α, m α ≠ 0) (ħ : ℝ) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    orderingPotential ħ (zetaComplex m c) modeCoord modeDeriv (reciprocalInertiaFn m a c)
        (darlingDennisonFn m a c) (darlingDennisonFn m a c)⁻¹ Q =
      -((ħ : ℂ) ^ 2 / 8) * ∑ i, reciprocalInertiaFn m a c i i Q := by
  have hIe := hIePos.ne'
  have hKX := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN)
  have hXK := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hN)
  have hLJ := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hIe)
  have hJL := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hIe)
  have hP := watson_pseudopotential_pointwise (secondMoment m a) (inertiaTensor m a)
    (watsonHalfInertia m a c Q)⁻¹ (inertiaTensor m a)⁻¹ (watsonHalfInertia m a c Q)
    (modeInertia m a c) (fun i l => coriolisWeight m c i l Q) (inertiaTensor_eq_secondMoment m a)
    (secondMoment_transpose m a) (watsonHalfInertia_inv_transpose m a c Q)
    (watsonHalfInertia_transpose m a c Q) (inertiaTensor_inv_transpose m a) hKX hXK hLJ hJL hIe
    (fun i => coriolis_modeInertia_sum m a c hCOM hTrans hOrtho hEckart hSpan hIe hM Q i)
    (modeInertia_sum_rule m a c hCOM hTrans hOrtho hEckart hSpan hIe hM)
  have h1 : ∀ i j, reciprocalInertiaFn m a c i j Q = (((watsonHalfInertia m a c Q)⁻¹ *
      inertiaTensor m a * (watsonHalfInertia m a c Q)⁻¹) i j : ℂ) := fun i j => by
    rw [reciprocalInertiaFn, reciprocalInertia_eq m a c hCOM hTrans hOrtho hEckart hSpan hIe]
  have h2 := fun i => coriolisLogDeriv_eq m a c hCOM hTrans hOrtho hEckart hSpan hIePos Q i hN
  have h3 : ∀ i, ∑ b, coriolisDerivation (zetaComplex m c) modeCoord modeDeriv i
      (reciprocalInertiaFn m a c i b * ((darlingDennisonFn m a c)⁻¹ *
        coriolisDerivation (zetaComplex m c) modeCoord modeDeriv b (darlingDennisonFn m a c))) Q =
      ((∑ l, coriolisWeight m c i l Q * omegaVariation (inertiaTensor m a)
        (watsonHalfInertia m a c Q)⁻¹ i (-((watsonHalfInertia m a c Q)⁻¹ * modeInertia m a c l *
          (watsonHalfInertia m a c Q)⁻¹)) : ℝ) : ℂ) := fun i => by
    rw [sum_coriolisDerivation_apply]
    simp only [modeDeriv_reciprocalInertia_sum m a c hCOM hTrans hOrtho hEckart hSpan hIePos hM
      Q hN i, zetaComplex, coriolisWeight]
    push_cast
    rfl
  have h4 := fun k => vibrational_term_eq m a c hCOM hTrans hOrtho hEckart hSpan hIePos Q hN k
  simp only [Pi.mul_apply, Pi.inv_apply] at h2 h4
  simp only [orderingPotential, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, smul_eq_mul]
  simp only [h1, h2, h3, h4, logWeightDeriv]
  have htr : ∑ i, ((((watsonHalfInertia m a c Q)⁻¹ * inertiaTensor m a *
      (watsonHalfInertia m a c Q)⁻¹) i i : ℝ) : ℂ) = ((((watsonHalfInertia m a c Q)⁻¹ *
        inertiaTensor m a * (watsonHalfInertia m a c Q)⁻¹).trace : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag]
    push_cast
    rfl
  rw [htr]
  have hC := congrArg (fun r : ℝ => (r : ℂ)) hP
  push_cast at hC ⊢
  linear_combination ((ħ : ℂ) ^ 2 / 2) * hC

/-- The pseudopotential identity holds on a neighbourhood of the reference geometry. -/
theorem watson_pseudopotential_eventually (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (hM : ∑ α, m α ≠ 0) (ħ : ℝ) :
    ∀ᶠ Q in nhds (0 : κ → ℝ),
      orderingPotential ħ (zetaComplex m c) modeCoord modeDeriv (reciprocalInertiaFn m a c)
          (darlingDennisonFn m a c) (darlingDennisonFn m a c)⁻¹ Q =
        -((ħ : ℂ) ^ 2 / 8) * ∑ i, reciprocalInertiaFn m a c i i Q := by
  have hCont : Continuous fun Q : κ → ℝ => (watsonHalfInertia m a c Q).det := by
    refine Continuous.matrix_det ?_
    unfold watsonHalfInertia inertiaFirstOrder bodyVelocity
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
      vecMulVec, Matrix.of_apply, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.one_apply]
    fun_prop
  have hZero : (watsonHalfInertia m a c 0).det ≠ 0 := by
    have hX0 : watsonHalfInertia m a c 0 = inertiaTensor m a := by
      simp [watsonHalfInertia, inertiaFirstOrder, bodyVelocity]
    rw [hX0]; exact hIePos.ne'
  filter_upwards [hCont.continuousAt.eventually_ne hZero] with Q hQ
  exact watson_pseudopotential m a c hCOM hTrans hOrtho hEckart hSpan hIePos hM ħ Q hQ

end Substitution

end Coelestis.VibrationRotation
