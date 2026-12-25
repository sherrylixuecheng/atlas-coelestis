import CoelestisStatements.VibrationRotation.WatsonPseudopotentialAlgebra
import CoelestisStatements.VibrationRotation.WatsonQuantumOrdering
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

Catalogue id: VR-13. Written by Claude Opus 5.5 medium. Statements; proofs in
`Coelestis/VibrationRotation/WatsonPseudopotential.lean`.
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
  sorry

theorem hasDerivAt_matrix_trace {A : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {A' : Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ p q, HasDerivAt (fun t => A t p q) (A' p q) 0) :
    HasDerivAt (fun t => (A t).trace) A'.trace 0 := by
  sorry

theorem hasDerivAt_matrix_const (M : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) :
    HasDerivAt (fun _ : ℝ => M p q) ((0 : Matrix (Fin 3) (Fin 3) ℝ) p q) 0 := by
  sorry

theorem hasDerivAt_matrix_line (N B : Matrix (Fin 3) (Fin 3) ℝ) (p q : Fin 3) :
    HasDerivAt (fun t : ℝ => (N + t • B) p q) (B p q) 0 := by
  sorry

theorem differentiableAt_inv_line (N B : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det ≠ 0)
    (p q : Fin 3) : DifferentiableAt ℝ (fun t : ℝ => (N + t • B)⁻¹ p q) 0 := by
  sorry

/-- `d/dt (N + t B)⁻¹ = −N⁻¹ B N⁻¹` at `t = 0`, entrywise. -/
theorem hasDerivAt_inv_line (N B : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det ≠ 0) (p q : Fin 3) :
    HasDerivAt (fun t : ℝ => (N + t • B)⁻¹ p q) ((-(N⁻¹ * B * N⁻¹)) p q) 0 := by
  sorry

theorem hasDerivAt_bodyOmega_path (J : Matrix (Fin 3) (Fin 3) ℝ) {K : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {K' : Matrix (Fin 3) (Fin 3) ℝ} (hK : ∀ p q, HasDerivAt (fun t => K t p q) (K' p q) 0)
    (r : Fin 3) : HasDerivAt (fun t => bodyOmega J (K t) r) (bodyOmega J K' r) 0 := by
  sorry

theorem hasDerivAt_omega_path (J : Matrix (Fin 3) (Fin 3) ℝ) {K : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {K' : Matrix (Fin 3) (Fin 3) ℝ} (hK : ∀ p q, HasDerivAt (fun t => K t p q) (K' p q) 0)
    (i : Fin 3) :
    HasDerivAt (fun t => -(1 / 2 : ℝ) * (K t *ᵥ bodyOmega J (K t)) i)
      (omegaVariation J (K 0) i K') 0 := by
  sorry

theorem hasDerivAt_trace_inv_line (N B C : Matrix (Fin 3) (Fin 3) ℝ) (hN : N.det ≠ 0) :
    HasDerivAt (fun t : ℝ => ((N + t • B)⁻¹ * C).trace) (-(N⁻¹ * B * N⁻¹ * C).trace) 0 := by
  sorry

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
      watsonHalfInertia m a c Q + t • modeInertia m a c l := by
  sorry

theorem watsonHalfInertia_det_eventually (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) (l : κ) (hN : (watsonHalfInertia m a c Q).det ≠ 0) :
    ∀ᶠ t in nhds (0 : ℝ), (watsonHalfInertia m a c (Q + t • Pi.single l 1)).det ≠ 0 := by
  sorry

theorem inertiaField_symm (a : ι → Fin 3 → ℝ) (i j : Fin 3) :
    inertiaField a j i = inertiaField a i j := by
  sorry

theorem watsonHalfInertia_transpose (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (Q : κ → ℝ) : (watsonHalfInertia m a c Q)ᵀ = watsonHalfInertia m a c Q := by
  sorry

theorem watsonHalfInertia_inv_transpose (m : ι → ℝ) (a : ι → Fin 3 → ℝ)
    (c : ι → κ → Fin 3 → ℝ) (Q : κ → ℝ) :
    ((watsonHalfInertia m a c Q)⁻¹)ᵀ = (watsonHalfInertia m a c Q)⁻¹ := by
  sorry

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
  sorry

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
  sorry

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
  sorry

theorem darlingDennisonFn_ne_zero (m : ι → ℝ) (a : ι → Fin 3 → ℝ) (c : ι → κ → Fin 3 → ℝ)
    (hCOM : ∑ α, m α • a α = 0)
    (hTrans : ∀ k, ∑ α, m α • c α k = 0)
    (hOrtho : ∀ k l, ∑ α, m α * (c α k ⬝ᵥ c α l) = if k = l then 1 else 0)
    (hEckart : ∀ k, ∑ α, m α • (a α ⨯₃ c α k) = 0)
    (hSpan : ∀ x : ι → Fin 3 → ℝ, ∃ t θ : Fin 3 → ℝ, ∃ z : κ → ℝ,
      ∀ α, x α = t + θ ⨯₃ a α + bodyVelocity c z α)
    (hIePos : 0 < (inertiaTensor m a).det) (Q : κ → ℝ)
    (hN : (watsonHalfInertia m a c Q).det ≠ 0) : darlingDennisonFn m a c Q ≠ 0 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

omit [Fintype ι] in
theorem sum_coriolisDerivation_apply (ζ : Fin 3 → κ → κ → ℂ) (h : Fin 3 → (κ → ℝ) → ℂ)
    (i : Fin 3) (Q : κ → ℝ) :
    ∑ b, coriolisDerivation ζ modeCoord modeDeriv i (h b) Q =
      ∑ l, (∑ k, ζ i k l * (Q k : ℂ)) * ∑ b, modeDeriv l (h b) Q := by
  sorry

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
  sorry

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
  sorry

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
  sorry

end Substitution

end Coelestis.VibrationRotation
