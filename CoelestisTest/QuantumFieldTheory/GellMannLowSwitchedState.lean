import Coelestis.QuantumFieldTheory.GellMannLowSwitchedState

/-! Tests for QF-31: the incoming adiabatically switched state. -/

set_option autoImplicit false

open Filter Set
open scoped Topology
open CoelestisShared.GellMannLowFreeEvolution

namespace Coelestis.QuantumFieldTheory

/-- On `E = ℂ`, the free evolution of the scalar Hamiltonian `H₀ = E₀` is the phase
`exp (i E₀ t)`. -/
private theorem freeEvolution_scalar (E₀ t : ℝ) :
    freeEvolution (algebraMap ℂ (ℂ →L[ℂ] ℂ) (E₀ : ℂ)) t =
      algebraMap ℂ (ℂ →L[ℂ] ℂ) (Complex.exp ((t : ℂ) * ((E₀ : ℂ) * Complex.I))) := by
  have h : t • (Complex.I • algebraMap ℂ (ℂ →L[ℂ] ℂ) (E₀ : ℂ)) =
      algebraMap ℂ (ℂ →L[ℂ] ℂ) ((t : ℂ) * ((E₀ : ℂ) * Complex.I)) := by
    apply ContinuousLinearMap.ext_ring
    simp [Algebra.algebraMap_eq_smul_one]
    ring_nf
    simp
  unfold freeEvolution
  rw [h, ← NormedSpace.algebraMap_exp_comm, Complex.exp_eq_exp_ℂ]

/-- Known answer: for the scalar Hamiltonian `H₀ = E₀` the reference frame
`exp (i (H₀ - E₀) t)` is the identity. -/
private theorem referenceFrame_scalar (E₀ t : ℝ) :
    referenceFrame (algebraMap ℂ (ℂ →L[ℂ] ℂ) (E₀ : ℂ)) E₀ t = 1 := by
  rw [referenceFrame, freeEvolution_scalar, Algebra.algebraMap_eq_smul_one, smul_smul,
    ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_smul]

/-- Witness (`W = 0`): with `H₀ Φ₀ = E₀ Φ₀` on `E = ℂ`, the constant `Φ₀ = 1` is the incoming
switched state, i.e. the Schrödinger state is `exp (-i E₀ t) Φ₀`. -/
private theorem const_isIncomingSwitchedState (E₀ ε : ℝ) :
    IsIncomingSwitchedState (algebraMap ℂ (ℂ →L[ℂ] ℂ) (E₀ : ℂ)) 0 E₀ 1 ε (fun _ => 1) := by
  refine ⟨differentiable_const _, fun t => ?_, ?_⟩
  · simp [Algebra.algebraMap_eq_smul_one]
  · simp only [referenceFrame_scalar, one_apply_eq_self]
    exact tendsto_const_nhds

/-- Known answer by uniqueness: for `W = 0` every incoming state is the constant `Φ₀`. -/
example (E₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (ψ : ℝ → ℂ)
    (hψ : IsIncomingSwitchedState (algebraMap ℂ (ℂ →L[ℂ] ℂ) (E₀ : ℂ)) 0 E₀ 1 ε ψ) (t : ℝ) :
    ψ t = 1 := by
  have hSA : IsSelfAdjoint (algebraMap ℂ (ℂ →L[ℂ] ℂ) (E₀ : ℂ)) :=
    (show IsSelfAdjoint (E₀ : ℂ) from Complex.conj_ofReal E₀).algebraMap (ℂ →L[ℂ] ℂ)
  exact congrFun (incomingSwitchedState_unique _ 0 hSA 1 E₀ hε hψ
    (const_isIncomingSwitchedState E₀ ε)) t

/-- Witness with a nonzero interaction: on `E = ℂ` with `H₀ = 0`, `W = 1`, `E₀ = 0`, the
incoming state is `exp (-i exp (ε t) / ε)`, the summed Dyson series. -/
private theorem scalar_isIncomingSwitchedState {ε : ℝ} (hε : 0 < ε) :
    IsIncomingSwitchedState (0 : ℂ →L[ℂ] ℂ) 1 0 1 ε
      (fun t => Complex.exp (-Complex.I * ((Real.exp (ε * t) / ε : ℝ) : ℂ))) := by
  have hd : ∀ t, HasDerivAt
      (fun t : ℝ => Complex.exp (-Complex.I * ((Real.exp (ε * t) / ε : ℝ) : ℂ)))
      (Complex.exp (-Complex.I * ((Real.exp (ε * t) / ε : ℝ) : ℂ)) *
        (-Complex.I * ((Real.exp (ε * t) : ℝ) : ℂ))) t := by
    intro t
    have hr : HasDerivAt (fun t : ℝ => Real.exp (ε * t) / ε) (Real.exp (ε * t)) t := by
      have := (((hasDerivAt_id t).const_mul ε).exp).div_const ε
      simp only [id_eq] at this
      convert this using 1
      field_simp
    exact ((hr.ofReal_comp).const_mul (-Complex.I)).cexp
  refine ⟨fun t => (hd t).differentiableAt, fun t => ?_, ?_⟩
  · rw [(hd t).deriv]
    simp only [_root_.zero_apply, one_apply_eq_self, zero_add,
      Complex.ofReal_zero, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  · have hR : ∀ t, referenceFrame (0 : ℂ →L[ℂ] ℂ) 0 t = 1 := fun t => by
      simp [referenceFrame, freeEvolution]
    simp only [hR, one_apply_eq_self]
    have h0 : Tendsto (fun t => Real.exp (ε * t) / ε) atBot (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)).div_const ε
    have := ((Complex.continuous_ofReal.tendsto 0).comp h0).const_mul (-Complex.I)
    simpa [Function.comp_def] using (Complex.continuous_exp.tendsto _).comp this

/-- Known answer: the constructed incoming state for `H₀ = 0`, `W = 1`, `E₀ = 0` is
`exp (-i exp (ε t) / ε)`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : ℝ → ℂ, IsIncomingSwitchedState (0 : ℂ →L[ℂ] ℂ) 1 0 1 ε ψ ∧
      ψ = fun t => Complex.exp (-Complex.I * ((Real.exp (ε * t) / ε : ℝ) : ℂ)) := by
  obtain ⟨ψ, hψ, -⟩ := incomingSwitchedState_exists (E := ℂ) 0 1 (by simp) 1 0 hε
  exact ⟨ψ, hψ, incomingSwitchedState_unique 0 1 (by simp) 1 0 hε hψ
    (scalar_isIncomingSwitchedState hε)⟩

/-- `globalIncomingPropagator_exists` in the scalar algebra `ℝ` with generator `A t = exp t`
(`ε = 1`, `M = 1`): every hypothesis is discharged. -/
example : ∃ Uin : ℝ → ℝ, (∀ t, HasDerivAt Uin (Real.exp t * Uin t) t) ∧
    ∀ t, ‖Uin t - 1‖ ≤ Real.exp (1 / 1 * Real.exp (1 * t)) - 1 :=
  globalIncomingPropagator_exists (fun t => Real.exp t) Real.continuous_exp one_pos zero_le_one
    (fun t => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t), one_mul, one_mul])

/-- Known answer: the scalar incoming propagator is `exp (exp t)`; it solves `U' = exp t · U`
and saturates the Dyson-series bound. -/
example (t : ℝ) : HasDerivAt (fun s => Real.exp (Real.exp s))
      (Real.exp t * Real.exp (Real.exp t)) t ∧
    ‖Real.exp (Real.exp t) - 1‖ = Real.exp (1 / 1 * Real.exp (1 * t)) - 1 := by
  refine ⟨(Real.hasDerivAt_exp t).exp.congr_deriv (mul_comm _ _), ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (Real.exp_pos t))),
    one_mul, div_one, one_mul]

/-- Uniqueness at concrete data `E₀ = 2`, `ε = 1`: the constant state is the only incoming one. -/
example (ψ : ℝ → ℂ)
    (hψ : IsIncomingSwitchedState (algebraMap ℂ (ℂ →L[ℂ] ℂ) ((2 : ℝ) : ℂ)) 0 2 1 1 ψ) :
    ψ = fun _ => 1 :=
  incomingSwitchedState_unique _ 0
    ((show IsSelfAdjoint ((2 : ℝ) : ℂ) from Complex.conj_ofReal 2).algebraMap (ℂ →L[ℂ] ℂ))
    1 2 one_pos hψ (const_isIncomingSwitchedState 2 1)

end Coelestis.QuantumFieldTheory
