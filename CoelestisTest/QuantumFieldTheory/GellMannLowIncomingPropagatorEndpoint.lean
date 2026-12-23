import Coelestis.QuantumFieldTheory.GellMannLowIncomingPropagatorEndpoint

/-! Tests for QF-31 (incoming propagator meets the QF-85 endpoint theorem). -/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace
open CoelestisShared.GellMannLowFreeEvolution

namespace Coelestis.QuantumFieldTheory

/-- With `V = 0` the switched generator vanishes, so the constant `1` is the switched
propagator from every `t₀`, for any free Hamiltonian. -/
private theorem endpointTest_trivialPropagator (H₀ : ℂ →L[ℂ] ℂ) (ε g t₀ : ℝ) :
    IsForwardPropagator (switchedGenerator H₀ 0 ε g) t₀ 0 (fun _ => 1) := by
  refine ⟨rfl, fun t _ => ?_⟩
  simpa [switchedGenerator, interactionPicture] using
    hasDerivWithinAt_const t (Icc t₀ 0) (1 : ℂ →L[ℂ] ℂ)

/-- The free Hamiltonian `H₀ = 2` on `ℂ`. -/
private noncomputable def endpointTestH₀ : ℂ →L[ℂ] ℂ := (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ

private theorem endpointTestH₀_selfAdjoint : IsSelfAdjoint endpointTestH₀ := by
  rw [endpointTestH₀, ← ContinuousLinearMap.one_def]
  exact (IsSelfAdjoint.ofNat 2).smul (IsSelfAdjoint.one _)

/-- Non-vacuity and known answer on `E = ℂ` with `H₀ = 2`, `V = 0`, `Φ₀ = 1`, `E₀ = 2`.
Every hypothesis holds with the trivial propagator `U = 1`, incoming state `S = 1` and
`ψ = 1`; the theorem then returns the free eigenvector `1` with energy
`⟪Φ₀, (H₀ + V) ψ⟫ = 2`. -/
example : ⟪(1 : ℂ), (1 : ℂ)⟫_ℂ = 1 ∧ (1 : ℂ) ≠ 0 ∧
    ⟪(1 : ℂ), (endpointTestH₀ + 0) 1⟫_ℂ = 2 := by
  have hMain := gellMannLow_incoming_endpoint_eigenvector (E := ℂ) endpointTestH₀ 0
    endpointTestH₀_selfAdjoint 1 2 (by simp [endpointTestH₀]) (fun _ _ _ _ => 1)
    (fun ε _ g _ t₀ _ => endpointTest_trivialPropagator endpointTestH₀ ε g t₀)
    (fun _ _ => 1) (fun _ _ _ _ => tendsto_const_nhds) 1
    (Eventually.of_forall fun _ => by simp) (by simp)
    (by simp)
  exact ⟨hMain.1, hMain.2.1, by simp [endpointTestH₀]⟩

/-! Nondegenerate witness with a nonzero perturbation: `H₀ = 2`, `V = 1` on `E = ℂ`. Then
`V_I(t) = 1`, and the switched propagator is the phase
`U(t, t₀) = exp(-i g (e^{ε t} - e^{ε t₀}) / ε)`. The incoming overlap `exp(-i g / ε)` has a
phase that diverges as `ε → 0`, while the normalized state stays `1`. -/

/-- Accumulated switched phase `g ∫_{t₀}^{t} e^{ε s} ds` for `t ≤ 0`. -/
private noncomputable def endpointTestPhase (ε g t t₀ : ℝ) : ℝ :=
  g * (Real.exp (ε * t) - Real.exp (ε * t₀)) / ε

private noncomputable def endpointTestU (ε g t t₀ : ℝ) : ℂ →L[ℂ] ℂ :=
  Complex.exp (-(Complex.I * (endpointTestPhase ε g t t₀ : ℂ))) • 1

private noncomputable def endpointTestS (ε g : ℝ) : ℂ →L[ℂ] ℂ :=
  Complex.exp (-(Complex.I * ((g / ε : ℝ) : ℂ))) • 1

private theorem endpointTest_propagator {ε : ℝ} (hε : 0 < ε) (g t₀ : ℝ) :
    IsForwardPropagator (switchedGenerator endpointTestH₀ 1 ε g) t₀ 0
      (fun t => endpointTestU ε g t t₀) := by
  have hε0 : ε ≠ 0 := hε.ne'
  refine ⟨by simp [endpointTestU, endpointTestPhase], fun t ht => ?_⟩
  have hφ : HasDerivAt (fun s => endpointTestPhase ε g s t₀) (g * Real.exp (ε * t)) t := by
    refine (((((hasDerivAt_id' t).const_mul ε).exp).sub_const
      (Real.exp (ε * t₀))).const_mul g |>.div_const ε).congr_deriv ?_
    rw [mul_one, mul_div_assoc, mul_div_cancel_right₀ _ hε0]
  have hU := ((hφ.ofReal_comp.const_mul Complex.I).neg.cexp).smul_const (1 : ℂ →L[ℂ] ℂ)
  refine hU.hasDerivWithinAt.congr_deriv ?_
  have he : Real.exp (-(ε * |t|)) = Real.exp (ε * t) := by
    rw [abs_of_nonpos ht.2, mul_neg, neg_neg]
  beta_reduce
  rw [switchedGenerator, interactionPicture, mul_one, freeEvolution_mul_neg, endpointTestU,
    smul_mul_smul_comm, one_mul, he]
  congr 1
  simp only [Pi.neg_apply]
  ring

private theorem endpointTest_incoming {ε : ℝ} (hε : 0 < ε) (g : ℝ) :
    Tendsto (fun t₀ => endpointTestU ε g 0 t₀) atBot (𝓝 (endpointTestS ε g)) := by
  have hexp : Tendsto (fun t₀ : ℝ => Real.exp (ε * t₀)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)
  have hphase := ((tendsto_const_nhds (x := Real.exp (ε * 0))).sub hexp).const_mul g
    |>.div_const ε
  have hlim : g * (Real.exp (ε * 0) - 0) / ε = g / ε := by simp
  rw [hlim] at hphase
  have hc : Continuous fun x : ℝ =>
      Complex.exp (-(Complex.I * (x : ℂ))) • (1 : ℂ →L[ℂ] ℂ) := by fun_prop
  exact (hc.tendsto (g / ε)).comp hphase

private theorem endpointTest_normalized (ε g : ℝ) :
    (⟪(1 : ℂ), endpointTestS ε g 1⟫_ℂ)⁻¹ • endpointTestS ε g 1 = 1 := by
  simp [endpointTestS, Complex.exp_ne_zero]

/-- Witness with `V = 1 ≠ 0`: all hypotheses hold with the explicit phase propagator, and the
theorem returns the eigenvector `1` of `H₀ + V = 3` with energy `⟪Φ₀, (H₀ + V) ψ⟫ = 3`. -/
example : (endpointTestH₀ + 1) (1 : ℂ) = ⟪(1 : ℂ), (endpointTestH₀ + 1) 1⟫_ℂ • (1 : ℂ) ∧
    ⟪(1 : ℂ), (endpointTestH₀ + 1) 1⟫_ℂ = 3 := by
  have hMain := gellMannLow_incoming_endpoint_eigenvector (E := ℂ) endpointTestH₀ 1
    endpointTestH₀_selfAdjoint 1 2 (by simp [endpointTestH₀]) endpointTestU
    (fun ε hε g _ t₀ _ => endpointTest_propagator hε g t₀)
    endpointTestS (fun ε hε g _ => endpointTest_incoming hε g) 1
    (Eventually.of_forall fun ε => by simp [endpointTestS, Complex.exp_ne_zero])
    (by simp_rw [endpointTest_normalized]; exact tendsto_const_nhds)
    (by simp_rw [endpointTest_normalized, deriv_const, smul_zero]; exact tendsto_const_nhds)
  refine ⟨hMain.2.2, ?_⟩
  norm_num [endpointTestH₀]

end Coelestis.QuantumFieldTheory
