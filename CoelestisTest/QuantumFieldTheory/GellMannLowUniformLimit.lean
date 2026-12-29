import Coelestis.QuantumFieldTheory.GellMannLowUniformLimit

/-! Tests for QF-31.1 (an existing uniform adiabatic limit is an eigenvector). The explicit
witnesses repeat those of `CoelestisTest/QuantumFieldTheory/GellMannLowIncomingPropagatorEndpoint`. -/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace
open CoelestisShared.GellMannLowFreeEvolution

namespace Coelestis.QuantumFieldTheory

/-- The free Hamiltonian `H₀ = 2` on `ℂ`. -/
private noncomputable def endpointTestH₀ : ℂ →L[ℂ] ℂ := (2 : ℂ) • ContinuousLinearMap.id ℂ ℂ

private theorem endpointTestH₀_selfAdjoint : IsSelfAdjoint endpointTestH₀ := by
  rw [endpointTestH₀, ← ContinuousLinearMap.one_def]
  exact (IsSelfAdjoint.ofNat 2).smul (IsSelfAdjoint.one _)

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

/-- Non-vacuity with `V = 1 ≠ 0` at coupling `g₀ = 2` on `[2, 3]`: all hypotheses hold with
the explicit phase propagator, the overlap `exp (-i g / ε)` never vanishes, and the normalized
state is the constant `1`, so it converges uniformly. Known answer: the theorem returns the
eigenvector `1` of `H₀ + 2 V = 4` with energy `⟪Φ₀, (H₀ + 2 V) ψ⟫ = 4`, although the overlap
phase `g / ε` diverges as `ε → 0`. -/
example : (endpointTestH₀ + ((2 : ℝ) : ℂ) • 1) (1 : ℂ) =
      ⟪(1 : ℂ), (endpointTestH₀ + ((2 : ℝ) : ℂ) • 1) 1⟫_ℂ • (1 : ℂ) ∧
    ⟪(1 : ℂ), (endpointTestH₀ + ((2 : ℝ) : ℂ) • 1) 1⟫_ℂ = 4 := by
  have hfun : (fun ε g => (⟪(1 : ℂ), endpointTestS ε g 1⟫_ℂ)⁻¹ • endpointTestS ε g 1) =
      fun _ _ => (1 : ℂ) := by
    funext ε g
    exact endpointTest_normalized ε g
  have hMain := gellMannLow_eigenvector_of_uniform_limit (E := ℂ) endpointTestH₀ 1
    endpointTestH₀_selfAdjoint 1 2 (by simp [endpointTestH₀]) endpointTestU
    (fun ε hε g _ t₀ _ => endpointTest_propagator hε g t₀)
    endpointTestS (fun ε hε g _ => endpointTest_incoming hε g)
    (g₀ := 2) (δ := 1) two_pos one_pos (fun _ => 1)
    (Eventually.of_forall fun ε g _ => by simp [endpointTestS, Complex.exp_ne_zero])
    (by
      rw [hfun]
      exact Metric.tendstoUniformlyOn_iff.2 fun θ hθ =>
        Eventually.of_forall fun _ _ _ => by simpa using hθ)
  refine ⟨hMain.2.2, ?_⟩
  norm_num [endpointTestH₀]

end Coelestis.QuantumFieldTheory
