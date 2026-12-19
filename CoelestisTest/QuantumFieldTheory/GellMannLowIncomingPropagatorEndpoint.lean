import Coelestis.QuantumFieldTheory.GellMannLowIncomingPropagatorEndpoint

/-! Tests for QF-31 (incoming propagator meets the QF-137 endpoint theorem). -/

set_option autoImplicit false

open Filter Set
open scoped Topology InnerProductSpace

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

end Coelestis.QuantumFieldTheory
