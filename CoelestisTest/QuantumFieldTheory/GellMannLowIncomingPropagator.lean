import Coelestis.QuantumFieldTheory.GellMannLowIncomingPropagator

/-! Tests for QF-91: incoming switched propagator and the Gell-Mann–Low identity. -/

set_option autoImplicit false

open Filter Set
open scoped Topology
open CoelestisShared.GellMannLowFreeEvolution

namespace Coelestis.QuantumFieldTheory

/-- Known answer: with no free Hamiltonian the interaction picture is the bare interaction. -/
example (V : ℂ →L[ℂ] ℂ) (t : ℝ) : interactionPicture 0 V t = V := by
  simp [interactionPicture, freeEvolution]

/-- Known answer: at zero coupling the switched generator vanishes. -/
example (H₀ V : ℂ →L[ℂ] ℂ) (ε t : ℝ) : switchedGenerator H₀ V ε 0 t = 0 := by
  simp [switchedGenerator]

/-- Witness: with `V = 0` the constant `1` is the switched propagator from every `t₀`. -/
private theorem trivial_isForwardPropagator (H₀ : ℂ →L[ℂ] ℂ) (ε g t₀ : ℝ) :
    IsForwardPropagator (switchedGenerator H₀ 0 ε g) t₀ 0 (fun _ => 1) := by
  refine ⟨rfl, fun t _ => ?_⟩
  simpa [switchedGenerator, interactionPicture] using
    hasDerivWithinAt_const t (Icc t₀ 0) (1 : ℂ →L[ℂ] ℂ)

/-- Non-vacuity of the Goal 2 hypotheses on `E = ℂ` with `H₀ = 0`, `V = 0`, `Φ₀ = 1`, `E₀ = 0`.
The incoming state is `S_g = 1`, and the identity forces its `g`-derivative to vanish. -/
example : ∃ S : ℝ → ℂ →L[ℂ] ℂ, S 1 = 1 ∧ ∃ d : ℂ, HasDerivAt (fun g => S g 1) d 1 ∧ d = 0 := by
  obtain ⟨S, hS, hd⟩ := gellMannLow_incoming_identity (E := ℂ) 0 0 (by simp) 1 0 (by simp)
    one_pos (fun _ _ _ => 1) (fun g _ t₀ _ => trivial_isForwardPropagator 0 1 g t₀)
  obtain ⟨d, hdd, hid⟩ := hd 1 one_pos
  have hS1 : S 1 = 1 := tendsto_nhds_unique (hS 1 one_pos) tendsto_const_nhds
  refine ⟨S, hS1, d, hdd, ?_⟩
  simpa [Complex.I_ne_zero] using hid

/-- Goal 1 applied: the incoming limit of the trivial propagator is `1`. -/
example (ε : ℝ) (hε : 0 < ε) : ∃ Uinf : ℝ → ℂ →L[ℂ] ℂ, Uinf 0 = 1 := by
  obtain ⟨Uinf, hlim, -, -⟩ := switchedPropagator_incoming (E := ℂ) 0 0 (by simp) hε 1
    (fun _ _ => 1) (fun t₀ _ => trivial_isForwardPropagator 0 ε 1 t₀)
  exact ⟨Uinf, tendsto_nhds_unique (hlim 0 le_rfl) tendsto_const_nhds⟩

end Coelestis.QuantumFieldTheory
