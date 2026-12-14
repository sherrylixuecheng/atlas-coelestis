import LeanCondensedMatter.QuantumTheory.LinearResponse.Perturbation.StaticTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# SP-05 · Fermi golden rule (statement)

**Theory (Dirac 1927; Fermi).** A system starts in an eigenstate `|i⟩` of `H₀` and is perturbed
by a constant (time-independent) interaction `V` switched on at `t = 0`. To first order in `V`
the amplitude to find it in another eigenstate `|f⟩` at time `t` is

  `c_f(t) = (1/(iħ)) ∫₀ᵗ V_fi e^{iω s} ds`,   `ω = (E_f − E_i)/ħ`,  `V_fi = ⟨f|V|i⟩`,

so `|c_f(t)|² = |V_fi|² · 4 sin²(ωt/2)/(ħ² ω²)` off resonance and `|V_fi|² t²/ħ²` at resonance.
The kernel `sin²(ωt/2)/ω²` has total weight `πt/2` and concentrates at `ω = 0` as `t → ∞`.
Summed over a continuum of final states with a density of states, the transition probability
grows linearly in time, at the rate

  `Γ = (2π/ħ) |V_fi|² ρ(E_f = E_i)`.

**Setting and conventions.**
* `firstOrderAmplitude ħ V ω t` is `c_f(t)` for a matrix element `V ∈ ℂ` and Bohr angular
  frequency `ω` (SP-05.2, SP-05.3). SP-05.1 shows that it is the actual first Dyson term
  `⟨f| -(i/ħ) ∫₀ᵗ V_I(s) ds |i⟩` of the interaction-picture propagator for a bounded
  self-adjoint `H₀` with eigenvectors `|i⟩`, `|f⟩` (LeanCondensedMatter's `BoundedFreeSystem`,
  on any complete complex inner product space, in particular `ℂⁿ`).
* `ħ > 0` is a parameter. In SP-05.2/SP-05.3 the formulas hold for every real `ħ`
  (Lean's `x/0 = 0` makes both sides vanish at `ħ = 0`).
* SP-05.4 uses Mathlib's `Real.sinc x = sin x / x` (`sinc 0 = 1`). In SP-05.5 the integrand
  at `ω = 0` is `0` in Lean; a single point does not change the integral.
* Rate, frequency form (SP-05.6): the final states are labelled by the Bohr frequency `ω`;
  `ρ(ω)` is the density of final states per unit angular frequency and `V(ω)` the matrix
  element to the final state at `ω`. The rate is `(1/t) ∫ |c(ω,t)|² ρ(ω) dω`, and its long-time
  limit is `2π |V(0)|² ρ(0)/ħ²`.
* Rate, energy form (SP-05.7, the golden rule): the final states are labelled by
  `E = E_f − E_i`; `ρ(E)` is the density of final states per unit energy, `V(E)` the matrix
  element, and the Bohr frequency is `E/ħ`. The limit is `(2π/ħ) |V(0)|² ρ(0)`, i.e. evaluated
  on the energy shell `E_f = E_i`. The two forms differ by `ρ_E(E) = ρ_ω(E/ħ)/ħ`.

**Assumptions, all explicit hypotheses (SP-05.6, SP-05.7).** The weight `|V|² ρ` is integrable
over `ℝ`, `ρ` is non-negative (as a density of states), and `V` and `ρ` are continuous at the
resonance (`0`). No boundedness of `ρ` is needed.

**Not covered here.** The higher Dyson terms and the validity window of first order
(`Γ t ≪ 1` together with `t` long compared with the inverse bandwidth): the limit `t → ∞` is
taken in the first-order expression itself, not in the exact transition probability. Not
covered: harmonic perturbations `V e^{∓iΩt}` (absorption/emission, `δ(E_f − E_i ∓ ħΩ)`),
the derivation of `ρ` from a finite box of states (the continuum is given as a density),
and the exponential decay of the initial state (Weisskopf-Wigner, AM-07).

This file is a statement only: the proofs are `sorry` and it is never part of the default
build. The proofs live in `Coelestis/Spectroscopy/FermiGoldenRule.lean` under the same names.
-/

open MeasureTheory Real Filter
open scoped Topology

namespace Coelestis.Spectroscopy

/-- First-order (Dirac) amplitude `c_f(t) = (1/(iħ)) ∫₀ᵗ V_fi e^{iω s} ds` for a constant matrix
element `V_fi = V` and Bohr frequency `ω = (E_f − E_i)/ħ`. -/
noncomputable def firstOrderAmplitude (hbar : ℝ) (V : ℂ) (ω t : ℝ) : ℂ :=
  (1 / (Complex.I * hbar)) * ∫ s in (0 : ℝ)..t, V * Complex.exp (Complex.I * ((ω * s : ℝ) : ℂ))

/-- **SP-05.1 · The first Dyson term is the first-order amplitude.** For a bounded self-adjoint
`H₀` with eigenvectors `H₀|i⟩ = E_i|i⟩`, `H₀|f⟩ = E_f|f⟩` and a bounded constant perturbation `V`,
the matrix element `⟨f|K_V(t)|i⟩` of the first variation `K_V(t) = -(i/ħ) ∫₀ᵗ V_I(s) ds` of the
interaction-picture propagator equals `c_f(t)` with `V_fi = ⟨f|V|i⟩` and `ω = (E_f − E_i)/ħ`. -/
theorem dysonFirstVariation_eq_firstOrderAmplitude
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (system : QuantumTheory.LinearResponse.BoundedFreeSystem H)
    (initial final : H) (Ei Ef : ℝ)
    (hinitial : system.hamiltonian.1 initial = (Ei : ℂ) • initial)
    (hfinal : system.hamiltonian.1 final = (Ef : ℂ) • final)
    (V : H →L[ℂ] H) (t : ℝ) :
    inner ℂ final
        (QuantumTheory.LinearResponse.timeDependentPropagatorFirstVariation
          (QuantumTheory.LinearResponse.freePropagatorGroup system) system.hbar
          (fun _ => V) t initial) =
      firstOrderAmplitude system.hbar (inner ℂ final (V initial)) ((Ef - Ei) / system.hbar) t := by
  sorry

/-- **SP-05.2 · First-order transition probability off resonance.**
`|c_f(t)|² = |V_fi|² · 4 sin²(ωt/2) / (ħ² ω²)` for `ω ≠ 0`. -/
theorem normSq_firstOrderAmplitude_of_ne (hbar : ℝ) (V : ℂ) {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    ‖firstOrderAmplitude hbar V ω t‖ ^ 2 =
      ‖V‖ ^ 2 * (4 * Real.sin (ω * t / 2) ^ 2) / (hbar ^ 2 * ω ^ 2) := by
  sorry

/-- **SP-05.3 · First-order transition probability at resonance.**
`|c_f(t)|² = |V_fi|² t² / ħ²` for `ω = 0` (the `ω → 0` value of SP-05.2). -/
theorem normSq_firstOrderAmplitude_resonant (hbar : ℝ) (V : ℂ) (t : ℝ) :
    ‖firstOrderAmplitude hbar V 0 t‖ ^ 2 = ‖V‖ ^ 2 * t ^ 2 / hbar ^ 2 := by
  sorry

/-- **SP-05.4 · Integral of sinc squared.** `∫_ℝ (sin x / x)² dx = π`. -/
theorem integral_sinc_sq : ∫ x : ℝ, sinc x ^ 2 = π := by
  sorry

/-- **SP-05.5 · Total weight of the golden-rule kernel.**
`∫_ℝ sin²(ωt/2)/ω² dω = π|t|/2` for every real `t`. -/
theorem integral_sin_sq_div_sq (t : ℝ) :
    ∫ ω : ℝ, Real.sin (ω * t / 2) ^ 2 / ω ^ 2 = π * |t| / 2 := by
  sorry

/-- **SP-05.6 · Golden-rule rate, frequency form.** For final states labelled by the Bohr
 frequency `ω`, with density `ρ(ω)` per unit angular frequency and matrix elements `V(ω)`, such
 that `|V|² ρ` is integrable, `ρ` is non-negative, and `V`, `ρ` are continuous at `0`,
`(1/t) ∫ |c(ω,t)|² ρ(ω) dω → 2π |V(0)|² ρ(0) / ħ²` as `t → ∞`. -/
theorem tendsto_transitionRate_frequency {hbar : ℝ} (hhbar : 0 < hbar)
    (V : ℝ → ℂ) (ρ : ℝ → ℝ)
    (hInt : Integrable (fun ω => ‖V ω‖ ^ 2 * ρ ω))
    (hV : ContinuousAt V 0) (hρ : ContinuousAt ρ 0)
    (hρ_nonneg : ∀ ω, 0 ≤ ρ ω) :
    Tendsto (fun t : ℝ => (1 / t) * ∫ ω : ℝ, ‖firstOrderAmplitude hbar (V ω) ω t‖ ^ 2 * ρ ω)
      atTop (𝓝 (2 * π * ‖V 0‖ ^ 2 * ρ 0 / hbar ^ 2)) := by
  sorry

/-- **SP-05.7 · Fermi golden rule.** For final states labelled by `E = E_f − E_i`, with density
 of states `ρ(E)` per unit energy and matrix elements `V(E)`, such that `|V|² ρ` is integrable,
 `ρ` is non-negative, and `V`, `ρ` are continuous on the energy shell `E = 0`, the first-order transition rate
`(1/t) ∫ |c(E/ħ, t)|² ρ(E) dE` tends to `(2π/ħ) |V(0)|² ρ(0)` as `t → ∞`. -/
theorem fermi_golden_rule {hbar : ℝ} (hhbar : 0 < hbar)
    (V : ℝ → ℂ) (ρ : ℝ → ℝ)
    (hInt : Integrable (fun E => ‖V E‖ ^ 2 * ρ E))
    (hV : ContinuousAt V 0) (hρ : ContinuousAt ρ 0)
    (hρ_nonneg : ∀ E, 0 ≤ ρ E) :
    Tendsto
      (fun t : ℝ => (1 / t) * ∫ E : ℝ, ‖firstOrderAmplitude hbar (V E) (E / hbar) t‖ ^ 2 * ρ E)
      atTop (𝓝 (2 * π / hbar * ‖V 0‖ ^ 2 * ρ 0)) := by
  sorry

end Coelestis.Spectroscopy
