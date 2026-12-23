import CoelestisStatements.Plasma.LangmuirOscillation
import Mathlib.Topology.Algebra.Order.Field

/-!
# PL-38 · Ion-acoustic wave dispersion

**Theory.** In a plasma of cold singly charged ions and isothermal Boltzmann electrons, small
electrostatic perturbations propagate as ion-acoustic waves with
`ω² = k² c_s² / (1 + k² λ_D²)`, where `c_s² = k_B Tₑ / M` is the ion sound speed squared and
`λ_D² = ε₀ k_B Tₑ / (n₀ e²)` is the electron Debye length squared. For `k λ_D → 0` the phase
speed tends to `c_s`; for `k λ_D → ∞` the frequency tends to the ion plasma frequency
`ω_pi² = n₀ e² / (ε₀ M)`.

**Setting.** One spatial dimension, linearized two-fluid electrostatic model about a uniform
quasi-neutral state `n_i = n_e = n₀`, ion velocity `0`, potential `0`. Ions: charge `e`,
mass `M`, cold (no ion pressure). Electrons: massless, isothermal at temperature `Tₑ`,
Boltzmann density `n_e = n₀ exp(e φ / (k_B Tₑ))`, linearized to `δn_e = n₀ e φ / (k_B Tₑ)`.
Equations:
* ion continuity `∂ₜ δnᵢ + n₀ ∂ₓ u = 0`,
* ion momentum `M ∂ₜ u = -e ∂ₓ φ`,
* Poisson `-ε₀ ∂ₓ² φ = e (δnᵢ - δnₑ)`,
* linearized Boltzmann relation `k_B Tₑ δnₑ = n₀ e φ`.

Plane waves `exp(i(kx - ωt))` with real `k`, `ω` and complex amplitudes `N` (ion density),
`U` (ion velocity), `Φ` (potential) and `Nₑ` (electron density) turn these into
`IonAcousticMode`, after cancelling the common factor `-i` in the first two equations.

**Assumptions** (explicit hypotheses): `n₀, e, ε₀, M, k_B, Tₑ > 0`; `k ≠ 0` for the
dispersion relation. The ion plasma frequency reuses `plasmaFreqSq` of PL-03 with the ion
mass. The Debye length is the electron-only form `ε₀ k_B Tₑ / (n₀ e²)`, not the electrolyte
form of PL-02.

**Not covered.** Derivation of the amplitude system from the PDEs and of the Boltzmann
relation from the electron momentum equation; warm ions (`γᵢ k_B Tᵢ` correction); kinetic
(Landau) damping; multiple ion species or charge states `Z ≠ 1`; nonlinear ion-acoustic
waves (solitons). The limits are stated for `k → 0` (phase speed, from the right for the
unsquared form) and `k → +∞` (the relation is even in `k`).

Catalogue id: PL-38.
-/

open Filter Topology

namespace Coelestis.Plasma

/-- Ion sound speed squared `c_s² = k_B Tₑ / M` (cold ions). -/
noncomputable def ionSoundSpeedSq (kB Te M : ℝ) : ℝ := kB * Te / M

/-- Ion sound speed `c_s = √(k_B Tₑ / M)`. -/
noncomputable def ionSoundSpeed (kB Te M : ℝ) : ℝ := Real.sqrt (ionSoundSpeedSq kB Te M)

/-- Electron Debye length squared `λ_D² = ε₀ k_B Tₑ / (n₀ e²)`. -/
noncomputable def electronDebyeLengthSq (n₀ e ε₀ kB Te : ℝ) : ℝ := ε₀ * kB * Te / (n₀ * e ^ 2)

/-- The ion-acoustic squared frequency `k² c_s² / (1 + k² λ_D²)`. -/
noncomputable def ionAcousticFreqSq (cs2 lD2 k : ℝ) : ℝ := k ^ 2 * cs2 / (1 + k ^ 2 * lD2)

/-- Plane-wave amplitude equations of the linearized ion fluid with Boltzmann electrons:
ion continuity, ion momentum, Poisson and the linearized Boltzmann relation. -/
def IonAcousticMode (n₀ e ε₀ M kB Te k ω : ℝ) (N U Φ Nₑ : ℂ) : Prop :=
  (ω : ℂ) * N = (k : ℂ) * (n₀ : ℂ) * U ∧
  (M : ℂ) * (ω : ℂ) * U = (k : ℂ) * (e : ℂ) * Φ ∧
  (ε₀ : ℂ) * (k : ℂ) ^ 2 * Φ = (e : ℂ) * (N - Nₑ) ∧
  (kB : ℂ) * (Te : ℂ) * Nₑ = (n₀ : ℂ) * (e : ℂ) * Φ

/-- Proof auxiliary · PL-38.6. -/
theorem ionAcoustic_tendsto_long_aux (C L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun k : ℝ => C / (1 + k ^ 2 * L)) (𝓝 0) (𝓝 C) := by
  sorry

/-- Formalization result · PL-38.7. -/
theorem ionAcoustic_tendsto_short_aux (C L : ℝ) (hL : 0 < L) :
    Tendsto (fun k => ionAcousticFreqSq C L k) atTop (𝓝 (C / L)) := by
  sorry

/-- Proof auxiliary · PL-38.8. -/
theorem electronDebyeLengthSq_pos (n₀ e ε₀ kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hkB : 0 < kB) (hTe : 0 < Te) :
    0 < electronDebyeLengthSq n₀ e ε₀ kB Te := by
  sorry

/-- A nontrivial ion-acoustic plane wave exists iff `ω² = k² c_s² / (1 + k² λ_D²)`. -/
theorem ion_acoustic_dispersion (n₀ e ε₀ M kB Te k ω : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te)
    (hk : k ≠ 0) :
    (∃ N U Φ Nₑ : ℂ, (N ≠ 0 ∨ U ≠ 0 ∨ Φ ≠ 0 ∨ Nₑ ≠ 0) ∧
        IonAcousticMode n₀ e ε₀ M kB Te k ω N U Φ Nₑ) ↔
      ω ^ 2 = ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k := by
  sorry

/-- Long-wavelength limit, squared: `ω² / k² → c_s²` as `k → 0`. -/
theorem ion_acoustic_long_wave_sq (n₀ e ε₀ M kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te) :
    Tendsto (fun k => ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k / k ^ 2) (𝓝[≠] 0)
      (𝓝 (ionSoundSpeedSq kB Te M)) := by
  sorry

/-- Long-wavelength limit of the phase speed: `ω / k → c_s` as `k → 0⁺` on the branch
`ω = √(ω²) ≥ 0`. -/
theorem ion_acoustic_long_wave_phase_speed (n₀ e ε₀ M kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te) :
    Tendsto (fun k => Real.sqrt (ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k) / k) (𝓝[>] 0)
      (𝓝 (ionSoundSpeed kB Te M)) := by
  sorry

/-- Short-wavelength limit, squared: `ω² → ω_pi² = n₀ e² / (ε₀ M)` as `k → +∞`. -/
theorem ion_acoustic_short_wave_sq (n₀ e ε₀ M kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te) :
    Tendsto (fun k => ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k) atTop (𝓝 (plasmaFreqSq n₀ e ε₀ M)) := by
  sorry

/-- Short-wavelength limit: `ω → ω_pi` as `k → +∞` on the branch `ω = √(ω²) ≥ 0`. -/
theorem ion_acoustic_short_wave_freq (n₀ e ε₀ M kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te) :
    Tendsto (fun k => Real.sqrt (ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k)) atTop (𝓝 (plasmaFreq n₀ e ε₀ M)) := by
  sorry

end Coelestis.Plasma
