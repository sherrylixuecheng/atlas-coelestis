import Coelestis.Plasma.LangmuirOscillation
import Mathlib.Topology.Algebra.Order.Field

/-!
# PL-40 · Ion-acoustic wave dispersion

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

**Proof sketch.** Dispersion: if `N = 0`, Poisson and Boltzmann give
`(k_B Tₑ ε₀ k² + n₀ e²) Φ = 0`, so `Φ = Nₑ = 0`, and continuity with `k ≠ 0` gives `U = 0`;
hence a nontrivial mode has `N ≠ 0`. Eliminating `U`, `Φ`, `Nₑ` by a linear combination gives
`M ω² (k_B Tₑ ε₀ k² + n₀ e²) N = k² n₀ e² k_B Tₑ N`; cancel `N` and divide. Conversely the
division-free amplitudes `N = k n₀ D`, `U = ω D`, `Φ = k_B Tₑ e k n₀`, `Nₑ = n₀² e² k` with
`D = k_B Tₑ ε₀ k² + n₀ e²` solve the system. Long-wave limits: `ω²/k² = c_s²/(1 + k² λ_D²)`
for `k ≠ 0`, continuous at `0`; for `k > 0`, `√(ω²)/k = √(c_s²/(1 + k² λ_D²))`. Short-wave
limit: `ω² = c_s² / (k⁻² + λ_D²)` for `k ≠ 0`, tends to `c_s²/λ_D² = ω_pi²`.

Catalogue id: PL-40.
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

/-- Continuity of `c / (1 + k² L)` at `k = 0` for `L ≥ 0`. -/
theorem ionAcoustic_tendsto_long_aux (C L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun k : ℝ => C / (1 + k ^ 2 * L)) (𝓝 0) (𝓝 C) := by
  have hden : ∀ k : ℝ, 1 + k ^ 2 * L ≠ 0 := fun k =>
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg k) hL)).ne'
  have hc : Continuous (fun k : ℝ => C / (1 + k ^ 2 * L)) :=
    continuous_const.div (continuous_const.add ((continuous_pow 2).mul continuous_const)) hden
  simpa using hc.tendsto 0

/-- `k² C / (1 + k² L) → C / L` as `k → +∞`, for `L > 0`. -/
theorem ionAcoustic_tendsto_short_aux (C L : ℝ) (hL : 0 < L) :
    Tendsto (fun k => ionAcousticFreqSq C L k) atTop (𝓝 (C / L)) := by
  have hg : Tendsto (fun k : ℝ => k⁻¹ ^ 2 + L) atTop (𝓝 L) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).add_const L
  have h1 : Tendsto (fun k : ℝ => C / (k⁻¹ ^ 2 + L)) atTop (𝓝 (C / L)) :=
    tendsto_const_nhds.div hg hL.ne'
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hA : k⁻¹ ^ 2 + L ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg _) hL).ne'
  have hB : 1 + k ^ 2 * L ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg k) hL.le)).ne'
  unfold ionAcousticFreqSq
  have hinv : k ^ 2 * k⁻¹ ^ 2 = 1 := by rw [← mul_pow, mul_inv_cancel₀ hk, one_pow]
  rw [div_eq_div_iff hA hB]
  linear_combination (-C) * hinv

theorem electronDebyeLengthSq_pos (n₀ e ε₀ kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hkB : 0 < kB) (hTe : 0 < Te) :
    0 < electronDebyeLengthSq n₀ e ε₀ kB Te :=
  div_pos (mul_pos (mul_pos hε₀ hkB) hTe) (mul_pos hn₀ (pow_pos he 2))

/-- A nontrivial ion-acoustic plane wave exists iff `ω² = k² c_s² / (1 + k² λ_D²)`. -/
theorem ion_acoustic_dispersion (n₀ e ε₀ M kB Te k ω : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te)
    (hk : k ≠ 0) :
    (∃ N U Φ Nₑ : ℂ, (N ≠ 0 ∨ U ≠ 0 ∨ Φ ≠ 0 ∨ Nₑ ≠ 0) ∧
        IonAcousticMode n₀ e ε₀ M kB Te k ω N U Φ Nₑ) ↔
      ω ^ 2 = ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k := by
  have hn₀C : (n₀ : ℂ) ≠ 0 := by exact_mod_cast hn₀.ne'
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  have hkTC : (kB : ℂ) * (Te : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hkB hTe).ne'
  have hD : 0 < kB * Te * ε₀ * k ^ 2 + n₀ * e ^ 2 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (mul_nonneg hkB.le hTe.le) hε₀.le) (sq_nonneg k))
      (mul_pos hn₀ (pow_pos he 2))
  have hDC : (kB : ℂ) * (Te : ℂ) * (ε₀ : ℂ) * (k : ℂ) ^ 2 + (n₀ : ℂ) * (e : ℂ) ^ 2 ≠ 0 := by
    exact_mod_cast hD.ne'
  have hL := electronDebyeLengthSq_pos n₀ e ε₀ kB Te hn₀ he hε₀ hkB hTe
  have hden : 1 + k ^ 2 * electronDebyeLengthSq n₀ e ε₀ kB Te ≠ 0 :=
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (sq_nonneg k) hL.le)).ne'
  have hn₀' := hn₀.ne'
  have he' := he.ne'
  have hM' := hM.ne'
  constructor
  · rintro ⟨N, U, Φ, Nₑ, hMode, hCont, hMom, hPois, hBoltz⟩
    have hN : N ≠ 0 := by
      intro hN0
      have hΦ : Φ = 0 := by
        have h1 : ((kB : ℂ) * (Te : ℂ) * (ε₀ : ℂ) * (k : ℂ) ^ 2 + (n₀ : ℂ) * (e : ℂ) ^ 2) * Φ
            = 0 := by
          linear_combination (kB : ℂ) * (Te : ℂ) * hPois - (e : ℂ) * hBoltz +
            (kB : ℂ) * (Te : ℂ) * (e : ℂ) * hN0
        exact (mul_eq_zero.mp h1).resolve_left hDC
      have hNe : Nₑ = 0 := by
        have h1 : (kB : ℂ) * (Te : ℂ) * Nₑ = 0 := by rw [hBoltz, hΦ, mul_zero]
        exact (mul_eq_zero.mp h1).resolve_left hkTC
      have hU : U = 0 := by
        have h1 : (k : ℂ) * (n₀ : ℂ) * U = 0 := by rw [← hCont, hN0, mul_zero]
        exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hkC hn₀C)
      simp [hN0, hU, hΦ, hNe] at hMode
    have hElim :
        ((M : ℂ) * (ω : ℂ) ^ 2 *
            ((kB : ℂ) * (Te : ℂ) * (ε₀ : ℂ) * (k : ℂ) ^ 2 + (n₀ : ℂ) * (e : ℂ) ^ 2)) * N =
          ((k : ℂ) ^ 2 * (n₀ : ℂ) * (e : ℂ) ^ 2 * ((kB : ℂ) * (Te : ℂ))) * N := by
      linear_combination
        ((kB : ℂ) * (Te : ℂ) * (ε₀ : ℂ) * (k : ℂ) ^ 2 + (n₀ : ℂ) * (e : ℂ) ^ 2) *
            (M : ℂ) * (ω : ℂ) * hCont +
          ((kB : ℂ) * (Te : ℂ) * (ε₀ : ℂ) * (k : ℂ) ^ 2 + (n₀ : ℂ) * (e : ℂ) ^ 2) *
            (k : ℂ) * (n₀ : ℂ) * hMom +
          (k : ℂ) ^ 2 * (n₀ : ℂ) * (e : ℂ) * ((kB : ℂ) * (Te : ℂ)) * hPois -
          (k : ℂ) ^ 2 * (n₀ : ℂ) * (e : ℂ) ^ 2 * hBoltz
    have hCleared : M * ω ^ 2 * (kB * Te * ε₀ * k ^ 2 + n₀ * e ^ 2) =
        k ^ 2 * n₀ * e ^ 2 * (kB * Te) := by
      exact_mod_cast mul_right_cancel₀ hN hElim
    unfold ionAcousticFreqSq
    rw [eq_div_iff hden]
    unfold ionSoundSpeedSq electronDebyeLengthSq
    field_simp
    linarith [hCleared]
  · intro hDisp
    unfold ionAcousticFreqSq at hDisp
    rw [eq_div_iff hden] at hDisp
    unfold ionSoundSpeedSq electronDebyeLengthSq at hDisp
    field_simp at hDisp
    have hCleared : M * ω ^ 2 * (kB * Te * ε₀ * k ^ 2 + n₀ * e ^ 2) =
        k ^ 2 * n₀ * e ^ 2 * (kB * Te) := by
      linarith [hDisp]
    have hClC : (M : ℂ) * (ω : ℂ) ^ 2 *
        ((kB : ℂ) * (Te : ℂ) * (ε₀ : ℂ) * (k : ℂ) ^ 2 + (n₀ : ℂ) * (e : ℂ) ^ 2) =
          (k : ℂ) ^ 2 * (n₀ : ℂ) * (e : ℂ) ^ 2 * ((kB : ℂ) * (Te : ℂ)) := by
      exact_mod_cast hCleared
    refine ⟨(k : ℂ) * (n₀ : ℂ) *
        ((kB : ℂ) * (Te : ℂ) * (ε₀ : ℂ) * (k : ℂ) ^ 2 + (n₀ : ℂ) * (e : ℂ) ^ 2),
      (ω : ℂ) * ((kB : ℂ) * (Te : ℂ) * (ε₀ : ℂ) * (k : ℂ) ^ 2 + (n₀ : ℂ) * (e : ℂ) ^ 2),
      (kB : ℂ) * (Te : ℂ) * (e : ℂ) * (k : ℂ) * (n₀ : ℂ),
      (n₀ : ℂ) ^ 2 * (e : ℂ) ^ 2 * (k : ℂ),
      Or.inl (mul_ne_zero (mul_ne_zero hkC hn₀C) hDC), ?_, ?_, ?_, ?_⟩
    · ring
    · linear_combination hClC
    · ring
    · ring

/-- Long-wavelength limit, squared: `ω² / k² → c_s²` as `k → 0`. -/
theorem ion_acoustic_long_wave_sq (n₀ e ε₀ M kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te) :
    Tendsto (fun k => ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k / k ^ 2) (𝓝[≠] 0)
      (𝓝 (ionSoundSpeedSq kB Te M)) := by
  have hL := electronDebyeLengthSq_pos n₀ e ε₀ kB Te hn₀ he hε₀ hkB hTe
  refine ((ionAcoustic_tendsto_long_aux (ionSoundSpeedSq kB Te M)
    (electronDebyeLengthSq n₀ e ε₀ kB Te) hL.le).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk0 : k ≠ 0 := hk
  rw [eq_div_iff (pow_ne_zero 2 hk0)]
  unfold ionAcousticFreqSq
  ring

/-- Long-wavelength limit of the phase speed: `ω / k → c_s` as `k → 0⁺` on the branch
`ω = √(ω²) ≥ 0`. -/
theorem ion_acoustic_long_wave_phase_speed (n₀ e ε₀ M kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te) :
    Tendsto (fun k => Real.sqrt (ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k) / k) (𝓝[>] 0)
      (𝓝 (ionSoundSpeed kB Te M)) := by
  have hL := electronDebyeLengthSq_pos n₀ e ε₀ kB Te hn₀ he hε₀ hkB hTe
  unfold ionSoundSpeed
  refine ((ionAcoustic_tendsto_long_aux (ionSoundSpeedSq kB Te M)
    (electronDebyeLengthSq n₀ e ε₀ kB Te) hL.le).sqrt.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : 0 < k := hk
  unfold ionAcousticFreqSq
  rw [mul_div_assoc, Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk'.le,
    mul_div_cancel_left₀ _ hk'.ne']

/-- Short-wavelength limit, squared: `ω² → ω_pi² = n₀ e² / (ε₀ M)` as `k → +∞`. -/
theorem ion_acoustic_short_wave_sq (n₀ e ε₀ M kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te) :
    Tendsto (fun k => ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k) atTop (𝓝 (plasmaFreqSq n₀ e ε₀ M)) := by
  have hL := electronDebyeLengthSq_pos n₀ e ε₀ kB Te hn₀ he hε₀ hkB hTe
  have hval : ionSoundSpeedSq kB Te M / electronDebyeLengthSq n₀ e ε₀ kB Te =
      plasmaFreqSq n₀ e ε₀ M := by
    unfold ionSoundSpeedSq electronDebyeLengthSq plasmaFreqSq
    have := hn₀.ne'; have := he.ne'; have := hε₀.ne'; have := hM.ne'
    have := hkB.ne'; have := hTe.ne'
    field_simp <;> ring
  rw [← hval]
  exact ionAcoustic_tendsto_short_aux _ _ hL

/-- Short-wavelength limit: `ω → ω_pi` as `k → +∞` on the branch `ω = √(ω²) ≥ 0`. -/
theorem ion_acoustic_short_wave_freq (n₀ e ε₀ M kB Te : ℝ)
    (hn₀ : 0 < n₀) (he : 0 < e) (hε₀ : 0 < ε₀) (hM : 0 < M) (hkB : 0 < kB) (hTe : 0 < Te) :
    Tendsto (fun k => Real.sqrt (ionAcousticFreqSq (ionSoundSpeedSq kB Te M)
        (electronDebyeLengthSq n₀ e ε₀ kB Te) k)) atTop (𝓝 (plasmaFreq n₀ e ε₀ M)) := by
  unfold plasmaFreq
  exact (ion_acoustic_short_wave_sq n₀ e ε₀ M kB Te hn₀ he hε₀ hM hkB hTe).sqrt

end Coelestis.Plasma
