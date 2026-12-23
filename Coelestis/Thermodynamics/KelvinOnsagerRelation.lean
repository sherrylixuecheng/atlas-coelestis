import Mathlib.Data.Matrix.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# TH-43 · Second Kelvin relation Π = T S from Onsager reciprocity

**Theory.** For one-dimensional coupled charge and heat transport at temperature `T`, linear
irreversible thermodynamics writes the electric current `J` and heat current `J_q` in terms of the
forces `E / T` and `∇(1/T) = −∇T / T²` (Callen 1948):

  `J   = L₀₀ E / T + L₀₁ (−∇T / T²)`,
  `J_q = L₁₀ E / T + L₁₁ (−∇T / T²)`.

The Seebeck coefficient `S` is defined by open-circuit conditions: `J = 0` iff `E = S ∇T`, which
gives `S = L₀₁ / (T L₀₀)` (`chargeFlux_eq_zero_iff`). The Peltier coefficient `Π` is the heat
carried per unit charge at uniform temperature: `J_q = Π J` at `∇T = 0`, which gives
`Π = L₁₀ / L₀₀` (`heatFlux_eq_peltier`). Hence `Π = T S` iff `L₁₀ = L₀₁`
(`kelvin_iff_symmetric`).

Onsager–Casimir reciprocity for a parameter `m` (magnetic field, rotation) with reversal
`m ↦ m̄` states `L(m)ᵢⱼ = εᵢ εⱼ L(m̄)ⱼᵢ` with time-reversal parities `εᵢ = ±1`; this is the form of
the reciprocity proved for Kubo conductivities in TH-16.2. When both currents have the same parity
it gives the second Kelvin relation in a field, `Π(m) = T S(m̄)` (`peltier_eq_mul_seebeck_reverse`),
and `Π = T S` for a reversal-invariant parameter, in particular at zero field
(`peltier_eq_mul_seebeck`).

**Setting and assumptions.** A `2 × 2` real matrix of Onsager coefficients per parameter value,
fixed temperature `T ≠ 0`, `L₀₀ ≠ 0` (non-zero isothermal conductivity). The Onsager–Casimir
relation is an explicit hypothesis `hOnsager`, with parities `hSign` and equal parity of the two
currents `hParity`.

**Version.** Scalar (isotropic, one-dimensional) thermoelectric transport, forces `E/T` and
`∇(1/T)`, Onsager–Casimir reciprocity taken as hypothesis.

**Not covered.** A derivation of the hypothesis from TH-16: the vendored TH-16 results concern
complex finite-time Kubo conductivities of finite quantum systems, and identifying the DC
thermoelectric coefficients with them (heat current operator, zero-frequency and thermodynamic
limits) is not done here. Also not covered: the first Kelvin (Thomson) relation `μ_T = T dS/dT`,
anisotropic tensors, Nernst and Ettingshausen effects.

**Proof sketch.** Solve the linear laws; the Onsager–Casimir relation at `(0,0)` and `(1,0)`
together with `ε₀² = 1` and `ε₀ ε₁ = 1` gives `L(m)₀₀ = L(m̄)₀₀` and `L(m)₁₀ = L(m̄)₀₁`.

Catalogue id: unassigned (new). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

/-- Electric current `J = L₀₀ E / T + L₀₁ (−∇T / T²)`. -/
noncomputable def chargeFlux (L : Matrix (Fin 2) (Fin 2) ℝ) (T E gradT : ℝ) : ℝ :=
  L 0 0 * (E / T) + L 0 1 * (-gradT / T ^ 2)

/-- Heat current `J_q = L₁₀ E / T + L₁₁ (−∇T / T²)`. -/
noncomputable def heatFlux (L : Matrix (Fin 2) (Fin 2) ℝ) (T E gradT : ℝ) : ℝ :=
  L 1 0 * (E / T) + L 1 1 * (-gradT / T ^ 2)

/-- Seebeck coefficient `S = L₀₁ / (T L₀₀)`. -/
noncomputable def seebeck (L : Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ) : ℝ := L 0 1 / (T * L 0 0)

/-- Peltier coefficient `Π = L₁₀ / L₀₀`. -/
noncomputable def peltier (L : Matrix (Fin 2) (Fin 2) ℝ) : ℝ := L 1 0 / L 0 0

/-- **Seebeck coefficient from open circuit.** The electric current vanishes iff `E = S ∇T`. -/
theorem chargeFlux_eq_zero_iff (L : Matrix (Fin 2) (Fin 2) ℝ) {T : ℝ} (hT : T ≠ 0)
    (hL : L 0 0 ≠ 0) (E gradT : ℝ) :
    chargeFlux L T E gradT = 0 ↔ E = seebeck L T * gradT := by
  simp only [chargeFlux, seebeck]
  constructor
  · intro h
    field_simp at h ⊢
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- **Peltier coefficient from isothermal transport.** At `∇T = 0`, `J_q = Π J`. -/
theorem heatFlux_eq_peltier (L : Matrix (Fin 2) (Fin 2) ℝ) {T : ℝ} (hL : L 0 0 ≠ 0) (E : ℝ) :
    heatFlux L T E 0 = peltier L * chargeFlux L T E 0 := by
  simp only [heatFlux, chargeFlux, peltier]
  field_simp
  ring

/-- `Π = T S` iff the cross coefficients are equal, `L₁₀ = L₀₁`. -/
theorem kelvin_iff_symmetric (L : Matrix (Fin 2) (Fin 2) ℝ) {T : ℝ} (hT : T ≠ 0)
    (hL : L 0 0 ≠ 0) : peltier L = T * seebeck L T ↔ L 1 0 = L 0 1 := by
  simp only [peltier, seebeck]
  rw [mul_div_assoc', mul_div_mul_left _ _ hT, div_left_inj₀ hL]

/-- **Second Kelvin relation in a field.** Under Onsager–Casimir reciprocity
`L(m)ᵢⱼ = εᵢ εⱼ L(m̄)ⱼᵢ` with parities `±1` and equal parities of the two currents,
`Π(m) = T S(m̄)`. -/
theorem peltier_eq_mul_seebeck_reverse {Λ : Type} (rev : Λ → Λ)
    (L : Λ → Matrix (Fin 2) (Fin 2) ℝ) (ε : Fin 2 → ℝ) (hSign : ∀ i, ε i = 1 ∨ ε i = -1)
    (hParity : ε 0 = ε 1) (hOnsager : ∀ m i j, L m i j = ε i * ε j * L (rev m) j i)
    {T : ℝ} (hT : T ≠ 0) (m : Λ) (hL : L (rev m) 0 0 ≠ 0) :
    peltier (L m) = T * seebeck (L (rev m)) T := by
  have hsq : ε 0 * ε 0 = 1 := by rcases hSign 0 with h | h <;> rw [h] <;> norm_num
  have h00 : L m 0 0 = L (rev m) 0 0 := by rw [hOnsager m 0 0, hsq, one_mul]
  have h10 : L m 1 0 = L (rev m) 0 1 := by rw [hOnsager m 1 0, ← hParity, hsq, one_mul]
  simp only [peltier, seebeck, h00, h10]
  field_simp

/-- **Second Kelvin relation** `Π = T S` for a reversal-invariant parameter value (e.g. zero
magnetic field). -/
theorem peltier_eq_mul_seebeck {Λ : Type} (rev : Λ → Λ)
    (L : Λ → Matrix (Fin 2) (Fin 2) ℝ) (ε : Fin 2 → ℝ) (hSign : ∀ i, ε i = 1 ∨ ε i = -1)
    (hParity : ε 0 = ε 1) (hOnsager : ∀ m i j, L m i j = ε i * ε j * L (rev m) j i)
    {T : ℝ} (hT : T ≠ 0) (m : Λ) (hFixed : rev m = m) (hL : L m 0 0 ≠ 0) :
    peltier (L m) = T * seebeck (L m) T := by
  have := peltier_eq_mul_seebeck_reverse rev L ε hSign hParity hOnsager hT m (by rwa [hFixed])
  rwa [hFixed] at this

end Coelestis.Thermodynamics
