import CoelestisStatements.Spectroscopy.QuantumDipolePropagator

/-!
# SP-13 · The physical Hermitian dipole drive `H + F cos(ωt) μ` (statements)

**Theory.** A classical monochromatic field couples to a finite-dimensional system through the
Hermitian drive `V(t) = F cos(ωt) μ` with real amplitude `F` and Hermitian dipole `μ` (ħ = 1).
The driven Schrödinger equation `U'(t) = -i (H + F cos(ωt) μ) U(t)`, `U(0) = 1`, has a unique
solution, and the solution is unitary. Its interaction-picture propagator is
`1 + K(T) + O(F²)` with the first Dyson term `K(T) = -iF ∫₀ᵀ cos(ωs) μ(s) ds`. Writing
`cos(ωs) = (e^{-iωs} + e^{iωs})/2`, the drive is the sum of two rotating-wave drives of amplitude
`F/2` at `+ω` and at `-ω`. In the probe-window-averaged golden rule the cross terms between the two
components vanish, so the rate is the sum of the two rotating-wave golden-rule rates at amplitude
`F/2`: absorption lines at `+ω` and stimulated-emission lines at `-ω`.

**Setting and assumptions.** `n` is a finite index type, `H μ : Matrix n n ℂ`, `F ω : ℝ`.
Existence and uniqueness need no further hypothesis. Unitarity needs `H` and `μ` Hermitian (with
`F` real the generator is then Hermitian). The Dyson bounds need `H` Hermitian and `T ≥ 0`; norms
are `matrixOpNorm`, the operator norm on `ℂⁿ`. The golden rule takes a unitary diagonalization
`H = U diag(E) Uᴴ`, a Hermitian `μ`, and a nonnegative, integrable, continuous probe profile `φ`
of the drive frequency, as SP-13.20 does.

**Which version.** First-order (Dyson) golden rule averaged against a probe profile, as in
SP-13.20: `T⁻¹ ∫ φ(ω) P(ω,T) dω → (π F²/2) (∫ φ dS + ∫ φ(-ν) dS(ν))`, where `S` is the
spectral measure of the thermal dipole correlation (SP-13.16). Since SP-13.20 gives
`2π|F|² ∫ φ dS` for the rotating-wave drive of amplitude `F`, the cosine drive gives one quarter of
the SP-13.20 rate with profile `φ` plus one quarter with the reflected profile `φ(-·)`: each
component carries amplitude `F/2`, hence the factor `|1/2|² = 1/4`, and the cross terms drop out.
Existence, uniqueness and unitarity hold on each closed interval `[0, T]`.

**Not covered.** Dyson orders two and higher, a combined golden rule for the exact propagator
with an explicit `O(F⁴ T)` error, a single solution on all of `ℝ`, infinite-dimensional and
continuous-spectrum Hamiltonians.

**Proof sketch.** Existence: the generic Picard–Lindelöf gluing of `rwaPropagator_exists` (re-derived here,
the host lemma is private) on `L(ℂⁿ)` with Lipschitz constant `‖H‖ + |F| ‖μ‖`. Uniqueness:
Mathlib's `ODE_solution_unique_of_mem_Icc_right`. Unitarity: `d/dt (UᴴU) = Uᴴ(iGᴴ - iG)U = 0`
for the Hermitian generator `G(t) = H + F cos(ωt) μ`, so `UᴴU = 1` on `[0, T]`
(`constant_of_has_deriv_right_zero`), and `UUᴴ = 1` in finite dimension. Dyson: the
interaction-picture equation `U_I' = -iF cos(ωt) μ(t) U_I`, `‖F cos(ωt) μ(t)‖ ≤ |F| ‖μ‖`, then
Grönwall and the fencing theorem as in `dysonRemainder_le`/`dysonRemainder_le_sq`. Golden rule: `K = K₊ + K₋` (rotating-wave
operators of amplitude `F/2` at `±ω`), so each line `(a,b)` with Bohr frequency `Δ = E_b - E_a`
carries the amplitude `c(Δ - ω) + c(Δ + ω)`. For `Δ ≠ 0`, at each `ω` one of `|Δ ∓ ω|` is at
least `|Δ|`, so the cross term is bounded by `(2/|Δ|)(|I(Δ-ω)| + |I(Δ+ω)|)` with `|I(x)| ≤ T`,
and `T⁻¹ ∫ φ |I| → 0` by dominated convergence. For `Δ = 0`,
`I(-ω) + I(ω) = 2 e^{-iωT} I(2ω)`, and SP-05.6 after `ω ↦ 2ω` gives `4π|V|²φ(0)`. Each squared
term is SP-05.6 as in SP-13.20.

Catalogue id SP-13 (propositions SP-13.22–SP-13.24).
-/

set_option autoImplicit false

open Filter Matrix Set Metric MeasureTheory
open scoped Topology NNReal ComplexConjugate

namespace Coelestis.Spectroscopy

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Physical dipole drive `H + F cos(ωt) μ` with real amplitude `F` (ħ = 1). -/
noncomputable def cosDrivenHamiltonian (H μ : Matrix n n ℂ) (F ω t : ℝ) : Matrix n n ℂ :=
  H + ((F * Real.cos (ω * t) : ℝ) : ℂ) • μ

/-- First Dyson term of the cosine drive: `K(T) = -iF ∫₀ᵀ cos(ωs) μ(s) ds`, entrywise, with the
Heisenberg dipole `μ(s) = e^{isH} μ e^{-isH}`. -/
noncomputable def cosDysonOperator (H μ : Matrix n n ℂ) (F ω T : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => -Complex.I * (F : ℂ) *
    ∫ s in (0 : ℝ)..T, ((Real.cos (ω * s) : ℝ) : ℂ) * heisenbergDipole H μ s i j

/-- Second-order Dyson remainder `e^{iTH} U(T) - 1 - K(T)` for the cosine drive. -/
noncomputable def cosDysonRemainder (H μ : Matrix n n ℂ) (F ω : ℝ) (U : ℝ → Matrix n n ℂ)
    (T : ℝ) : Matrix n n ℂ :=
  NormedSpace.exp ((Complex.I * (T : ℂ)) • H) * U T - 1 - cosDysonOperator H μ F ω T

/-- Thermally averaged first-order transition probability `Tr(ρ K(T)ᴴ K(T))` for the cosine
drive. -/
noncomputable def cosTransitionProbability (β : ℝ) (H μ : Matrix n n ℂ) (F ω T : ℝ) : ℝ :=
  (trace (gibbsState β H * (cosDysonOperator H μ F ω T)ᴴ * cosDysonOperator H μ F ω T)).re

section MatrixODE

/-- **Existence of the propagator for the physical drive.** For any
`H μ : Matrix n n ℂ`, `F ω T : ℝ` there is `U` with `U(0) = 1` that solves
`U'(t) = -i (H + F cos(ωt) μ) U(t)` (a two-sided derivative) at every `t ∈ [0, T]`. -/
theorem cosPropagator_exists (H μ : Matrix n n ℂ) (F ω T : ℝ) :
    ∃ U : ℝ → Matrix n n ℂ, U 0 = 1 ∧
      ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t := by
  sorry

/-- **Uniqueness of the propagator for the physical drive.** Two solutions of
`U' = -i (H + F cos(ωt) μ) U` on `[0, T]` with the same value at `0` agree on `[0, T]`. -/
theorem cosPropagator_unique (H μ : Matrix n n ℂ) (F ω : ℝ) (U V : ℝ → Matrix n n ℂ)
    {T : ℝ} (h0 : U 0 = V 0)
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * V t)) t) :
    ∀ t ∈ Icc 0 T, U t = V t := by
  sorry

/-- **Unitarity of the propagator for a Hermitian drive.** If `H` and `μ` are
Hermitian and `U` solves `U' = -i (H + F cos(ωt) μ) U` on `[0, T]` with `U(0) = 1`, then
`U(t)ᴴ U(t) = 1` and `U(t) U(t)ᴴ = 1` for every `t ∈ [0, T]`. -/
theorem cosPropagator_unitary (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (hμ : μ.IsHermitian)
    (F ω : ℝ) (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ}
    (hU : ∀ t ∈ Icc 0 T, HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t) :
    ∀ t ∈ Icc 0 T, (U t)ᴴ * U t = 1 ∧ U t * (U t)ᴴ = 1 := by
  sorry

end MatrixODE

section Dyson

/-- **First-order Dyson expansion for the physical drive, Grönwall bound.** Let `H`
be Hermitian and let `U` solve `U' = -i (H + F cos(ωt) μ) U` on `[0, T]` with `U(0) = 1`, `T ≥ 0`.
Then `‖e^{iTH} U(T) - 1 - K(T)‖ ≤ e^{aT} - 1 - aT` with `a = |F| ‖μ‖` and
`K(T) = -iF ∫₀ᵀ cos(ωs) μ(s) ds`; `‖·‖` is the operator norm on `ℂⁿ`. -/
theorem cosDysonRemainder_le (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Icc 0 T,
      HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (cosDysonRemainder H μ F ω U T) ≤
      Real.exp (|F| * matrixOpNorm μ * T) - 1 - |F| * matrixOpNorm μ * T := by
  sorry

/-- **The Dyson remainder of the physical drive is second order.** Under the
hypotheses of `cosDysonRemainder_le`, `‖e^{iTH} U(T) - 1 - K(T)‖ ≤ (|F| ‖μ‖ T)² e^{|F| ‖μ‖ T} / 2`. -/
theorem cosDysonRemainder_le_sq (H μ : Matrix n n ℂ) (hH : H.IsHermitian) (F ω : ℝ)
    (U : ℝ → Matrix n n ℂ) (hU0 : U 0 = 1) {T : ℝ} (hT : 0 ≤ T)
    (hU : ∀ t ∈ Icc 0 T,
      HasDerivAt U ((-Complex.I) • (cosDrivenHamiltonian H μ F ω t * U t)) t) :
    matrixOpNorm (cosDysonRemainder H μ F ω U T) ≤
      (|F| * matrixOpNorm μ * T) ^ 2 / 2 * Real.exp (|F| * matrixOpNorm μ * T) := by
  sorry

/-- **The cosine Dyson term splits into two rotating-wave terms.**
`K_cos(T) = K_RWA(F/2, ω, T) + K_RWA(F/2, -ω, T)`, where `K_RWA` is the first-order Dyson operator
`firstOrderDysonOperator` of the drive `(F/2) e^{∓iωt} μ` (SP-13.19). -/
theorem cosDysonOperator_eq_add (H μ : Matrix n n ℂ) (F ω T : ℝ) :
    cosDysonOperator H μ F ω T =
      firstOrderDysonOperator H μ ((F : ℂ) / 2) ω T +
        firstOrderDysonOperator H μ ((F : ℂ) / 2) (-ω) T := by
  sorry

end Dyson

section Basis

variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)

include hU hH

/-- **SP-13.22 · Cosine-drive transition probability in the energy basis.** With
`M = Uᴴ μ U` and `p_a` the Boltzmann weights,
`Tr(ρ K_cos(T)ᴴ K_cos(T)) = Σ_{a,b} p_a |c(E_b - E_a - ω) + c(E_b - E_a + ω)|²`, where `c` is SP-05's
first-order amplitude for the matrix element `(F/2) M_ba`: each Bohr line receives an absorptive
(`-ω`) and an emissive (`+ω`) rotating-wave amplitude, added coherently. -/
theorem cosTransitionProbability_eq_sum (F ω T : ℝ) :
    cosTransitionProbability β H μ F ω T =
      ∑ a, ∑ b, boltzmannWeight β E a *
        ‖firstOrderAmplitude 1 ((F : ℂ) / 2 * (Uᴴ * μ * U) b a) (E b - E a - ω) T +
          firstOrderAmplitude 1 ((F : ℂ) / 2 * (Uᴴ * μ * U) b a) (E b - E a + ω) T‖ ^ 2 := by
  sorry

end Basis

section GoldenRule

/-- **SP-13.23 · The interference of the two rotating components averages out.** For one Bohr
line of frequency `Δ` with matrix element `V`, let `c(x) = c_V(x, T)` be SP-05's first-order
amplitude. For a nonnegative, integrable, continuous probe profile `φ`,
`T⁻¹ ∫ φ(ω) (|c(Δ - ω) + c(Δ + ω)|² - |c(Δ - ω)|² - |c(Δ + ω)|²) dω → 0`: the cross term between
the `e^{-iωt}` and `e^{+iωt}` halves of `cos ωt` does not contribute to the window-averaged rate,
for every `Δ` (including `Δ = 0`, where both halves are resonant at `ω = 0`). -/
theorem cosLine_interference_vanishes (φ : ℝ → ℝ) (hφ : Integrable φ) (hφc : Continuous φ)
    (hφ0 : ∀ ω, 0 ≤ φ ω) (V : ℂ) (Δ : ℝ) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ ω, φ ω *
      (‖firstOrderAmplitude 1 V (Δ - ω) T + firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2 -
        ‖firstOrderAmplitude 1 V (Δ - ω) T‖ ^ 2 - ‖firstOrderAmplitude 1 V (Δ + ω) T‖ ^ 2))
      atTop (𝓝 0) := by
  sorry

end GoldenRule

section GoldenRuleBasis

variable (β : ℝ) (H μ U : Matrix n n ℂ) (hU : U ∈ Matrix.unitaryGroup n ℂ) (E : n → ℝ)
  (hH : H = U * diagonal (fun a => (E a : ℂ)) * Uᴴ)

include hU hH

/-- **SP-13.24 · Window-averaged golden rule for the physical drive `F cos(ωt) μ`.** For a
Hermitian `μ`, a real amplitude `F` and a nonnegative, integrable, continuous probe profile `φ`,
`T⁻¹ ∫ φ(ω) P_cos(ω, T) dω → (π F² / 2) (∫ φ dS + ∫ φ(-ν) dS(ν))`, where `S` is the spectral
measure of the thermal dipole correlation (SP-13.16). The absorptive half `e^{-iωt}` contributes
`2π (F/2)² ∫ φ dS` (SP-13.20 at amplitude `F/2`), the emissive half `e^{+iωt}` contributes the
same with the reflected profile, and their interference averages out (SP-13.23). -/
theorem cosTransition_goldenRule (hμ : μ.IsHermitian) (F : ℝ) (φ : ℝ → ℝ)
    (hφ : Integrable φ) (hφc : Continuous φ) (hφ0 : ∀ ω, 0 ≤ φ ω) :
    Tendsto (fun T : ℝ => (1 / T) * ∫ ω, φ ω * cosTransitionProbability β H μ F ω T)
      atTop (𝓝 (Real.pi * F ^ 2 / 2 *
        ((∫ ν, φ ν ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U))) +
          ∫ ν, φ (-ν) ∂(dipoleSpectralMeasure β E (Uᴴ * μ * U))))) := by
  sorry

end GoldenRuleBasis

end Coelestis.Spectroscopy
