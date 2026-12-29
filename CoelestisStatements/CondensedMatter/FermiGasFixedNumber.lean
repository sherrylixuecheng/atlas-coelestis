import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Stoodfast.Materials.FreeElectronHeatCapacity
import Stoodfast.Physics.StatMech.FermiDiracLimits

/-!
# CD-43 · Fixed-mean-number heat capacity from finite grand-canonical occupations

For finitely many one-particle levels εᵢ let pᵢ(T)=1/(1+exp((εᵢ−μ(T))/T))
in units k_B=1. If the mean particle number is stationary at positive T,
differentiation and elimination of μ′ give the weighted-variance form
C=(M₂−M₁²/M₀)/T² with Mₖ=Σ pᵢ(1−pᵢ)(εᵢ−μ)^k. This verifies the
derivative at a point before a density-of-states or Sommerfeld limit.
An exactly fixed particle number in the canonical ensemble is not assumed.
-/

namespace Coelestis.CondensedMatter

/-- Grand-canonical occupation of a one-particle level. -/
noncomputable def fermiOccupation (ε μ T : ℝ) : ℝ :=
  (1 + Real.exp ((ε - μ) / T))⁻¹

/-- Weight p(1-p), expressed in exponential form. -/
noncomputable def fermiThermalWeight (ε μ T : ℝ) : ℝ :=
  Real.exp ((ε - μ) / T) / (1 + Real.exp ((ε - μ) / T)) ^ 2

/-- Thermal moments of the finite set of levels about the chemical potential. -/
noncomputable def fermiThermalMoment {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) (μ T : ℝ) (k : ℕ) : ℝ :=
  ∑ i, fermiThermalWeight (ε i) μ T * (ε i - μ) ^ k

/-- Eliminating the derivative of the chemical potential at fixed mean particle number. -/
theorem fermi_fixed_number_heat_capacity {ι : Type*} [Fintype ι]
    (ε : ι → ℝ) {μ : ℝ → ℝ} {T μdot : ℝ} (hT : 0 < T)
    (hμ : HasDerivAt μ μdot T) (hM : fermiThermalMoment ε (μ T) T 0 ≠ 0)
    (hN : HasDerivAt (fun t => ∑ i, fermiOccupation (ε i) (μ t) t) 0 T) :
    HasDerivAt (fun t => ∑ i, ε i * fermiOccupation (ε i) (μ t) t)
      ((fermiThermalMoment ε (μ T) T 2 -
        fermiThermalMoment ε (μ T) T 1 ^ 2 / fermiThermalMoment ε (μ T) T 0) / T ^ 2) T := by
  sorry

-- ==== appended: R-AM01-CD02-CD03 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! ### CD-02: Sommerfeld heat capacity of the three-dimensional free electron gas

The free electron gas in three dimensions has the density of states `g(ε) = A √ε` (`A > 0`
collects volume, mass and spin). In the grand-canonical ensemble at temperature `T` and chemical
potential `μ` the mean number and energy are
`N(T, μ) = ∫₀^∞ A ε^{1/2} f(ε) dε` and `E(T, μ) = ∫₀^∞ A ε^{3/2} f(ε) dε`,
with the Fermi–Dirac occupation `f(ε) = 1/(1 + exp((ε − μ)/(k_B T)))` (`fermiOccupation`).
The particle number is fixed at the value `N = (2/3) A E_F^{3/2}` of the filled Fermi sphere,
`E_F = k_B T_F`. Results:
* `freeGasNumber_eq_fermi`, `freeGasEnergy_eq_fermi`: `N = A (k_B T)^{3/2} F_{1/2}(η)`,
  `E = A (k_B T)^{5/2} F_{3/2}(η)` with `η = μ/(k_B T)` and Stoodfast's unnormalised
  Fermi–Dirac integrals `F_j`.
* `freeGas_fixedNumber_exists`: for every `T > 0` some `μ` gives the fixed number `N`.
* `sommerfeld_heat_capacity`: for any `μ(T)` that keeps `N` fixed, the energy `E(T, μ(T))` is
  differentiable at every `T > 0` (no differentiability of `μ` is assumed) with
  `C = dE/dT = N k_B (5/2 F_{3/2}/F_{1/2} − 9/2 F_{1/2}/F_{−1/2})`, and
  `C / (N (π²/2) k_B T/T_F) → 1` as `T → 0⁺`: the linear Sommerfeld heat capacity.
The limit uses Stoodfast's second-order Sommerfeld terms through
`spec_free_electron_heat_capacity_degenerate`; the fixed-number curve is `T = T_F (2/(3F_{1/2}(η)))^{2/3}`,
inverted with `HasDerivAt.of_local_left_inverse`. -/

open Filter Topology
open Stoodfast.Physics.FermiDirac (fermi occ fermi_pos fermi_hasDerivAt fermi_le_gamma_mul_exp
  fermi_div_rpow_tendsto_atTop)
open Stoodfast.Materials.FreeElectron (temperature heatCapacity
  spec_free_electron_heat_capacity_degenerate)

/-- Grand-canonical mean particle number of the 3D free electron gas with density of states
`A √ε`: `N(T, μ) = ∫₀^∞ A ε^{1/2} / (1 + exp((ε − μ)/(k_B T))) dε`. -/
noncomputable def freeGasNumber (A kB T μ : ℝ) : ℝ :=
  ∫ ε in Set.Ioi (0 : ℝ), A * ε ^ (1 / 2 : ℝ) * fermiOccupation ε μ (kB * T)

/-- Grand-canonical mean energy of the 3D free electron gas with density of states `A √ε`:
`E(T, μ) = ∫₀^∞ A ε^{3/2} / (1 + exp((ε − μ)/(k_B T))) dε`. -/
noncomputable def freeGasEnergy (A kB T μ : ℝ) : ℝ :=
  ∫ ε in Set.Ioi (0 : ℝ), A * ε ^ (3 / 2 : ℝ) * fermiOccupation ε μ (kB * T)

/-- **Reduction to Fermi–Dirac integrals (number).** For `k_B T > 0`,
`N(T, μ) = A (k_B T)^{3/2} F_{1/2}(μ/(k_B T))`. -/
theorem freeGasNumber_eq_fermi (A kB T μ : ℝ) (hτ : 0 < kB * T) :
    freeGasNumber A kB T μ =
      A * (kB * T) ^ (3 / 2 : ℝ) * fermi (1 / 2) (μ / (kB * T)) := by
  sorry

/-- **Reduction to Fermi–Dirac integrals (energy).** For `k_B T > 0`,
`E(T, μ) = A (k_B T)^{5/2} F_{3/2}(μ/(k_B T))`. -/
theorem freeGasEnergy_eq_fermi (A kB T μ : ℝ) (hτ : 0 < kB * T) :
    freeGasEnergy A kB T μ =
      A * (kB * T) ^ (5 / 2 : ℝ) * fermi (3 / 2) (μ / (kB * T)) := by
  sorry

/-- **Fixed particle number is attainable.** For every `T > 0` there is a chemical potential at
which the grand-canonical number equals `N = (2/3) A (k_B T_F)^{3/2}`. -/
theorem freeGas_fixedNumber_exists (A kB TF : ℝ) (hA : 0 < A) (hkB : 0 < kB) (hTF : 0 < TF) :
    ∀ T > 0, ∃ μ, freeGasNumber A kB T μ = A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ) := by
  sorry

/-- **Sommerfeld heat capacity of the free electron gas.** Let the 3D free electron gas with
density of states `A √ε` be held at the fixed particle number `N = (2/3) A (k_B T_F)^{3/2}` by a
chemical potential `μ(T)` (any choice with `N(T, μ(T)) = N` for `T > 0`). Then the energy
`E(T) = E(T, μ(T))` is differentiable at every `T > 0`, with
`dE/dT = N k_B (5/2 F_{3/2}(η)/F_{1/2}(η) − 9/2 F_{1/2}(η)/F_{−1/2}(η))`, `η = μ(T)/(k_B T)`, and
the heat capacity is linear at low temperature: `(dE/dT) / (N (π²/2) k_B T/T_F) → 1` as
`T → 0⁺`. -/
theorem sommerfeld_heat_capacity (A kB TF : ℝ) (hA : 0 < A) (hkB : 0 < kB) (hTF : 0 < TF)
    (μ : ℝ → ℝ)
    (hN : ∀ T > 0, freeGasNumber A kB T (μ T) = A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ)) :
    (∀ T > 0, HasDerivAt (fun t => freeGasEnergy A kB t (μ t))
      (A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ) * kB *
        (5 / 2 * fermi (3 / 2) (μ T / (kB * T)) /
            fermi (1 / 2) (μ T / (kB * T)) -
          9 / 2 * fermi (1 / 2) (μ T / (kB * T)) /
            fermi (-1 / 2) (μ T / (kB * T)))) T) ∧
    Tendsto (fun T => deriv (fun t => freeGasEnergy A kB t (μ t)) T /
        (A * (2 / 3) * (kB * TF) ^ (3 / 2 : ℝ) * (Real.pi ^ 2 / 2 * kB * T / TF)))
      (𝓝[>] 0) (𝓝 1) := by
  sorry

end Coelestis.CondensedMatter
