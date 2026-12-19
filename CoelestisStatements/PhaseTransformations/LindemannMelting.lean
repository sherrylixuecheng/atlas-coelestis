import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# PT-15 · Lindemann melting criterion, Einstein-oscillator version (statement)

**Theory.** (Lindemann 1910.) Each atom of a solid is modelled as an independent classical
isotropic three-dimensional harmonic oscillator of mass `M` and angular frequency `ω` (Einstein
model), potential `V(r) = M ω² |r|² / 2`, in thermal equilibrium at temperature `T` (Boltzmann
constant `k`). The solid melts when the root-mean-square displacement `u(T) = √⟨|r|²⟩` reaches a
fixed fraction `c` (the Lindemann ratio, an empirical input) of the interatomic spacing `a`.

**Setting and assumptions.** Real numbers; `M, ω, k > 0` and `c, a > 0` are explicit hypotheses.
Thermal averages are Boltzmann averages of the classical position distribution
`∝ exp(−V/(k T))`, defined as ratios of Lebesgue (Bochner) integrals: over `ℝ` for one Cartesian
direction (`meanSquare1D`) and over `ℝ × ℝ × ℝ` with the product Lebesgue measure for the
isotropic oscillator (`meanSquare3D`); these are only claimed for `T > 0`. The momentum part of the
Boltzmann distribution factorizes off and does not enter `⟨|r|²⟩`. `rmsDisplacement M ω k T` is the
closed form `√(3 k T / (M ω²))`.

**Results.**
* Gaussian second moment `∫ x² e^{−b x²} / ∫ e^{−b x²} = 1/(2b)` for `b > 0`;
* equipartition, derived: `⟨x²⟩ = k T / (M ω²)` per direction and `⟨|r|²⟩ = 3 k T / (M ω²)` in
  three dimensions, so `u(T) = √⟨|r|²⟩` for `T > 0`;
* `u(0) = 0`, `u` is strictly increasing on `T ≥ 0`, and `u(T) → ∞`;
* Lindemann criterion: `T_m = c² M ω² a² / (3 k)` is the unique `T > 0` with `u(T) = c a`, and for
  `T ≥ 0`, `u(T) < c a ↔ T < T_m`;
* Einstein-temperature form: with `Θ_E = ħ ω / k`, `T_m = c² M k Θ_E² a² / (3 ħ²)`.

**Not covered.** Quantum (zero-point) fluctuations, the Debye-model form with `Θ_D`, anharmonicity,
correlated atomic motion, any derivation or value of the Lindemann ratio `c`, and any thermodynamic
account of melting (equality of free energies of solid and liquid).

Catalogue id: PT-15.
-/

namespace Coelestis.PhaseTransformations

open Real MeasureTheory Filter Topology Set

/-! ### Equipartition from the Boltzmann distribution -/

/-- One-dimensional Boltzmann weight `exp(−V(x)/(k T))` of a classical harmonic oscillator with
potential `V(x) = M ω² x² / 2`. -/
noncomputable def oscWeight (M ω k T x : ℝ) : ℝ := exp (-(M * ω ^ 2 * x ^ 2 / 2) / (k * T))

/-- Thermal mean of `x²` in the Boltzmann (Gaussian) distribution of one Cartesian direction:
`∫ x² e^{−V/kT} dx / ∫ e^{−V/kT} dx`. -/
noncomputable def meanSquare1D (M ω k T : ℝ) : ℝ :=
  (∫ x, x ^ 2 * oscWeight M ω k T x) / ∫ x, oscWeight M ω k T x

/-- Boltzmann weight `exp(−V(r)/(k T))` of a classical isotropic three-dimensional harmonic
oscillator, `V(r) = M ω² |r|² / 2`, `r = (x, y, z) ∈ ℝ × ℝ × ℝ`. -/
noncomputable def oscWeight3 (M ω k T : ℝ) (r : ℝ × ℝ × ℝ) : ℝ :=
  exp (-(M * ω ^ 2 * (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) / 2) / (k * T))

/-- Thermal mean square displacement `⟨|r|²⟩ = ∫ |r|² e^{−V/kT} d³r / ∫ e^{−V/kT} d³r` of the
isotropic three-dimensional oscillator (Lebesgue measure on `ℝ × ℝ × ℝ`). -/
noncomputable def meanSquare3D (M ω k T : ℝ) : ℝ :=
  (∫ r, (r.1 ^ 2 + r.2.1 ^ 2 + r.2.2 ^ 2) * oscWeight3 M ω k T r) / ∫ r, oscWeight3 M ω k T r

/-- **Gaussian second moment.** For `b > 0`, `∫ x² e^{−b x²} dx / ∫ e^{−b x²} dx = 1/(2b)`. -/
theorem gaussian_second_moment {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * exp (-b * x ^ 2)) / (∫ x : ℝ, exp (-b * x ^ 2)) = 1 / (2 * b) := by
  sorry

/-- **Equipartition per Cartesian direction.** For `M, ω, k, T > 0` the Boltzmann distribution of
`V = M ω² x² / 2` has `⟨x²⟩ = k T / (M ω²)`, i.e. `⟨V⟩ = k T / 2`. -/
theorem meanSquare1D_eq {M ω k T : ℝ} (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) (hT : 0 < T) :
    meanSquare1D M ω k T = k * T / (M * ω ^ 2) := by
  sorry

/-- **Equipartition for the isotropic three-dimensional oscillator.** For `M, ω, k, T > 0` the
Boltzmann distribution `∝ exp(−M ω² |r|² / (2 k T))` on `ℝ³` has `⟨|r|²⟩ = 3 k T / (M ω²)`. -/
theorem meanSquare3D_eq {M ω k T : ℝ} (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) (hT : 0 < T) :
    meanSquare3D M ω k T = 3 * k * T / (M * ω ^ 2) := by
  sorry

/-! ### Root-mean-square displacement -/

/-- Classical rms displacement `u(T) = √(3 k T / (M ω²))` of an Einstein oscillator. -/
noncomputable def rmsDisplacement (M ω k T : ℝ) : ℝ := √(3 * k * T / (M * ω ^ 2))

/-- For `T > 0` the rms displacement is the square root of the Boltzmann mean square
displacement `⟨|r|²⟩`. -/
theorem rmsDisplacement_eq_sqrt_meanSquare3D {M ω k T : ℝ} (hM : 0 < M) (hω : 0 < ω)
    (hk : 0 < k) (hT : 0 < T) :
    rmsDisplacement M ω k T = √(meanSquare3D M ω k T) := by
  sorry

/-- `u(0) = 0`. -/
theorem rmsDisplacement_zero (M ω k : ℝ) : rmsDisplacement M ω k 0 = 0 := by
  sorry

/-- `u(T)` is strictly increasing in `T ≥ 0`. -/
theorem rmsDisplacement_strictMonoOn {M ω k : ℝ} (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) :
    StrictMonoOn (rmsDisplacement M ω k) (Ici 0) := by
  sorry

/-- `u(T) → ∞` as `T → ∞`. -/
theorem tendsto_rmsDisplacement_atTop {M ω k : ℝ} (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) :
    Tendsto (rmsDisplacement M ω k) atTop atTop := by
  sorry

/-! ### Lindemann criterion -/

/-- Lindemann melting temperature `T_m = c² M ω² a² / (3 k)`. -/
noncomputable def lindemannTemperature (c a M ω k : ℝ) : ℝ := c ^ 2 * M * ω ^ 2 * a ^ 2 / (3 * k)

/-- The Lindemann temperature is positive. -/
theorem lindemannTemperature_pos {c a M ω k : ℝ} (hc : 0 < c) (ha : 0 < a) (hM : 0 < M)
    (hω : 0 < ω) (hk : 0 < k) : 0 < lindemannTemperature c a M ω k := by
  sorry

/-- At `T_m` the rms displacement equals the fraction `c` of the spacing `a`. -/
theorem rmsDisplacement_lindemannTemperature {c a M ω k : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) :
    rmsDisplacement M ω k (lindemannTemperature c a M ω k) = c * a := by
  sorry

/-- Any temperature `T ≥ 0` at which the rms displacement reaches `c a` is
`T_m = c² M ω² a² / (3 k)`. -/
theorem eq_lindemannTemperature_of_rmsDisplacement_eq {c a M ω k T : ℝ} (hc : 0 < c)
    (ha : 0 < a) (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) (hT : 0 ≤ T)
    (hu : rmsDisplacement M ω k T = c * a) :
    T = lindemannTemperature c a M ω k := by
  sorry

/-- **Lindemann criterion.** There is exactly one temperature `T > 0` at which the rms
displacement reaches `c a` (it is `T_m`, by `rmsDisplacement_lindemannTemperature`). -/
theorem existsUnique_lindemannTemperature {c a M ω k : ℝ} (hc : 0 < c) (ha : 0 < a)
    (hM : 0 < M) (hω : 0 < ω) (hk : 0 < k) :
    ∃! T : ℝ, 0 < T ∧ rmsDisplacement M ω k T = c * a := by
  sorry

/-- **Solid below, melted at and above `T_m`.** For `T ≥ 0`, `u(T) < c a ↔ T < T_m`. -/
theorem rmsDisplacement_lt_iff {c a M ω k T : ℝ} (hc : 0 < c) (ha : 0 < a) (hM : 0 < M)
    (hω : 0 < ω) (hk : 0 < k) (hT : 0 ≤ T) :
    rmsDisplacement M ω k T < c * a ↔ T < lindemannTemperature c a M ω k := by
  sorry

/-! ### Einstein-temperature form -/

/-- Einstein temperature `Θ_E = ħ ω / k`. -/
noncomputable def einsteinTemperature (ħ ω k : ℝ) : ℝ := ħ * ω / k

/-- With `ω = k Θ_E / ħ`, `T_m = c² M k Θ_E² a² / (3 ħ²)`. -/
theorem lindemannTemperature_eq_einstein {c a M ω k ħ : ℝ} (hk : k ≠ 0) (hħ : ħ ≠ 0) :
    lindemannTemperature c a M ω k =
      c ^ 2 * M * k * einsteinTemperature ħ ω k ^ 2 * a ^ 2 / (3 * ħ ^ 2) := by
  sorry

end Coelestis.PhaseTransformations
