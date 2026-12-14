import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DD-11 · Arrhenius form of vacancy self-diffusion (statement)

**Theory.** In a monatomic crystal where atoms move only by exchanging with a vacancy, the
self-diffusion coefficient is `D = (1/6) f a² z c_v w` (Zener's form). Here `c_v` is the equilibrium
vacancy site fraction and `w` is the rate of exchange with a given neighbouring vacancy. If both
are thermally activated, `c_v = e^{S_f/k} e^{−H_f/kT}` and `w = ν e^{S_m/k} e^{−H_m/kT}`, then
`D = D₀ e^{−Q/kT}` with activation energy `Q = H_f + H_m` and pre-exponential factor
`D₀ = (1/6) f a² z ν e^{(S_f+S_m)/k}`. Consequently `ln D` is affine in `1/T` with slope `−Q/k`, so
the slope of an Arrhenius plot through any two temperatures recovers `Q`.

**Setting and geometric-factor convention.** Cubic Bravais lattice, three dimensions.
`a` is the *jump distance* (nearest-neighbour distance), not the cubic lattice parameter; `z` is
the number of nearest-neighbour sites (fcc `z = 12`, bcc `z = 8`, simple cubic `z = 6`); `f` is
the tracer correlation factor (fcc `f ≈ 0.781`), taken as a given number. The factor `1/6 = 1/(2d)`
with `d = 3` comes from the Einstein relation `⟨R²⟩ = 6 D t` for isotropic cubic diffusion with
total tracer jump rate `Γ = z c_v w`. For fcc with lattice parameter `a₀`, `a = a₀/√2` and
`D = f a₀² c_v w`.

**Assumptions** (explicit): `c_v` and `w` have exactly the Arrhenius forms above, with
temperature-independent `S_f, H_f, S_m, H_m, ν`; the identity `D = D₀ e^{−Q/kT}` is pure algebra
and needs no hypothesis. The logarithmic statements assume `f > 0`, `a ≠ 0`, `z > 0`, `ν > 0` (so
`D₀ > 0`) and, for the slope, two distinct temperatures (positivity of `T` is
not needed for the algebra). The Boltzmann constant `kB`
appears only as a divisor; it is not required to be positive.

**Not covered.** The derivation of `D = (1/6) f a² Γ` from a lattice random walk (DD-05) or
of the value of `f` (DD-10); the derivation of `c_v` (DD-03, here only its Arrhenius
form, with `g_f = H_f − T S_f` and the dilute approximation `c_v ≈ e^{−g_f/kT}`); the derivation of
`ν e^{S_m/k}` from harmonic transition-state theory (DD-14); divacancies, curvature of Arrhenius
plots, temperature-dependent enthalpies, non-cubic lattices and alloys.

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/DefectsDiffusion/VacancySelfDiffusion.lean` under the same names.
-/

namespace Coelestis.DefectsDiffusion

set_option autoImplicit false

/-- Equilibrium vacancy site fraction `c_v = e^{S_f/k} e^{−H_f/kT}` with formation entropy `Sf`,
formation enthalpy `Hf`, Boltzmann constant `kB` and temperature `T`. -/
noncomputable def arrheniusVacancyFraction (kB T Sf Hf : ℝ) : ℝ :=
  Real.exp (Sf / kB) * Real.exp (-Hf / (kB * T))

/-- Vacancy–atom exchange rate per neighbouring pair `w = ν e^{S_m/k} e^{−H_m/kT}` with attempt
frequency `ν`, migration entropy `Sm` and migration enthalpy `Hm`. -/
noncomputable def vacancyExchangeRate (kB T ν Sm Hm : ℝ) : ℝ :=
  ν * Real.exp (Sm / kB) * Real.exp (-Hm / (kB * T))

/-- Vacancy self-diffusivity of a cubic lattice,
`D = (1/6) f a² z c_v w`, with correlation factor `f`, jump distance `a` and `z` nearest-neighbour
sites to which an atom can jump. -/
noncomputable def vacancySelfDiffusivity (f a : ℝ) (z : ℕ) (ν kB T Sf Hf Sm Hm : ℝ) : ℝ :=
  (1 / 6) * f * a ^ 2 * z * arrheniusVacancyFraction kB T Sf Hf * vacancyExchangeRate kB T ν Sm Hm

/-- Pre-exponential factor `D₀ = (1/6) f a² z ν e^{(S_f+S_m)/k}`. -/
noncomputable def vacancyDiffusionPrefactor (f a : ℝ) (z : ℕ) (ν kB Sf Sm : ℝ) : ℝ :=
  (1 / 6) * f * a ^ 2 * z * ν * Real.exp ((Sf + Sm) / kB)

/-- Activation energy of vacancy self-diffusion `Q = H_f + H_m`. -/
def vacancyActivationEnergy (Hf Hm : ℝ) : ℝ := Hf + Hm

/-- **Arrhenius form.** `D = D₀ e^{−Q/kT}` with `Q = H_f + H_m` and
`D₀ = (1/6) f a² z ν e^{(S_f+S_m)/k}`. -/
theorem vacancySelfDiffusivity_eq_arrhenius (f a : ℝ) (z : ℕ) (ν kB T Sf Hf Sm Hm : ℝ) :
    vacancySelfDiffusivity f a z ν kB T Sf Hf Sm Hm =
      vacancyDiffusionPrefactor f a z ν kB Sf Sm *
        Real.exp (-vacancyActivationEnergy Hf Hm / (kB * T)) := by
  sorry

/-- **Arrhenius plot.** For positive `f`, `z`, `ν` and nonzero `a`,
`ln D = ln D₀ − (Q/k) · (1/T)`: `ln D` is affine in `1/T` with slope `−Q/k`. -/
theorem log_vacancySelfDiffusivity {f a : ℝ} {z : ℕ} {ν : ℝ} (kB T Sf Hf Sm Hm : ℝ)
    (hf : 0 < f) (ha : a ≠ 0) (hz : 0 < z) (hν : 0 < ν) :
    Real.log (vacancySelfDiffusivity f a z ν kB T Sf Hf Sm Hm) =
      Real.log (vacancyDiffusionPrefactor f a z ν kB Sf Sm) -
        vacancyActivationEnergy Hf Hm / kB * T⁻¹ := by
  sorry

/-- **The Arrhenius slope recovers `Q`.** Between two distinct temperatures,
`(ln D(T₁) − ln D(T₂)) / (1/T₁ − 1/T₂) = −Q/k`. -/
theorem arrheniusSlope_vacancySelfDiffusivity {f a : ℝ} {z : ℕ} {ν : ℝ} (kB Sf Hf Sm Hm : ℝ)
    {T₁ T₂ : ℝ} (hf : 0 < f) (ha : a ≠ 0) (hz : 0 < z) (hν : 0 < ν)
    (hT : T₁ ≠ T₂) :
    (Real.log (vacancySelfDiffusivity f a z ν kB T₁ Sf Hf Sm Hm) -
        Real.log (vacancySelfDiffusivity f a z ν kB T₂ Sf Hf Sm Hm)) / (T₁⁻¹ - T₂⁻¹) =
      -(vacancyActivationEnergy Hf Hm / kB) := by
  sorry

end Coelestis.DefectsDiffusion
