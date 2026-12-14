import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# DD-11 · Arrhenius form of vacancy self-diffusion (proof)

Proofs of the statements in `CoelestisStatements/DefectsDiffusion/VacancySelfDiffusion.lean`, under
the same names. Catalogue id DD-11.

Convention (as in the statement file): `D = (1/6) f a² z c_v w` on a cubic lattice, with `a` the
jump (nearest-neighbour) distance, `z` the number of nearest-neighbour sites (fcc `z = 12`) and
`f` the tracer correlation factor; `c_v = e^{S_f/k} e^{−H_f/kT}`, `w = ν e^{S_m/k} e^{−H_m/kT}`.

**Proof sketch.** Collect the exponentials with `e^x e^y = e^{x+y}`:
`e^{S_f/k} e^{S_m/k} = e^{(S_f+S_m)/k}` and `e^{−H_f/kT} e^{−H_m/kT} = e^{−(H_f+H_m)/kT}`, which
gives `D = D₀ e^{−Q/kT}` by commutative-ring rearrangement. When `f, z, ν > 0` and `a ≠ 0`,
`D₀ > 0`, so `ln D = ln D₀ − Q/(kT) = ln D₀ − (Q/k) T⁻¹`. Subtracting this at two temperatures
with `T₁⁻¹ ≠ T₂⁻¹` and dividing gives the slope `−Q/k`.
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

/-- `D₀ > 0` when `f`, `z`, `ν` are positive and `a ≠ 0`. -/
private theorem vacancyDiffusionPrefactor_pos {f a : ℝ} {z : ℕ} {ν : ℝ} (kB Sf Sm : ℝ)
    (hf : 0 < f) (ha : a ≠ 0) (hz : 0 < z) (hν : 0 < ν) :
    0 < vacancyDiffusionPrefactor f a z ν kB Sf Sm := by
  unfold vacancyDiffusionPrefactor
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have ha2 : 0 < a ^ 2 := by positivity
  positivity

/-- **Arrhenius form.** `D = D₀ e^{−Q/kT}` with `Q = H_f + H_m` and
`D₀ = (1/6) f a² z ν e^{(S_f+S_m)/k}`. -/
theorem vacancySelfDiffusivity_eq_arrhenius (f a : ℝ) (z : ℕ) (ν kB T Sf Hf Sm Hm : ℝ) :
    vacancySelfDiffusivity f a z ν kB T Sf Hf Sm Hm =
      vacancyDiffusionPrefactor f a z ν kB Sf Sm *
        Real.exp (-vacancyActivationEnergy Hf Hm / (kB * T)) := by
  unfold vacancySelfDiffusivity vacancyDiffusionPrefactor vacancyActivationEnergy
    arrheniusVacancyFraction vacancyExchangeRate
  have hS : Real.exp ((Sf + Sm) / kB) = Real.exp (Sf / kB) * Real.exp (Sm / kB) := by
    rw [← Real.exp_add, add_div]
  have hH : Real.exp (-(Hf + Hm) / (kB * T)) =
      Real.exp (-Hf / (kB * T)) * Real.exp (-Hm / (kB * T)) := by
    rw [← Real.exp_add, neg_add, add_div]
  rw [hS, hH]
  ring

/-- **Arrhenius plot.** For positive `f`, `z`, `ν` and nonzero `a`,
`ln D = ln D₀ − (Q/k) · (1/T)`: `ln D` is affine in `1/T` with slope `−Q/k`. -/
theorem log_vacancySelfDiffusivity {f a : ℝ} {z : ℕ} {ν : ℝ} (kB T Sf Hf Sm Hm : ℝ)
    (hf : 0 < f) (ha : a ≠ 0) (hz : 0 < z) (hν : 0 < ν) :
    Real.log (vacancySelfDiffusivity f a z ν kB T Sf Hf Sm Hm) =
      Real.log (vacancyDiffusionPrefactor f a z ν kB Sf Sm) -
        vacancyActivationEnergy Hf Hm / kB * T⁻¹ := by
  rw [vacancySelfDiffusivity_eq_arrhenius,
    Real.log_mul (vacancyDiffusionPrefactor_pos kB Sf Sm hf ha hz hν).ne' (Real.exp_pos _).ne',
    Real.log_exp]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- **The Arrhenius slope recovers `Q`.** Between two distinct temperatures,
`(ln D(T₁) − ln D(T₂)) / (1/T₁ − 1/T₂) = −Q/k`. -/
theorem arrheniusSlope_vacancySelfDiffusivity {f a : ℝ} {z : ℕ} {ν : ℝ} (kB Sf Hf Sm Hm : ℝ)
    {T₁ T₂ : ℝ} (hf : 0 < f) (ha : a ≠ 0) (hz : 0 < z) (hν : 0 < ν)
    (hT : T₁ ≠ T₂) :
    (Real.log (vacancySelfDiffusivity f a z ν kB T₁ Sf Hf Sm Hm) -
        Real.log (vacancySelfDiffusivity f a z ν kB T₂ Sf Hf Sm Hm)) / (T₁⁻¹ - T₂⁻¹) =
      -(vacancyActivationEnergy Hf Hm / kB) := by
  rw [log_vacancySelfDiffusivity kB T₁ Sf Hf Sm Hm hf ha hz hν,
    log_vacancySelfDiffusivity kB T₂ Sf Hf Sm Hm hf ha hz hν]
  have hinv : T₁⁻¹ - T₂⁻¹ ≠ 0 := by
    rw [sub_ne_zero]
    exact fun h => hT (inv_injective h)
  rw [div_eq_iff hinv]
  ring

end Coelestis.DefectsDiffusion
