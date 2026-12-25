import Coelestis.Thermodynamics.HessLaw
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kirchhoff's law from species heat capacities, differential and integrated (TH-19 extension)

**Theory.** At fixed pressure each species `i` has a molar enthalpy `H i T` whose temperature
derivative is its molar heat capacity, `dH_i/dT = C_p,i(T)`. For a reaction with fixed signed
stoichiometric coefficients `ν` the reaction enthalpy is `Δ_rH(T) = Σᵢ νᵢ H_i(T)`
(`reactionEnthalpy` of TH-41) and the reaction heat-capacity change is
`Δ_rC_p(T) = Σᵢ νᵢ C_p,i(T)` (`reactionHeatCapacity`). Then

* `dΔ_rH/dT = Δ_rC_p` (`reactionEnthalpy_hasDerivAt`, Kirchhoff's law in differential form);
* `Δ_rH(T₂) = Δ_rH(T₁) + ∫_{T₁}^{T₂} Δ_rC_p(T) dT` (`kirchhoff_integrated`);
* for temperature-independent heat capacities, `Δ_rH(T₂) = Δ_rH(T₁) + Δ_rC_p (T₂ − T₁)`
  (`kirchhoff_constant_cp`).

**Setting and assumptions.** A finite species set `ι`, real (possibly fractional) stoichiometric
coefficients `ν`, species enthalpies `H : ι → ℝ → ℝ` and heat capacities `Cp : ι → ℝ → ℝ`.
For the differential law each `H i` has derivative `Cp i T` at the temperature `T`
(`hSpecies`). For the integrated law this holds at every temperature of the closed interval
between `T₁` and `T₂` (either order) and each `Cp i` is interval integrable there (`hInt`);
no functional form (Maier–Kelley or other) is assumed.

**Version.** Fixed stoichiometry at fixed pressure, any heat-capacity profiles. Compared with
an integer-coefficient, derivative-only version, the coefficients are real, the heat capacities
depend on temperature, the reaction enthalpy is TH-41's `reactionEnthalpy`, and the integrated
form is derived instead of assumed (the imported TH-19 propositions take `dΔ_rH/dT = Δ_rC_p`
as a hypothesis).

**Not covered.** Phase changes inside the temperature range (latent heats; a species enthalpy is
then not differentiable), temperature-dependent stoichiometry, pressure dependence and
non-ideal mixing.

**Proof sketch.** Differentiate the finite sum term by term; then apply the fundamental theorem
of calculus to `Δ_rH`, whose derivative `Δ_rC_p` is a finite sum of interval-integrable
functions.

Catalogue: extension of TH-19 (builds on TH-41's `reactionEnthalpy`). Written by Claude Opus 5.5
medium.
-/

set_option autoImplicit false

namespace Coelestis.Thermodynamics

/-- Reaction heat-capacity change `Δ_rC_p = Σᵢ νᵢ C_p,i` of the signed stoichiometry `ν`. -/
def reactionHeatCapacity {ι : Type*} [Fintype ι] (Cp : ι → ℝ) (ν : ι → ℝ) : ℝ :=
  ∑ i, ν i * Cp i

/-- **Kirchhoff's law (differential form)** from species heat capacities:
`dΔ_rH/dT = Δ_rC_p(T)`. -/
theorem reactionEnthalpy_hasDerivAt {ι : Type*} [Fintype ι] (ν : ι → ℝ) (H Cp : ι → ℝ → ℝ)
    (T : ℝ) (hSpecies : ∀ i, HasDerivAt (H i) (Cp i T) T) :
    HasDerivAt (fun t => reactionEnthalpy (fun i => H i t) ν)
      (reactionHeatCapacity (fun i => Cp i T) ν) T := by
  simp only [reactionEnthalpy, reactionHeatCapacity]
  exact HasDerivAt.fun_sum (u := Finset.univ) (A := fun i t => ν i * H i t)
    (A' := fun i => ν i * Cp i T) (fun i _ => (hSpecies i).const_mul (ν i))

/-- **Kirchhoff's law (integrated form)**: `Δ_rH(T₂) = Δ_rH(T₁) + ∫_{T₁}^{T₂} Δ_rC_p(T) dT`. -/
theorem kirchhoff_integrated {ι : Type*} [Fintype ι] (ν : ι → ℝ) (H Cp : ι → ℝ → ℝ)
    {T₁ T₂ : ℝ} (hSpecies : ∀ i, ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt (H i) (Cp i T) T)
    (hInt : ∀ i, IntervalIntegrable (Cp i) MeasureTheory.volume T₁ T₂) :
    reactionEnthalpy (fun i => H i T₂) ν =
      reactionEnthalpy (fun i => H i T₁) ν +
        ∫ T in T₁..T₂, reactionHeatCapacity (fun i => Cp i T) ν := by
  have hderiv : ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt (fun t => reactionEnthalpy (fun i => H i t) ν)
      (reactionHeatCapacity (fun i => Cp i T) ν) T :=
    fun T hT => reactionEnthalpy_hasDerivAt ν H Cp T (fun i => hSpecies i T hT)
  have hfun : (fun T => reactionHeatCapacity (fun i => Cp i T) ν) =
      ∑ i, fun T => ν i * Cp i T := by
    funext T
    simp only [reactionHeatCapacity, Finset.sum_apply]
  have hIntSum : IntervalIntegrable (fun T => reactionHeatCapacity (fun i => Cp i T) ν)
      MeasureTheory.volume T₁ T₂ := by
    rw [hfun]
    exact IntervalIntegrable.sum Finset.univ fun i _ => (hInt i).const_mul (ν i)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hIntSum
  rw [h]
  ring

/-- **Kirchhoff's law with constant heat capacities**:
`Δ_rH(T₂) = Δ_rH(T₁) + Δ_rC_p (T₂ − T₁)`. -/
theorem kirchhoff_constant_cp {ι : Type*} [Fintype ι] (ν : ι → ℝ) (H : ι → ℝ → ℝ)
    (Cp : ι → ℝ) {T₁ T₂ : ℝ} (hSpecies : ∀ i, ∀ T ∈ Set.uIcc T₁ T₂, HasDerivAt (H i) (Cp i) T) :
    reactionEnthalpy (fun i => H i T₂) ν =
      reactionEnthalpy (fun i => H i T₁) ν + reactionHeatCapacity Cp ν * (T₂ - T₁) := by
  have h := kirchhoff_integrated ν H (fun i _ => Cp i) hSpecies
    (fun _ => intervalIntegrable_const)
  rw [h, intervalIntegral.integral_const, smul_eq_mul]
  ring

end Coelestis.Thermodynamics
