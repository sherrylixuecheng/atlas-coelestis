import Coelestis.Astrophysics.EddingtonGreyAtmosphere
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false

/-!
# AC-44 · Tests for the Eddington grey atmosphere

Non-vacuity: the profile `H ≡ 1`, `J(τ) = S(τ) = 3τ + 2`, `K(τ) = τ + 2/3` satisfies the moment
equations, radiative equilibrium, the Eddington closure and the surface condition `J(0) = 2H(0)`.
With `σ = 1`, `T(τ) = (π(3τ + 2))^{1/4}` and `T_eff = (4π)^{1/4}` it also satisfies LTE and the
flux condition, so every hypothesis of `eddington_temperature` holds jointly.

Known answers: on this profile `J(1) = 5` (independently, `3τ + 2` at `τ = 1`); the surface
temperature satisfies `T(0)⁴ = T_eff⁴/2 = 2π`; and `T(2/3) = T_eff`.
-/

namespace Coelestis.Astrophysics.Test.EddingtonGreyAtmosphere

open Real Set Coelestis.Astrophysics

/-- Witness mean intensity (also the source function): `J(τ) = 3τ + 2`. -/
private noncomputable def Jw (τ : ℝ) : ℝ := 3 * τ + 2

/-- Witness Eddington flux: `H ≡ 1`. -/
private noncomputable def Hw (_ : ℝ) : ℝ := 1

/-- Witness second moment: `K(τ) = τ + 2/3`. -/
private noncomputable def Kw (τ : ℝ) : ℝ := τ + 2 / 3

/-- Witness temperature with `σ = 1`: `T(τ) = (π(3τ + 2))^{1/4}`. -/
private noncomputable def Tw (τ : ℝ) : ℝ := (π * (3 * τ + 2)) ^ ((4 : ℕ)⁻¹ : ℝ)

/-- Witness effective temperature with `σ = 1`: `T_eff = (4π)^{1/4}`. -/
private noncomputable def Teffw : ℝ := (4 * π) ^ ((4 : ℕ)⁻¹ : ℝ)

private lemma fourthRoot_pow (x : ℝ) (hx : 0 ≤ x) : (x ^ ((4 : ℕ)⁻¹ : ℝ)) ^ 4 = x :=
  Real.rpow_inv_natCast_pow hx (by norm_num)

private lemma w_flux (τ : ℝ) (_ : 0 ≤ τ) : HasDerivWithinAt Hw (Jw τ - Jw τ) (Ici 0) τ := by
  rw [sub_self]
  exact hasDerivWithinAt_const τ (Ici (0 : ℝ)) (1 : ℝ)

private lemma w_K (τ : ℝ) (_ : 0 ≤ τ) : HasDerivWithinAt Kw (Hw τ) (Ici 0) τ :=
  ((hasDerivAt_id' (x := τ)).add_const (2 / 3 : ℝ)).hasDerivWithinAt

private lemma w_closure (τ : ℝ) (_ : 0 ≤ τ) : Kw τ = Jw τ / 3 := by
  unfold Kw Jw
  ring

private lemma w_surface : Jw 0 = 2 * Hw 0 := by
  unfold Jw Hw
  norm_num

private lemma w_LTE (τ : ℝ) (hτ : 0 ≤ τ) : π * Jw τ = 1 * Tw τ ^ 4 := by
  unfold Jw Tw
  rw [fourthRoot_pow _ (mul_nonneg Real.pi_pos.le (by linarith))]
  ring

private lemma w_fluxTeff : 4 * π * Hw 0 = 1 * Teffw ^ 4 := by
  unfold Hw Teffw
  rw [fourthRoot_pow _ (by positivity)]
  ring

/-- Known answer: the theorem gives `J(1) = 3 H(0) (1 + 2/3) = 5`, matching `3 · 1 + 2`. -/
example : Jw 1 = 5 := by
  rw [eddington_meanIntensity Jw Jw Hw Kw w_flux w_K (fun _ _ => rfl) w_closure w_surface
    (τ := 1) (by norm_num)]
  unfold Hw
  norm_num

/-- All hypotheses of the temperature law hold jointly; known surface value
`T(0)⁴ = T_eff⁴ / 2 = 2π`. -/
example : Tw 0 ^ 4 = 2 * π := by
  rw [eddington_surface_temperature Jw Jw Hw Kw Tw 1 Teffw w_flux w_K (fun _ _ => rfl) w_closure
    w_surface one_pos w_LTE w_fluxTeff]
  unfold Teffw
  rw [fourthRoot_pow _ (by positivity)]
  ring

/-- The photosphere of the witness atmosphere: `T(2/3) = T_eff`. -/
example : Tw (2 / 3) = Teffw :=
  eddington_effective_depth Jw Jw Hw Kw Tw 1 Teffw w_flux w_K (fun _ _ => rfl) w_closure
    w_surface one_pos w_LTE w_fluxTeff (by unfold Tw; positivity) (by unfold Teffw; positivity)

end Coelestis.Astrophysics.Test.EddingtonGreyAtmosphere
