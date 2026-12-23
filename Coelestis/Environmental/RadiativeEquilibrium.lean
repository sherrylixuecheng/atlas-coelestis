import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# EG-11 · Planetary radiative equilibrium and the one-layer greenhouse model

A planet of radius `r` intercepts sunlight of flux `S` (the solar constant at its orbit) over its
cross-section `π r²`, reflects the fraction `a` (Bond albedo) and re-emits thermal radiation as a
black body from its whole surface `4 π r²`. Per unit surface area the balance is

  `σ T⁴ = S (1 − a) / 4`,

where `σ > 0` is the Stefan–Boltzmann constant. Its unique non-negative solution is the
effective (radiative-equilibrium) temperature `T_e = [S (1 − a) / (4 σ)]^{1/4}`.

**One-layer greenhouse model.** An atmospheric layer is transparent to sunlight and absorbs and
emits all thermal radiation (emissivity 1) at a single temperature `T_a`; the surface, at
temperature `T_s`, is a black body in the thermal infrared. Radiative balance at the top of the
atmosphere is `σ T_a⁴ = S (1 − a) / 4` and at the surface `S (1 − a) / 4 + σ T_a⁴ = σ T_s⁴`.
Then `T_a = T_e` and `T_s = 2^{1/4} T_e`.

**Results.**
* `radiativeBalance_iff`: for `T ≥ 0`, the balance holds iff `T = T_e`.
* `equilibriumTemperature_pos`: `T_e > 0` for albedo `a < 1`.
* `equilibriumTemperature_strictAntiOn`: `T_e` is strictly decreasing in the albedo on `[0, 1]`.
* `oneLayerGreenhouse`: the one-layer model gives `T_a = T_e` and `T_s = 2^{1/4} T_e`.

**Version.** Zero-dimensional global mean: uniform temperature over the sphere (fast rotation,
efficient heat redistribution), black-body thermal emission, no internal heat source, steady state.
`S`, `σ` and `a` are parameters with explicit hypotheses `0 < S`, `0 < σ`, `0 ≤ a < 1`
(`a ≤ 1` for the monotonicity statement); no numerical values are fixed.

**Not covered:** latitude-dependent or tidally locked energy balance, emissivity `ε < 1` and the
grey-layer formula `T_s = [2/(2 − ε)]^{1/4} T_e`, the `n`-layer model `T_s = (n + 1)^{1/4} T_e`,
shortwave absorption in the atmosphere, convection and lapse rates, time-dependent heat capacity,
stability of the equilibrium, and the logarithmic CO₂ forcing law (EG-08).

Proof sketch: for `T ≥ 0` and `y = S (1 − a)/(4σ) > 0`, `σ T⁴ = S (1 − a)/4 ⟺ T⁴ = y ⟺ T = y^{1/4}`
by injectivity of `t ↦ t⁴` on `[0, ∞)`. Monotonicity: `a ↦ S (1 − a)/(4σ)` is strictly decreasing
and `y ↦ y^{1/4}` strictly increasing on `[0, ∞)`. Greenhouse: substitute the top-of-atmosphere
balance into the surface balance to get `T_s⁴ = 2 T_e⁴`.

Catalogue id: not yet assigned (direction 30, Environmental). Statement drafted and proof
written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Environmental

/-- Globally averaged absorbed solar flux per unit surface area, `S (1 − a) / 4`, for solar
constant `S` and Bond albedo `a`. -/
noncomputable def absorbedSolarFlux (S a : ℝ) : ℝ :=
  S * (1 - a) / 4

/-- Black-body thermal flux `σ T⁴` emitted per unit area at temperature `T`. -/
def blackBodyFlux (σ T : ℝ) : ℝ :=
  σ * T ^ 4

/-- Effective (radiative-equilibrium) temperature `T_e = [S (1 − a) / (4 σ)]^{1/4}`. -/
noncomputable def equilibriumTemperature (S a σ : ℝ) : ℝ :=
  (S * (1 - a) / (4 * σ)) ^ (1 / 4 : ℝ)

/-- The fourth power of the effective temperature is `S (1 − a) / (4 σ)`. -/
private lemma equilibriumTemperature_pow_four {S a σ : ℝ} (hS : 0 < S) (hσ : 0 < σ)
    (hAlbedo : a < 1) :
    equilibriumTemperature S a σ ^ 4 = S * (1 - a) / (4 * σ) := by
  have hy : 0 ≤ S * (1 - a) / (4 * σ) :=
    div_nonneg (mul_nonneg hS.le (by linarith)) (mul_pos four_pos hσ).le
  unfold equilibriumTemperature
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
  norm_num

private lemma equilibriumTemperature_nonneg (S a σ : ℝ) (hS : 0 < S) (hσ : 0 < σ)
    (hAlbedo : a < 1) : 0 ≤ equilibriumTemperature S a σ :=
  Real.rpow_nonneg (div_nonneg (mul_nonneg hS.le (by linarith)) (mul_pos four_pos hσ).le) _

/-- For a non-negative temperature, black-body emission balances the absorbed solar flux
exactly when the temperature is the effective temperature `T_e`. -/
theorem radiativeBalance_iff {S a σ T : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hAlbedo : a < 1)
    (hT : 0 ≤ T) :
    blackBodyFlux σ T = absorbedSolarFlux S a ↔ T = equilibriumTemperature S a σ := by
  have h4σ : (4 * σ) ≠ 0 := (mul_pos four_pos hσ).ne'
  have hTe4 := equilibriumTemperature_pow_four hS hσ hAlbedo
  have hTe0 := equilibriumTemperature_nonneg S a σ hS hσ hAlbedo
  unfold blackBodyFlux absorbedSolarFlux
  constructor
  · intro h
    have hT4 : T ^ 4 = S * (1 - a) / (4 * σ) := by
      rw [eq_div_iff h4σ]
      linear_combination 4 * h
    exact (pow_left_inj₀ hT hTe0 four_ne_zero).mp (hT4.trans hTe4.symm)
  · intro h
    rw [h, hTe4, mul_div_assoc', div_eq_div_iff h4σ four_ne_zero]
    ring

/-- The effective temperature is positive when the albedo is below one. -/
theorem equilibriumTemperature_pos {S a σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hAlbedo : a < 1) :
    0 < equilibriumTemperature S a σ :=
  Real.rpow_pos_of_pos (div_pos (mul_pos hS (by linarith)) (mul_pos four_pos hσ)) _

/-- The effective temperature is strictly decreasing in the albedo on `[0, 1]`. -/
theorem equilibriumTemperature_strictAntiOn {S σ : ℝ} (hS : 0 < S) (hσ : 0 < σ) :
    StrictAntiOn (fun a => equilibriumTemperature S a σ) (Set.Icc 0 1) := by
  intro a _ b hb hab
  show equilibriumTemperature S b σ < equilibriumTemperature S a σ
  unfold equilibriumTemperature
  apply Real.rpow_lt_rpow
  · exact div_nonneg (mul_nonneg hS.le (by linarith [hb.2])) (mul_pos four_pos hσ).le
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hS) (mul_pos four_pos hσ)
  · norm_num

/-- One-layer greenhouse model: with top-of-atmosphere balance `σ T_a⁴ = S (1 − a)/4` and
surface balance `S (1 − a)/4 + σ T_a⁴ = σ T_s⁴` (atmosphere transparent to sunlight, black in
the infrared), the atmosphere sits at `T_e` and the surface at `2^{1/4} T_e`. -/
theorem oneLayerGreenhouse {S a σ Ta Ts : ℝ} (hS : 0 < S) (hσ : 0 < σ) (hAlbedo : a < 1)
    (hTa : 0 ≤ Ta) (hTs : 0 ≤ Ts)
    (hTOA : blackBodyFlux σ Ta = absorbedSolarFlux S a)
    (hSurface : absorbedSolarFlux S a + blackBodyFlux σ Ta = blackBodyFlux σ Ts) :
    Ta = equilibriumTemperature S a σ ∧
      Ts = (2 : ℝ) ^ (1 / 4 : ℝ) * equilibriumTemperature S a σ := by
  refine ⟨(radiativeBalance_iff hS hσ hAlbedo hTa).mp hTOA, ?_⟩
  have h4σ : (4 * σ) ≠ 0 := (mul_pos four_pos hσ).ne'
  have hTe4 := equilibriumTemperature_pow_four hS hσ hAlbedo
  have hTe0 := equilibriumTemperature_nonneg S a σ hS hσ hAlbedo
  have h2 : ((2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  unfold blackBodyFlux absorbedSolarFlux at hTOA hSurface
  have hTs4 : Ts ^ 4 = 2 * (S * (1 - a) / (4 * σ)) := by
    rw [← mul_div_assoc, eq_div_iff h4σ]
    linear_combination (-4) * hSurface + 4 * hTOA
  have hRHS : ((2 : ℝ) ^ (1 / 4 : ℝ) * equilibriumTemperature S a σ) ^ 4 =
      2 * (S * (1 - a) / (4 * σ)) := by
    rw [mul_pow, h2, hTe4]
  exact (pow_left_inj₀ hTs (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hTe0)
    four_ne_zero).mp (hTs4.trans hRHS.symm)

end Coelestis.Environmental
