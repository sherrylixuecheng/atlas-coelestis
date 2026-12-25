import Coelestis.DefectsDiffusion.WagnerParabolicOxidation

/-!
# Tests for Wagner parabolic oxidation (DD-14 extension)

1. **Known answer**: for `σ_eff ≡ 1` on `[μ₁, μ₂] = [0, 1]` the Wagner integral is `W = 1`, and
   with `Ω = 1` the parabolic rate constant is `k_p = 1`.
2. **The hypotheses can hold together, with growth**: `X(t) = √(1 + 2t)` is continuous on
   `[0, ∞)`, positive, and satisfies `dX/dt = Ω W / X = 1/√(1 + 2t)` for `t > 0`.
3. **Consequence**: for that history the theorem gives `X(4)² − X(0)² = 2 · 1 · 4 = 8`, which
   agrees with the direct value `(1 + 8) − 1 = 8`.
-/

namespace Coelestis.DefectsDiffusion.Test

open Coelestis.DefectsDiffusion Set

/-- Test 1: the Wagner integral of a unit coefficient over `[0, 1]`. -/
private theorem wagnerIntegral_one : wagnerIntegral (fun _ => (1 : ℝ)) 0 1 = 1 := by
  unfold wagnerIntegral
  rw [intervalIntegral.integral_const]
  norm_num

/-- Test 1 (continued): `k_p = Ω W = 1`. -/
example : parabolicRateConstant 1 (fun _ => (1 : ℝ)) 0 1 = 1 := by
  unfold parabolicRateConstant
  rw [wagnerIntegral_one, one_mul]

/-- The parabolic test history `X(t) = √(1 + 2t)`. -/
private noncomputable def testThickness (t : ℝ) : ℝ := Real.sqrt (1 + 2 * t)

private theorem testThickness_cont : ContinuousOn testThickness (Ici 0) := by
  show ContinuousOn (fun t : ℝ => Real.sqrt (1 + 2 * t)) (Ici 0)
  exact Continuous.continuousOn (by fun_prop)

private theorem testThickness_pos : ∀ t : ℝ, 0 < t → 0 < testThickness t := by
  intro t ht
  unfold testThickness
  exact Real.sqrt_pos.mpr (by linarith)

/-- Test 2: the test history obeys the Wagner growth law with `Ω = 1`, `σ_eff ≡ 1`,
`[μ₁, μ₂] = [0, 1]`. -/
private theorem testThickness_growth : ∀ t : ℝ, 0 < t →
    HasDerivAt testThickness
      (1 * wagnerFlux (wagnerIntegral (fun _ => (1 : ℝ)) 0 1) (testThickness t)) t := by
  intro t ht
  have hlin : HasDerivAt (fun y : ℝ => 1 + 2 * y) 2 t := by
    simpa using ((hasDerivAt_id' t).const_mul (2 : ℝ)).const_add (1 : ℝ)
  have hne : (1 : ℝ) + 2 * t ≠ 0 := (by linarith : (0 : ℝ) < 1 + 2 * t).ne'
  have hsq := hlin.sqrt hne
  show HasDerivAt (fun y => Real.sqrt (1 + 2 * y))
    (1 * wagnerFlux (wagnerIntegral (fun _ => (1 : ℝ)) 0 1) (Real.sqrt (1 + 2 * t))) t
  convert hsq using 1
  rw [wagnerIntegral_one, one_mul]
  unfold wagnerFlux
  rw [← div_div, div_self (two_ne_zero : (2 : ℝ) ≠ 0)]

/-- Test 3: the parabolic law for the test history at `t = 4`. -/
example : testThickness 4 ^ 2 - testThickness 0 ^ 2 = 8 := by
  have h := wagner_parabolic_law testThickness_cont testThickness_pos testThickness_growth
    (by norm_num : (0 : ℝ) ≤ 4)
  have hkp : parabolicRateConstant 1 (fun _ => (1 : ℝ)) 0 1 = 1 := by
    unfold parabolicRateConstant
    rw [wagnerIntegral_one, one_mul]
  rw [h, hkp]
  norm_num

/-- Test 3 (independent check): direct evaluation gives the same value. -/
example : testThickness 4 ^ 2 - testThickness 0 ^ 2 = 8 := by
  unfold testThickness
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
  norm_num

end Coelestis.DefectsDiffusion.Test

/-!
## Tests: Wagner's `J = W / X` from a local flux law

Linear profile `μ(x) = x` across a scale of thickness `2` with `σ_eff ≡ 1`: the local flux is `1`
everywhere and the derived integrated flux is `W / X = 2 / 2 = 1`.
-/

set_option autoImplicit false

namespace Coelestis.DefectsDiffusion

open Set

/-- Known answer: the derived flux of the linear profile is `1`. -/
example : (1 : ℝ) = wagnerFlux (wagnerIntegral (fun _ => 1) ((fun x : ℝ => x) 0)
    ((fun x : ℝ => x) 2)) 2 :=
  wagner_flux_of_local_law (σeff := fun _ => 1) (μ := fun x => x) (dμ := fun _ => 1)
    continuous_const two_pos (fun x _ => hasDerivAt_id' x) continuousOn_const
    (fun _ _ => by norm_num)

/-- The Wagner integral of the linear profile is `2`, so the flux is `2 / 2 = 1`. -/
example : wagnerFlux (wagnerIntegral (fun _ => (1 : ℝ)) 0 2) 2 = 1 := by
  norm_num [wagnerFlux, wagnerIntegral]

/-- Non-vacuity of the growth version: with `Ω = 0` a scale of constant thickness `1` carrying
the unit flux of the profile `μ(x) = x` between `μ₁ = 0` and `μ₂ = 1` satisfies every
hypothesis, and the law gives `X(t)² − X(0)² = 0`. -/
example (t : ℝ) (ht : 0 ≤ t) :
    (fun _ : ℝ => (1 : ℝ)) t ^ 2 - (fun _ : ℝ => (1 : ℝ)) 0 ^ 2 =
      2 * parabolicRateConstant 0 (fun _ => 1) 0 1 * t :=
  wagner_parabolic_law_of_local_flux (X := fun _ => 1) (J := fun _ => 1)
    (μ := fun _ x => x) (dμ := fun _ _ => 1) (Ω := 0) (μ₁ := 0) (μ₂ := 1)
    (σeff := fun _ => 1) continuous_const continuousOn_const (fun _ _ => one_pos)
    (fun _ _ x _ => hasDerivAt_id' x) (fun _ _ => continuousOn_const)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ _ => by norm_num)
    (fun s _ => by simpa using hasDerivAt_const s (1 : ℝ)) ht

end Coelestis.DefectsDiffusion

/-!
## Tests for the transport derivation (`wagner_flux_of_transport`)

Witness: `z_M = z_X = a = b = e = 1`, `σ_M = σ_e = 1`, `σ_X = 0` on the unit scale `[0, 1]`, with
`μ_M = 1 − x`, `η_M = η_e = (1 − x)/2`, `η_X = −(1 − x)/2`, `μ_X = −(1 − x)` and `a μ_M + b μ_X = 0`.
The cation and electron fluxes are both `1/2`, so no current flows and `J = 1/2`. Known answer:
`σ_eff = 1 · 1 / (1 · 1 · 2) = 1/2`, `W = ∫₀¹ 1/2 = 1/2` and `W / X = 1/2`.
Written by Claude Opus 5.5 medium.
-/

namespace Coelestis.DefectsDiffusion.WagnerTransportTest

open Set Coelestis.DefectsDiffusion

theorem hasDerivAt_mul_one_sub (c x : ℝ) : HasDerivAt (fun y : ℝ => c * (1 - y)) (-c) x := by
  simpa using ((hasDerivAt_id x).const_sub 1).const_mul c

/-- Known answer: `σ_eff = (σ_M + σ_X) σ_e / (z_M e² (σ_M + σ_X + σ_e)) = 1/2`. -/
example : wagnerTransportCoefficient 1 1 (fun _ => 1) (fun _ => 0) (fun _ => 1) 0 = 1 / 2 := by
  norm_num [wagnerTransportCoefficient]

/-- Known answer: the Wagner flux of the witness is `1/2`. -/
example : wagnerFlux (wagnerIntegral (wagnerTransportCoefficient 1 1 (fun _ => 1) (fun _ => 0)
    (fun _ => 1)) 0 1) 1 = 1 / 2 := by
  norm_num [wagnerFlux, wagnerIntegral, wagnerTransportCoefficient]

/-- Non-vacuity: the witness meets every hypothesis of `wagner_flux_of_transport`, with
nonzero cation and electron fluxes and a nonconstant profile. -/
example : (1 / 2 : ℝ) = wagnerFlux (wagnerIntegral (wagnerTransportCoefficient 1 1 (fun _ => 1)
    (fun _ => 0) (fun _ => 1)) ((fun x : ℝ => 1 * (1 - x)) 1) ((fun x : ℝ => 1 * (1 - x)) 0)) 1 :=
  wagner_flux_of_transport (X := 1) (zM := 1) (zX := 1) (a := 1) (b := 1) (e := 1) (μOx := 0)
    (J := 1 / 2) (sM := fun _ => 1) (sX := fun _ => 0) (sE := fun _ => 1)
    (ηM := fun x => 1 / 2 * (1 - x)) (ηX := fun x => -1 / 2 * (1 - x))
    (ηE := fun x => 1 / 2 * (1 - x)) (μM := fun x => 1 * (1 - x)) (μX := fun x => -1 * (1 - x))
    (gM := fun _ => -(1 / 2)) (gX := fun _ => -(-1 / 2)) (gE := fun _ => -(1 / 2))
    (gμM := fun _ => -1) (gμX := fun _ => -(-1))
    one_pos one_ne_zero one_pos one_ne_zero one_ne_zero (by norm_num)
    continuous_const continuous_const continuous_const (fun _ => by norm_num)
    (fun x _ => hasDerivAt_mul_one_sub _ x) (fun x _ => hasDerivAt_mul_one_sub _ x)
    (fun x _ => hasDerivAt_mul_one_sub _ x) (fun x _ => hasDerivAt_mul_one_sub _ x)
    (fun x _ => hasDerivAt_mul_one_sub _ x) continuousOn_const
    (fun _ _ => by ring) (fun _ _ => by ring) (fun _ _ => by ring)
    (fun _ _ => by norm_num [electrochemicalFlux]) (fun _ _ => by norm_num [electrochemicalFlux])

end Coelestis.DefectsDiffusion.WagnerTransportTest
