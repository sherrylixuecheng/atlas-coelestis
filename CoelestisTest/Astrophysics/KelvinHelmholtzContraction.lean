import Coelestis.Astrophysics.KelvinHelmholtzContraction

set_option autoImplicit false

/-!
# Tests for the Kelvin–Helmholtz contraction extension of AC-13

Non-vacuity:
* (b) the homologous uniform-density family with `G = M = 1`, `R(s) = 1/(1 + s²)` and
  `ρ₀(s) = 3(1 + s²)³/(4π)` is hydrostatic at every instant, has `Ω(s) = −(3/5)(1 + s²)` and
  `E(s) = −(3/10)(1 + s²)`, so the hypotheses of `quasiStatic_luminosity` hold with
  `L(t) = (3/5) t`;
* (d) the family `R(s) = 1/(1 + s)`, `ρ₀(s) = 3(1 + s)³/(4π)` on `[0, 1]` has `E(s) = −(3/10)(1 + s)`,
  so it radiates at the constant luminosity `L = 3/10`, and `uniform_contraction_time` applies.

Known answers: `t_KH(Ω = −6, L = 3) = 2`; for `G = ρ₀ = R = 1` (mass `4π/3`) the total energy is
`E = −8π²/15` (minus the `K = 8π²/15` of the AC-13 tests) and `t_KH = 8π²/15` at `L = 2`.
-/

namespace Coelestis.Astrophysics.Test.KelvinHelmholtz

open Real Set Filter Topology Coelestis.Astrophysics

/-- Known answer of the definition: `t_KH = −(−6)/3 = 2`. -/
example : kelvinHelmholtzTime (-6) 3 = 2 := by
  norm_num [kelvinHelmholtzTime]

/-- Known answer: total energy of the uniform star with `G = ρ₀ = R = 1` is `−8π²/15`. -/
example : starTotalEnergy 1 1 (fun _ => 1) (uniformPressure 1 1 1) (uniformMass 1) =
    -(8 * π ^ 2 / 15) := by
  rw [uniformStar_totalEnergy one_pos]
  simp only [uniformMass]
  ring

/-- Known answer: `t_KH = 3 G M² / (5 R L) = 8π²/15` for `G = ρ₀ = R = 1`, `L = 2`. -/
example : kelvinHelmholtzTime (gravitationalEnergy 1 1 (fun _ => 1) (uniformMass 1)) 2 =
    8 * π ^ 2 / 15 := by
  rw [kelvinHelmholtzTime_uniform one_pos]
  simp only [uniformMass]
  ring

/-- The uniform star of radius `1/f` and density `3 f³/(4π)` has mass `1`. -/
private lemma unitMass {f : ℝ} (hf : f ≠ 0) : uniformMass (3 * f ^ 3 / (4 * π)) (1 / f) = 1 := by
  have hπ : π ≠ 0 := pi_ne_zero
  unfold uniformMass
  field_simp
  try ring

/-! ### (b) A contracting and re-expanding family, `R(s) = 1/(1 + s²)` -/

/-- Radius `1/(1 + s²)`. -/
private noncomputable def radiusB (s : ℝ) : ℝ := 1 / (1 + s ^ 2)

/-- Density `3(1 + s²)³/(4π)`, so that the mass stays `1`. -/
private noncomputable def densityB (s : ℝ) : ℝ := 3 * (1 + s ^ 2) ^ 3 / (4 * π)

private lemma radiusB_pos (s : ℝ) : 0 < radiusB s := by
  unfold radiusB
  positivity

private lemma massB (s : ℝ) : uniformMass (densityB s) (radiusB s) = 1 :=
  unitMass (by positivity)

private lemma omegaB (s : ℝ) :
    gravitationalEnergy 1 (radiusB s) (fun _ => densityB s) (uniformMass (densityB s)) =
      -(3 / 5) * (1 + s ^ 2) := by
  rw [(uniformStar (radiusB_pos s)).2, massB]
  simp only [radiusB, one_div, div_inv_eq_mul]
  ring

private lemma energyB (s : ℝ) :
    starTotalEnergy 1 (radiusB s) (fun _ => densityB s) (uniformPressure 1 (radiusB s) (densityB s))
      (uniformMass (densityB s)) = -(3 / 10) * (1 + s ^ 2) := by
  rw [uniformStar_totalEnergy (radiusB_pos s), massB]
  simp only [radiusB, one_div, div_inv_eq_mul]
  ring

private lemma omegaB_deriv (t : ℝ) :
    HasDerivAt (fun s => gravitationalEnergy 1 (radiusB s) (fun _ => densityB s)
      (uniformMass (densityB s))) (-(6 / 5) * t) t := by
  have h := ((hasDerivAt_pow 2 t).const_add 1).const_mul (-(3 / 5) : ℝ)
  have hfun : (fun s => gravitationalEnergy 1 (radiusB s) (fun _ => densityB s)
      (uniformMass (densityB s))) = fun s => -(3 / 5) * (1 + s ^ 2) := funext omegaB
  rw [hfun]
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

private lemma energyB_deriv (t : ℝ) :
    HasDerivAt (fun s => starTotalEnergy 1 (radiusB s) (fun _ => densityB s)
      (uniformPressure 1 (radiusB s) (densityB s)) (uniformMass (densityB s)))
      (-(3 / 5 * t)) t := by
  have h := ((hasDerivAt_pow 2 t).const_add 1).const_mul (-(3 / 10) : ℝ)
  have hfun : (fun s => starTotalEnergy 1 (radiusB s) (fun _ => densityB s)
      (uniformPressure 1 (radiusB s) (densityB s)) (uniformMass (densityB s))) =
        fun s => -(3 / 10) * (1 + s ^ 2) := funext energyB
  rw [hfun]
  convert h using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Non-vacuity of (b): all hypotheses of `quasiStatic_luminosity` hold for the family above,
with `L(t) = (3/5) t`; the conclusion then gives `K̇(t) = (3/5) t`. -/
example (t : ℝ) :
    (fun s : ℝ => 3 / 5 * s) t = -(-(6 / 5) * t) / 2 ∧
      HasDerivAt (fun s => monatomicThermalEnergy (radiusB s)
        (uniformPressure 1 (radiusB s) (densityB s))) ((fun s : ℝ => 3 / 5 * s) t) t :=
  quasiStatic_luminosity (G := 1) (R := radiusB) (ρ := fun s _ => densityB s)
    (P := fun s => uniformPressure 1 (radiusB s) (densityB s))
    (m := fun s => uniformMass (densityB s)) (L := fun s => 3 / 5 * s)
    (fun s => (uniformStar (radiusB_pos s)).1) (omegaB_deriv t) (energyB_deriv t)

/-! ### (d) Contraction at constant luminosity, `R(s) = 1/(1 + s)` on `[0, 1]` -/

/-- Radius `1/(1 + s)`. -/
private noncomputable def radiusD (s : ℝ) : ℝ := 1 / (1 + s)

/-- Density `3(1 + s)³/(4π)`, so that the mass stays `1`. -/
private noncomputable def densityD (s : ℝ) : ℝ := 3 * (1 + s) ^ 3 / (4 * π)

private lemma radiusD_pos {s : ℝ} (hs : -1 < s) : 0 < radiusD s := by
  have h : 0 < 1 + s := by linarith
  unfold radiusD
  exact one_div_pos.mpr h

private lemma massD {s : ℝ} (hs : -1 < s) : uniformMass (densityD s) (radiusD s) = 1 :=
  unitMass (by linarith : (0 : ℝ) < 1 + s).ne'

private lemma energyD_deriv {s : ℝ} (hs : -1 < s) :
    HasDerivAt (fun x => starTotalEnergy 1 (radiusD x) (fun _ => densityD x)
      (uniformPressure 1 (radiusD x) (densityD x)) (uniformMass (densityD x))) (-(3 / 10)) s := by
  have h : HasDerivAt (fun x : ℝ => -(3 / 10 : ℝ) * (1 + x)) (-(3 / 10) * 1) s :=
    ((hasDerivAt_id' s).const_add 1).const_mul (-(3 / 10 : ℝ))
  rw [mul_one] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx
  have hx' : -1 < x := hx
  rw [uniformStar_totalEnergy (radiusD_pos hx'), massD hx']
  simp only [radiusD, one_div, div_inv_eq_mul]
  ring

/-- Non-vacuity of (d): the family above satisfies every hypothesis of
`uniform_contraction_time` on `[0, 1]` with `G = M = 1`, `L = 3/10`. -/
example : (1 : ℝ) - 0 = 3 * 1 * 1 ^ 2 / (10 * (3 / 10)) * (1 / radiusD 1 - 1 / radiusD 0) :=
  uniform_contraction_time (G := 1) (M := 1) (L := 3 / 10) (R := radiusD) (ρ₀ := densityD)
    zero_le_one (by norm_num)
    (fun s hs => radiusD_pos (by linarith [hs.1]))
    (fun s hs => massD (by linarith [hs.1]))
    (fun s hs => energyD_deriv (by linarith [hs.1]))

/-- Known answer for (d): the two radii are `1` and `1/2`, so `1/R(1) − 1/R(0) = 1`. -/
example : 1 / radiusD 1 - 1 / radiusD 0 = 1 := by
  norm_num [radiusD]

end Coelestis.Astrophysics.Test.KelvinHelmholtz
