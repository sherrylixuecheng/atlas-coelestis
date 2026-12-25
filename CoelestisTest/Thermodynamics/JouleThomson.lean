import Coelestis.Thermodynamics.JouleThomson

/-! Local enthalpy and van der Waals inversion checks for TH-21. -/

namespace CoelestisTest.Thermodynamics

open Coelestis.Thermodynamics

-- An enthalpy law H(T,P) = 3T + 2P gives the nonzero isenthalpic slope −2/3.
example : (-(2 / 3) : ℝ) = ((1 : ℝ) * 0 - 2) / 3 := by
  let enthalpy : ℝ × ℝ → ℝ := fun x => 3 * x.1 + 2 * x.2
  let temperature : ℝ → ℝ := fun p => 1 - 2 / 3 * p
  have hTemperature : HasDerivAt temperature (-(2 / 3)) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      ((hasDerivAt_id (0 : ℝ)).const_mul (2 / 3)) using 1 <;> first | rfl | simp
  have hEnthalpy : HasFDerivAt enthalpy
      ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (temperature 0, 0) := by
    exact ((3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hIsenthalpic : HasDerivAt (fun p => enthalpy (temperature p, p)) 0 0 := by
    convert hasDerivAt_const (0 : ℝ) (3 : ℝ) using 1
    ext p
    dsimp [enthalpy, temperature]
    ring
  simpa [temperature] using
    jouleThomson_coefficient (cp := 3) (v := 2) (vT := 0) hTemperature
      (by simpa using hEnthalpy) hIsenthalpic (by norm_num)

-- v(T)=T is tangent to the isobar at (T,v)=(2,2), where the inversion pressure is 1.
example : vdwMolarPressure 4 1 1 2 2 = 1 := by
  have hFirst : HasDerivAt (fun t : ℝ => t / (t - 1)) (-1) 2 := by
    convert (hasDerivAt_id (2 : ℝ)).div ((hasDerivAt_id (2 : ℝ)).sub_const 1)
      (by norm_num) using 1 <;> first | rfl | norm_num
  have hSecond : HasDerivAt (fun t : ℝ => 4 / t ^ 2) (-1) 2 := by
    convert (hasDerivAt_const (2 : ℝ) (4 : ℝ)).div ((hasDerivAt_id (2 : ℝ)).pow 2)
      (by norm_num) using 1 <;> first | rfl | norm_num
  have hIsobaric : HasDerivAt (fun t : ℝ => vdwMolarPressure 4 1 1 t t) 0 2 := by
    convert hFirst.sub hSecond using 1
    · ext t
      simp [vdwMolarPressure]
    · norm_num
  have hInversion := vdw_jouleThomson_inversion (cp := 1) (volume := fun t => t)
    (a := 4) (b := 1) (R := 1) (T := 2) (vT := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (hasDerivAt_id 2) hIsobaric
  exact hInversion.mp (by norm_num) |>.2.trans (by norm_num)

end CoelestisTest.Thermodynamics

/-!
## Tests: the coefficient from a Gibbs potential

Toy Gibbs potential `G(T, P) = −T²/2 + P`: `S = T`, `V = 1`, `H = T²/2 + P`, `C_P = T`.
Along `T(q) = 1 − q` the enthalpy `(1 − q)²/2 + q` is stationary at `q = 0`, so every hypothesis
of `jouleThomson_coefficient_of_gibbs` holds there (non-vacuity). The theorem then gives the
slope `−1`, which matches the known answer `(T ∂V/∂T − V)/C_P = (1·0 − 1)/1 = −1`.
-/

set_option autoImplicit false

namespace CoelestisTest.Thermodynamics.TH21

open Coelestis.Thermodynamics

private noncomputable def toyGibbs (y : ℝ × ℝ) : ℝ := -(1 / 2) * (y.1 * y.1) + y.2

private theorem toyGibbs_hasFDerivAt (y : ℝ × ℝ) :
    HasFDerivAt toyGibbs ((-(1 / 2) : ℝ) • (y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
      y.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) + ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
  ((hasFDerivAt_fst.fun_mul hasFDerivAt_fst).const_mul (-(1 / 2) : ℝ)).add hasFDerivAt_snd

private theorem toyGibbs_partials (y : ℝ × ℝ) :
    fderiv ℝ toyGibbs y ((1 : ℝ), (0 : ℝ)) = -y.1 ∧
      fderiv ℝ toyGibbs y ((0 : ℝ), (1 : ℝ)) = 1 := by
  rw [(toyGibbs_hasFDerivAt y).fderiv]
  constructor <;> simp <;> ring

private theorem toy_entropy : gibbsEntropy toyGibbs = fun y => y.1 := by
  funext y
  simp [gibbsEntropy, maxwellPartial₁, (toyGibbs_partials y).1]

private theorem toy_volume : gibbsVolume toyGibbs = fun _ => 1 := by
  funext y
  simp [gibbsVolume, maxwellPartial₂, (toyGibbs_partials y).2]

private theorem toy_capacity (y : ℝ × ℝ) : gibbsHeatCapacity toyGibbs y = y.1 := by
  have hFst : HasFDerivAt (fun x : ℝ × ℝ => x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) y :=
    hasFDerivAt_fst
  rw [gibbsHeatCapacity, maxwellPartial₁, toy_entropy, hFst.fderiv]
  simp

private theorem toy_volume_slope (y : ℝ × ℝ) : maxwellPartial₁ (gibbsVolume toyGibbs) y = 0 := by
  rw [maxwellPartial₁, toy_volume]
  simp

private theorem toyGibbs_contDiff : ContDiff ℝ 2 toyGibbs := by
  unfold toyGibbs
  fun_prop

private theorem toy_path : HasDerivAt (fun q : ℝ => 1 - q) (-1) 0 := by
  simpa using (hasDerivAt_id' (0 : ℝ)).const_sub (1 : ℝ)

private theorem toy_isenthalpic :
    HasDerivAt (fun q : ℝ => gibbsEnthalpy toyGibbs (1 - q, q)) 0 0 := by
  have hFun : (fun q : ℝ => gibbsEnthalpy toyGibbs (1 - q, q)) =
      fun q => 1 / 2 * ((1 - q) * (1 - q)) + q := by
    funext q
    simp only [gibbsEnthalpy, toy_entropy, toyGibbs]
    ring
  rw [hFun]
  convert ((toy_path.fun_mul toy_path).const_mul (1 / 2 : ℝ)).add (hasDerivAt_id' (0 : ℝ))
    using 1
  norm_num

/-- Non-vacuity: all hypotheses hold at `(T, P) = (1, 0)`, and the theorem returns slope `−1`. -/
example : (-1 : ℝ) = ((1 - 0) * maxwellPartial₁ (gibbsVolume toyGibbs) (1 - 0, 0) -
    gibbsVolume toyGibbs (1 - 0, 0)) / gibbsHeatCapacity toyGibbs (1 - 0, 0) :=
  jouleThomson_coefficient_of_gibbs (temperature := fun q => 1 - q) (p := 0)
    toyGibbs_contDiff.contDiffAt toy_path toy_isenthalpic
    (by rw [toy_capacity]; norm_num)

/-- Known answer: the coefficient formula evaluates to `(1·0 − 1)/1 = −1`. -/
example : ((1 - 0 : ℝ) * maxwellPartial₁ (gibbsVolume toyGibbs) (1 - 0, 0) -
    gibbsVolume toyGibbs (1 - 0, 0)) / gibbsHeatCapacity toyGibbs (1 - 0, 0) = -1 := by
  rw [toy_volume_slope, toy_capacity, toy_volume]
  norm_num

end CoelestisTest.Thermodynamics.TH21
