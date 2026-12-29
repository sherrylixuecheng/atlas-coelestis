import Coelestis.Nonequilibrium.NyquistTransmissionLine

/-!
# Tests for NE-06 · Nyquist's transmission-line derivation

* Known answers: the mode `n = 3` of a unit line has frequency `3/2`; the band `(1, 2]` of a unit
  line holds exactly the modes `3` and `4`, so the energy `ε f = f` gives `3/2 + 2 = 7/2`;
  a unit emf density into a matched unit load delivers `1/4`.
* Non-vacuity: if each resistor has the emf density `4 R ε`, the balance hypothesis holds for any
  continuous mode energy (`balance_of_four_R`). With the classical energy `ε = 1` this witnesses
  `nyquist_of_line_equilibrium`, and with the Planck energy at `R = v = h = k = T = 1` it
  witnesses `johnson_nyquist_of_line_equilibrium`.
-/

set_option autoImplicit false

open Filter Topology Set MeasureTheory

namespace CoelestisTest.Nonequilibrium.NyquistTransmissionLine

open Coelestis.Nonequilibrium

example : lineModeFreq 1 1 3 = 3 / 2 := by norm_num [lineModeFreq]

example : matchedLoadPower 1 1 = 1 / 4 := by norm_num [matchedLoadPower]

example : lineBandModes 1 1 1 2 = {3, 4} := by
  rw [lineBandModes, show (1 : ℝ) * (2 * 1) / 1 = ((2 : ℕ) : ℝ) by norm_num,
    show (2 : ℝ) * (2 * 1) / 1 = ((4 : ℕ) : ℝ) by norm_num, Nat.floor_natCast, Nat.floor_natCast]
  decide

example : lineBandEnergy (fun f => f) 1 1 1 2 = 7 / 2 := by
  rw [lineBandEnergy, lineBandModes, show (1 : ℝ) * (2 * 1) / 1 = ((2 : ℕ) : ℝ) by norm_num,
    show (2 : ℝ) * (2 * 1) / 1 = ((4 : ℕ) : ℝ) by norm_num, Nat.floor_natCast, Nat.floor_natCast,
    show Finset.Ioc 2 4 = ({3, 4} : Finset ℕ) by decide, Finset.sum_pair (by norm_num)]
  norm_num [lineModeFreq]

/-- The balance hypothesis holds when the emf density is `4 R ε`. -/
lemma balance_of_four_R (ε : ℝ → ℝ) (hε : ContinuousOn ε (Ioi 0)) {R v : ℝ} (hR : 0 < R)
    (hv : 0 < v) (f₁ f₂ : ℝ) (hf₁ : 0 < f₁) (hf : f₁ < f₂) :
    Tendsto (fun ℓ => v / 2 * (lineBandEnergy ε v ℓ f₁ f₂ / ℓ)) atTop
      (𝓝 (∫ f in f₁..f₂, matchedLoadPower (4 * R * ε f) R)) := by
  have hlim := (lineBandEnergy_div_tendsto ε hv hf₁ hf hε).const_mul (v / 2)
  have hI : ∫ f in f₁..f₂, matchedLoadPower (4 * R * ε f) R = ∫ f in f₁..f₂, ε f := by
    refine intervalIntegral.integral_congr fun f _ => ?_
    rw [matchedLoadPower_eq _ hR.ne']
    field_simp
  have e : v / 2 * (2 / v * ∫ f in f₁..f₂, ε f) = ∫ f in f₁..f₂, ε f := by field_simp
  rw [hI]
  rwa [e] at hlim

/-- Non-vacuity and known answer, classical mode energy `ε = 1`, unit line and resistance:
the theorem returns `S f = 4`. -/
example : ∀ f : ℝ, 0 < f → (fun _ : ℝ => (4 : ℝ) * 1 * 1) f = 4 * 1 * (fun _ : ℝ => (1 : ℝ)) f :=
  nyquist_of_line_equilibrium (fun _ => 4 * 1 * 1) (fun _ => 1) one_pos one_pos
    continuousOn_const continuousOn_const
    (balance_of_four_R (fun _ => 1) continuousOn_const one_pos one_pos)

/-- The Planck mode energy at `h = k = T = 1` is continuous on `f > 0`. -/
lemma planck_continuousOn :
    ContinuousOn (fun f => Stoodfast.Physics.StatMech.Planck.thermalEnergy 1 1 f 1) (Ioi 0) := by
  have hc : ContinuousOn (fun f : ℝ => 1 * f / (Real.exp (1 * f / (1 * 1)) - 1)) (Ioi 0) := by
    apply ContinuousOn.div (continuous_const.mul continuous_id).continuousOn
      ((Real.continuous_exp.comp ((continuous_const.mul continuous_id).div_const _)).sub
        continuous_const).continuousOn
    intro f hf
    show Real.exp (1 * f / (1 * 1)) - 1 ≠ 0
    have hf' : (0 : ℝ) < f := hf
    have : 0 < 1 * f / (1 * 1) := by positivity
    linarith [Real.add_one_lt_exp this.ne']
  refine hc.congr fun f hf => ?_
  exact Stoodfast.Physics.StatMech.Planck.thermalEnergy_eq one_pos one_pos hf one_pos

/-- Non-vacuity of the Planck version at `R = v = h = k = T = 1`. -/
example :
    (∀ f, 0 < f → (fun f => 4 * 1 * Stoodfast.Physics.StatMech.Planck.thermalEnergy 1 1 f 1) f =
        Stoodfast.Fields.EM.Emission.johnsonNoise 1 1 f 1 1) ∧
      Tendsto (fun f => 4 * 1 * Stoodfast.Physics.StatMech.Planck.thermalEnergy 1 1 f 1)
        (𝓝[>] 0) (𝓝 (4 * 1 * 1 * 1)) :=
  johnson_nyquist_of_line_equilibrium _ one_pos one_pos one_pos one_pos one_pos
    (planck_continuousOn.const_smul (4 * 1 : ℝ))
    (balance_of_four_R _ planck_continuousOn one_pos one_pos)

end CoelestisTest.Nonequilibrium.NyquistTransmissionLine
