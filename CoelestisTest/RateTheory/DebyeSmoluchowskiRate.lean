import Coelestis.RateTheory.DebyeSmoluchowskiRate
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Debye factor in the Smoluchowski rate: tests

Non-vacuity: with no interaction (`U = 0`), `D = R = c∞ = β = 1`, the constructed Debye profile
satisfies every hypothesis of `debye_flux` and `debye_unique` jointly. Known answers: the tail
integral `∫_2^∞ ds/s²` is `1/2`, the rate for `D = R = 1` and `U = 0` is `4π`, and the
zero-potential profile at `r = 2` with `c∞ = 1`, `R = 1` is `1/2`.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open Filter Topology MeasureTheory

/-- All hypotheses of `debye_flux` hold together for the `U = 0` Debye profile. -/
example :
    let U : ℝ → ℝ := fun _ => 0
    let c : ℝ → ℝ := debyeProfile 1 1 U 1
    ContinuousOn U (Set.Ici 1) ∧ IntegrableOn (debyeWeight 1 U) (Set.Ioi 1) ∧
      Tendsto U atTop (𝓝 0) ∧
      DifferentiableOn ℝ (fun s => Real.exp (1 * U s) * c s) (Set.Ioi 1) ∧
      (∀ r ∈ Set.Ioi (1 : ℝ), HasDerivAt (fun s => s ^ 2 * 1 * Real.exp (-(1 * U s)) *
        deriv (fun t => Real.exp (1 * U t) * c t) s) 0 r) ∧
      ContinuousWithinAt c (Set.Ici 1) 1 ∧ c 1 = 0 ∧ Tendsto c atTop (𝓝 1) := by
  intro U c
  have hInt : IntegrableOn (debyeWeight 1 U) (Set.Ioi 1) :=
    integrableOn_debyeWeight_zero 1 one_pos
  have hU : ContinuousOn U (Set.Ici 1) := continuousOn_const
  have hRad := debyeProfile_radial 1 1 1 U one_pos hU hInt
  have hBd := debyeProfile_boundary 1 1 U one_pos hU hInt tendsto_const_nhds
  exact ⟨hU, hInt, tendsto_const_nhds, hRad.1, hRad.2, hBd.1, hBd.2.1, hBd.2.2⟩

/-- Consequently its flux is `4π` through every sphere `r > 1`. -/
example (r : ℝ) (hr : r ∈ Set.Ioi (1 : ℝ)) :
    debyeInwardFlux 1 1 (fun _ => 0) (debyeProfile 1 1 (fun _ => 0) 1) r = 4 * Real.pi := by
  have hInt : IntegrableOn (debyeWeight 1 (fun _ : ℝ => (0 : ℝ))) (Set.Ioi 1) :=
    integrableOn_debyeWeight_zero 1 one_pos
  have hU : ContinuousOn (fun _ : ℝ => (0 : ℝ)) (Set.Ici 1) := continuousOn_const
  have hRad := debyeProfile_radial 1 1 1 (fun _ => 0) one_pos hU hInt
  have hBd := debyeProfile_boundary 1 1 (fun _ => 0) one_pos hU hInt tendsto_const_nhds
  rw [debye_flux 1 1 1 (fun _ => 0) _ one_pos one_pos hU hInt tendsto_const_nhds hRad.1 hRad.2
    hBd.1 hBd.2.1 hBd.2.2 r hr, debyeRate_zero_potential 1 1 one_pos, smoluchowskiRate]
  ring

/-- Known answer: `∫_2^∞ ds/s² = 1/2`. -/
example : debyeTail 1 (fun _ => 0) 2 = 1 / 2 :=
  debyeTail_zero_potential 1 two_pos

/-- Known answer: `k = 4π` for `D = R = 1` and no interaction. -/
example (β : ℝ) : debyeRate 1 β (fun _ => 0) 1 = 4 * Real.pi := by
  rw [debyeRate_zero_potential 1 β one_pos, smoluchowskiRate]
  ring

/-- Known answer: the zero-potential profile with `c∞ = R = 1` equals `1/2` at `r = 2`. -/
example : debyeProfile 1 1 (fun _ => 0) 1 2 = 1 / 2 := by
  rw [debyeProfile_zero_potential 1 1 one_pos two_pos, smoluchowskiProfile]
  norm_num

/-! ### A non-zero potential

`β U(r) = ln(1 + 1/r)` with `β = 1` gives the Boltzmann weight `e^{βU}/r² = 1/r² + 1/r³`, whose
tail from `R = 1` is `1 + 1/2 = 3/2`. The Debye rate is then `4π/(3/2) = 8π/3`, below the
Smoluchowski value `4π`, so the `e^{βU}` factor is exercised. -/

/-- The potential `U(r) = ln(1 + r⁻¹)`. -/
private noncomputable def logPot (r : ℝ) : ℝ := Real.log (1 + r⁻¹)

private lemma logPot_weight {s : ℝ} (hs : 0 < s) :
    debyeWeight 1 logPot s = s ^ (-2 : ℝ) + s ^ (-3 : ℝ) := by
  have hpos : 0 < 1 + s⁻¹ := by have := inv_pos.mpr hs; linarith
  have h2 : s ^ (-2 : ℝ) = (s ^ 2)⁻¹ := by
    rw [Real.rpow_neg hs.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h3 : s ^ (-3 : ℝ) = (s ^ 3)⁻¹ := by
    rw [Real.rpow_neg hs.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [debyeWeight, logPot, one_mul, Real.exp_log hpos, h2, h3]
  field_simp

private lemma logPot_integrable : IntegrableOn (debyeWeight 1 logPot) (Set.Ioi 1) := by
  refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) one_pos).add
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) one_pos)).congr_fun ?_
    measurableSet_Ioi
  intro s hs
  exact (logPot_weight (lt_trans one_pos hs)).symm

/-- Known answer: `∫_1^∞ (1/s² + 1/s³) ds = 3/2`. -/
private lemma logPot_tail : debyeTail 1 logPot 1 = 3 / 2 := by
  rw [debyeTail, setIntegral_congr_fun measurableSet_Ioi
      (fun s hs => logPot_weight (lt_trans one_pos hs)),
    integral_add (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos),
    integral_Ioi_rpow_of_lt (by norm_num) one_pos, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

private lemma logPot_cont : ContinuousOn logPot (Set.Ici 1) := by
  intro s hs
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have hne : 1 + s⁻¹ ≠ 0 := ne_of_gt (by have := inv_pos.mpr hs0; linarith)
  exact ((continuousAt_const.add (continuousAt_inv₀ hs0.ne')).log hne).continuousWithinAt

private lemma logPot_tendsto : Tendsto logPot atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add
    tendsto_inv_atTop_zero).log (by norm_num)
  show Tendsto (fun r : ℝ => Real.log (1 + r⁻¹)) atTop (𝓝 0)
  simpa using h

/-- With `U = ln(1 + 1/r)`, `D = R = c∞ = 1`, the Debye profile meets every hypothesis of
`debye_flux`, and the flux through each sphere `r > 1` is `8π/3` (not the Smoluchowski `4π`). -/
example (r : ℝ) (hr : r ∈ Set.Ioi (1 : ℝ)) :
    debyeInwardFlux 1 1 logPot (debyeProfile 1 1 logPot 1) r = 8 * Real.pi / 3 := by
  have hRad := debyeProfile_radial 1 1 1 logPot one_pos logPot_cont logPot_integrable
  have hBd := debyeProfile_boundary 1 1 logPot one_pos logPot_cont logPot_integrable
    logPot_tendsto
  rw [debye_flux 1 1 1 logPot _ one_pos one_pos logPot_cont logPot_integrable logPot_tendsto
    hRad.1 hRad.2 hBd.1 hBd.2.1 hBd.2.2 r hr, debyeRate, logPot_tail]
  ring

end Coelestis.RateTheory
