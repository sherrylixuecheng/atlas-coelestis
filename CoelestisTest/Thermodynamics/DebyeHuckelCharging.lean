import Coelestis.Thermodynamics.DebyeHuckelCharging

open Coelestis.Thermodynamics

open Filter Topology Coelestis.Plasma

example : Tendsto (fun r => debyeYukawaPotential (4 * Real.pi) 1 2 r -
    (4 * Real.pi / 1) / (4 * Real.pi * r)) (𝓝[>] 0) (𝓝 (-1 / 2)) := by
  have h := debye_regular_potential (4 * Real.pi) 1 2
  simpa [Real.pi_ne_zero] using h

open Stoodfast.Chemistry.Electrolyte MeasureTheory

example : ((∫ q in (0 : ℝ)..1, -(q / (1 * 1) / (4 * Real.pi)) /
    debyeLength 1 1 1 1 1 1 (1 / 2)) / (1 * 1)) = -1 / (8 * Real.pi) := by
  have h := debye_huckel_ln_activity_of_charging
    (eps0 := 1) (epsR := 1) (kB := 1) (T := 1) (NA := 1) (e := 1) (I := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 1
    (fun q => -(q / (1 * 1) / (4 * Real.pi)) / debyeLength 1 1 1 1 1 1 (1 / 2))
    (fun q => debye_regular_potential q _ _)
  have hκ : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [h]
  simp only [one_pow, mul_one, div_one, one_mul, mul_assoc, hκ, neg_div]

/-! ## TH-14 limiting law from linearized Poisson–Boltzmann -/

open Stoodfast.Chemistry.Electrolyte

/-- Non-vacuity: for every final charge the screened Yukawa family of PL-24 satisfies the
charging hypotheses of the limiting-law theorems. -/
theorem yukawa_isLinearizedPBCharging {n : ℕ} (z c : Fin n → ℝ)
    {eps0 epsR kB T NA e : ℝ} (h0 : 0 < eps0) (hR : 0 < epsR) (hk : 0 < kB)
    (hT : 0 < T) (hNA : 0 < NA) (he : 0 < e) (hc : ∀ i, 0 ≤ c i)
    (hI : 0 < ionicStrength z c) (hNeutral : ∑ i, z i * c i = 0) (Q : ℝ) :
    IsLinearizedPBCharging z c eps0 epsR kB T NA e Q (fun q => debyeYukawaPotential q
      (eps0 * epsR) (debyeLength eps0 epsR kB T NA e (ionicStrength z c))) := by
  intro q _
  set lD := debyeLength eps0 epsR kB T NA e (ionicStrength z c) with hlDdef
  have hlD : 0 < lD := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨-, hFlux, hDecay⟩ := debye_yukawa_solution z c q h0 hR hk hT hNA he hc hI hNeutral
  have hResp := (debye_linearized_charge_response z c h0 hR hk hT hNA he hc hI hNeutral).2
  set A := q / (eps0 * epsR) / (4 * Real.pi) with hA
  have hProfile : ∀ s, 0 < s →
      s * debyeYukawaPotential q (eps0 * epsR) lD s = A * Real.exp (-((1 / lD) * s)) := by
    intro s hs
    simp only [debyeYukawaPotential, hA]
    field_simp
  have hExp : ∀ r, HasDerivAt (fun s => Real.exp (-((1 / lD) * s)))
      (Real.exp (-((1 / lD) * r)) * (-(1 / lD))) r := by
    intro r
    have h := ((hasDerivAt_id r).const_mul (1 / lD)).neg.exp
    simpa using h
  refine ⟨⟨fun r => A * (-(1 / lD)) * Real.exp (-((1 / lD) * r)), ?_, ?_⟩, hFlux, hDecay⟩
  · intro r hr
    have h := (hExp r).const_mul A
    refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    filter_upwards [lt_mem_nhds hr] with s hs using hProfile s hs
  · intro r hr
    have h := (hExp r).const_mul (A * (-(1 / lD)))
    refine h.congr_deriv ?_
    rw [hResp, hProfile r hr]
    ring

/-- Known answer for one ion: a univalent ion in the 1:1 mixture with unit concentrations has
ionic strength 1 and, with unit constants, `ln γ = -√2 / (8 π)`. -/
example : chargingLnActivity 1 1 1 1 (1 * 1) (fun q => debyeYukawaPotential q (1 * 1)
    (debyeLength 1 1 1 1 1 1 (ionicStrength ![1, -1] ![1, 1]))) =
    -Real.sqrt 2 / (8 * Real.pi) := by
  have hIval : ionicStrength ![(1 : ℝ), -1] ![1, 1] = 1 := by
    simp [ionicStrength, Fin.sum_univ_two]; norm_num
  have hNeutral : ∑ i, ![(1 : ℝ), -1] i * ![(1 : ℝ), 1] i = 0 := by
    simp [Fin.sum_univ_two]
  have hc : ∀ i, 0 ≤ ![(1 : ℝ), 1] i := by
    intro i; fin_cases i <;> simp
  have hI : 0 < ionicStrength ![(1 : ℝ), -1] ![1, 1] := by rw [hIval]; norm_num
  rw [debye_huckel_limiting_law_ion ![1, -1] ![1, 1] one_pos one_pos one_pos one_pos one_pos
    one_pos hc hI hNeutral 1 _ (yukawa_isLinearizedPBCharging ![1, -1] ![1, 1] one_pos one_pos
      one_pos one_pos one_pos one_pos hc hI hNeutral _), hIval]
  norm_num

/-- Known answer for the mean coefficient: for a 2:1 salt (`z₊ = 2`, `z₋ = -1`, `ν₊ = 1`,
`ν₋ = 2`) in its own solution with concentrations `1` and `2`, the ionic strength is 3 and
`ln γ± = -|z₊ z₋| √6 / (8 π) = -2 √6 / (8 π)` with unit constants. -/
example : (1 * chargingLnActivity 1 1 1 1 (2 * 1) (fun q => debyeYukawaPotential q (1 * 1)
      (debyeLength 1 1 1 1 1 1 (ionicStrength ![2, -1] ![1, 2]))) +
    2 * chargingLnActivity 1 1 1 1 (-1 * 1) (fun q => debyeYukawaPotential q (1 * 1)
      (debyeLength 1 1 1 1 1 1 (ionicStrength ![2, -1] ![1, 2])))) / (1 + 2) =
    -2 * Real.sqrt 6 / (8 * Real.pi) := by
  have hIval : ionicStrength ![(2 : ℝ), -1] ![1, 2] = 3 := by
    simp [ionicStrength, Fin.sum_univ_two]; norm_num
  have hNeutral : ∑ i, ![(2 : ℝ), -1] i * ![(1 : ℝ), 2] i = 0 := by
    simp [Fin.sum_univ_two]
  have hc : ∀ i, 0 ≤ ![(1 : ℝ), 2] i := by
    intro i; fin_cases i <;> simp
  have hI : 0 < ionicStrength ![(2 : ℝ), -1] ![1, 2] := by rw [hIval]; norm_num
  have hW := yukawa_isLinearizedPBCharging ![(2 : ℝ), -1] ![1, 2] one_pos one_pos one_pos
    one_pos one_pos one_pos hc hI hNeutral
  rw [debye_huckel_limiting_law_mean ![2, -1] ![1, 2] one_pos one_pos one_pos one_pos one_pos
    one_pos hc hI hNeutral (zp := 2) (zm := -1) (νp := 1) (νm := 2) one_pos two_pos
    (by norm_num) _ _ (hW _) (hW _), hIval]
  norm_num
