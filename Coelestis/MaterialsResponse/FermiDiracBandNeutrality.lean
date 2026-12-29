import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.MeasureTheory.Integral.DominatedConvergence

import Mathlib.Topology.Order.IntermediateValue

/-!
# MR-13 · Neutral Fermi level for degenerate bands of finite capacity

Theory: conduction and valence bands are finite measures `νc`, `νv` on the energy axis (density of
states times energy element, arbitrary shape). At inverse temperature `β > 0` the electron density
is `∫ f dνc` and the hole density is `∫ (1 - f) dνv` with the Fermi–Dirac factor
`f = 1/(1 + e^{β(E-μ)})`; no Boltzmann approximation is made.

Result: for nonzero bands, the equation `n(μ) - p(μ) = N` with net ionized doping `N` has exactly
one solution if `-νv(ℝ) < N < νc(ℝ)` and no solution otherwise. The capacity condition is necessary
as well as sufficient.

Proof idea: `n` is continuous and strictly increasing with limits `0` and `νc(ℝ)` by dominated
convergence with the constant bound `1`; `p(μ) = νv(ℝ) - ∫ f dνv`; intermediate value theorem.
Catalogue id: MR-13. Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Topology MeasureTheory

namespace Coelestis.MaterialsResponse

/-- Fermi–Dirac occupation of the energy `E` at chemical potential `μ`. -/
noncomputable def fermiDiracOccupation (β μ E : ℝ) : ℝ := 1 / (1 + Real.exp (β * (E - μ)))

/-- Electron density of a band with density-of-states measure `ν`. -/
noncomputable def bandElectronDensity (ν : Measure ℝ) (β μ : ℝ) : ℝ :=
  ∫ E, fermiDiracOccupation β μ E ∂ν

/-- Hole density of a band with density-of-states measure `ν`. -/
noncomputable def bandHoleDensity (ν : Measure ℝ) (β μ : ℝ) : ℝ :=
  ∫ E, (1 - fermiDiracOccupation β μ E) ∂ν

private theorem occupation_bounds (β μ E : ℝ) :
    0 < fermiDiracOccupation β μ E ∧ fermiDiracOccupation β μ E < 1 := by
  unfold fermiDiracOccupation
  refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
  linarith only [Real.exp_pos (β * (E - μ))]

private theorem occupation_measurable (β μ : ℝ) :
    Continuous (fermiDiracOccupation β μ) := by
  unfold fermiDiracOccupation
  exact continuous_const.div₀ (by fun_prop) (fun E => (by positivity :
    0 < 1 + Real.exp (β * (E - μ))).ne')

private theorem occupation_norm_bound (β μ E : ℝ) : ‖fermiDiracOccupation β μ E‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (occupation_bounds β μ E).1]
  exact (occupation_bounds β μ E).2.le

private theorem occupation_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (β μ : ℝ) :
    Integrable (fermiDiracOccupation β μ) ν :=
  (integrable_const (1 : ℝ)).mono' (occupation_measurable β μ).aestronglyMeasurable
    (Eventually.of_forall (occupation_norm_bound β μ))

private theorem positive_band_integral {ν : Measure ℝ} (hν : ν ≠ 0) {f : ℝ → ℝ}
    (hI : Integrable f ν) (hPos : ∀ E, 0 < f E) : 0 < ∫ E, f E ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (show 0 ≤ f from fun E => (hPos E).le) hI]
  have hSupport : Function.support f = Set.univ := by
    ext E
    simp [(hPos E).ne']
  rw [hSupport]
  exact pos_iff_ne_zero.mpr (fun h => hν (Measure.measure_univ_eq_zero.mp h))

private theorem band_tendsto_integral {l : Filter ℝ} [l.IsCountablyGenerated]
    (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) {f : ℝ → ℝ}
    (h : ∀ E, Tendsto (fun μ => fermiDiracOccupation β μ E) l (𝓝 (f E))) :
    Tendsto (bandElectronDensity ν β) l (𝓝 (∫ E, f E ∂ν)) :=
  tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    (Eventually.of_forall fun μ => (occupation_measurable β μ).aestronglyMeasurable)
    (Eventually.of_forall fun μ => Eventually.of_forall (occupation_norm_bound β μ))
    (integrable_const _) (Eventually.of_forall h)

/-- The hole density is the band capacity minus the electron content. -/
theorem bandHoleDensity_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (β μ : ℝ) :
    bandHoleDensity ν β μ = ν.real Set.univ - bandElectronDensity ν β μ := by
  unfold bandHoleDensity bandElectronDensity
  rw [integral_sub (integrable_const _) (occupation_integrable ν β μ)]
  simp

/-- A nonzero band holds a strictly positive number of electrons, below its capacity. -/
theorem bandElectronDensity_mem_Ioo {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0) (β μ : ℝ) :
    0 < bandElectronDensity ν β μ ∧ bandElectronDensity ν β μ < ν.real Set.univ := by
  have hOccupation : ∀ E, 0 < fermiDiracOccupation β μ E := fun E => (occupation_bounds β μ E).1
  have hDifference : ∀ E, 0 < 1 - fermiDiracOccupation β μ E :=
    fun E => sub_pos.mpr (occupation_bounds β μ E).2
  have hElectron := positive_band_integral hν (occupation_integrable ν β μ) hOccupation
  have hHole := positive_band_integral hν
    ((integrable_const 1).sub (occupation_integrable ν β μ)) hDifference
  change 0 < bandHoleDensity ν β μ at hHole
  rw [bandHoleDensity_eq] at hHole
  exact ⟨hElectron, sub_pos.mp hHole⟩

/-- The electron density increases strictly with the chemical potential. -/
theorem bandElectronDensity_strictMono {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0) {β : ℝ}
    (hβ : 0 < β) : StrictMono (bandElectronDensity ν β) := by
  intro μ μ' hμ
  have hComparison (E : ℝ) : fermiDiracOccupation β μ E < fermiDiracOccupation β μ' E := by
    have hE := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_left hμ E) hβ)
    unfold fermiDiracOccupation
    exact div_lt_div_of_pos_left zero_lt_one (by positivity) (add_lt_add_right hE 1)
  have hDifference : 0 < ∫ E, fermiDiracOccupation β μ' E - fermiDiracOccupation β μ E ∂ν :=
    positive_band_integral hν ((occupation_integrable ν β μ').sub (occupation_integrable ν β μ))
      (fun E => sub_pos.mpr (hComparison E))
  rw [integral_sub (occupation_integrable ν β μ') (occupation_integrable ν β μ)] at hDifference
  exact sub_pos.mp hDifference

/-- The electron density is continuous in the chemical potential. -/
theorem bandElectronDensity_continuous (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) :
    Continuous (bandElectronDensity ν β) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  have hPoint (E : ℝ) : ContinuousAt (fun u => fermiDiracOccupation β u E) μ := by
    unfold fermiDiracOccupation
    exact (continuous_const.div₀ (by fun_prop) (fun u => (by positivity :
      0 < 1 + Real.exp (β * (E - u))).ne')).continuousAt
  exact band_tendsto_integral ν β (fun E => (hPoint E).tendsto)

/-- The band empties as the chemical potential goes to `-∞`. -/
theorem bandElectronDensity_tendsto_atBot (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 < β) : Tendsto (bandElectronDensity ν β) atBot (𝓝 0) := by
  have hPoint (E : ℝ) : Tendsto (fun μ => fermiDiracOccupation β μ E) atBot (𝓝 0) := by
    have hLinear : Tendsto (fun μ : ℝ => (-β) * μ) atBot atTop :=
      (tendsto_const_mul_atTop_of_neg (neg_lt_zero.mpr hβ)).mpr tendsto_id
    have hExponent : Tendsto (fun μ : ℝ => β * (E - μ)) atBot atTop := by
      apply (hLinear.atTop_add (tendsto_const_nhds (x := β * E))).congr'
      exact Eventually.of_forall fun μ => by ring
    have hDen := (Real.tendsto_exp_atTop.comp hExponent).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simpa [fermiDiracOccupation, Function.comp_def, add_comm, one_div] using tendsto_inv_atTop_zero.comp hDen
  simpa using band_tendsto_integral ν β (f := fun _ => 0) hPoint

/-- The band fills to its capacity as the chemical potential goes to `+∞`. -/
theorem bandElectronDensity_tendsto_atTop (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 < β) : Tendsto (bandElectronDensity ν β) atTop (𝓝 (ν.real Set.univ)) := by
  have hPoint (E : ℝ) : Tendsto (fun μ => fermiDiracOccupation β μ E) atTop (𝓝 1) := by
    have hLinear : Tendsto (fun μ : ℝ => (-β) * μ) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hβ)).mpr tendsto_id
    have hExponent : Tendsto (fun μ : ℝ => β * (E - μ)) atTop atBot := by
      apply (hLinear.atBot_add (tendsto_const_nhds (x := β * E))).congr'
      exact Eventually.of_forall fun μ => by ring
    have hDen := (tendsto_const_nhds (x := (1 : ℝ))).add
      (Real.tendsto_exp_atBot.comp hExponent)
    have hInv := hDen.inv₀ (by norm_num : (1 : ℝ) + 0 ≠ 0)
    simpa [fermiDiracOccupation, one_div] using hInv
  simpa using band_tendsto_integral ν β (f := fun _ => 1) hPoint

/-- **Neutral Fermi level for degenerate bands.** Charge neutrality `n - p = N` has a unique
solution exactly when the net doping lies strictly between the two band capacities. -/
theorem fermiDirac_neutrality_existsUnique_iff {νc νv : Measure ℝ} [IsFiniteMeasure νc]
    [IsFiniteMeasure νv] (hc : νc ≠ 0) (hv : νv ≠ 0) {β : ℝ} (hβ : 0 < β) (N : ℝ) :
    (∃! μ : ℝ, bandElectronDensity νc β μ - bandHoleDensity νv β μ = N) ↔
      -νv.real Set.univ < N ∧ N < νc.real Set.univ := by
  let net (μ : ℝ) := bandElectronDensity νc β μ - bandHoleDensity νv β μ
  have hNet (μ : ℝ) : net μ =
      bandElectronDensity νc β μ + bandElectronDensity νv β μ - νv.real Set.univ := by
    dsimp [net]
    rw [bandHoleDensity_eq]
    ring
  constructor
  · rintro ⟨μ, hμ, _⟩
    change net μ = N at hμ
    have hC := bandElectronDensity_mem_Ioo hc β μ
    have hV := bandElectronDensity_mem_Ioo hv β μ
    rw [← hμ, hNet]
    exact ⟨by linarith only [hC.1, hV.1], by linarith only [hC.2, hV.2]⟩
  · rintro ⟨hLow, hHigh⟩
    have hFun : net = fun μ => bandElectronDensity νc β μ + bandElectronDensity νv β μ -
        νv.real Set.univ := funext hNet
    have hCont : Continuous net := by
      rw [hFun]
      exact ((bandElectronDensity_continuous νc β).add (bandElectronDensity_continuous νv β)).sub continuous_const
    have hStrict : StrictMono net := by
      rw [hFun]
      intro μ μ' hμ
      exact sub_lt_sub_right (add_lt_add (bandElectronDensity_strictMono hc hβ hμ)
        (bandElectronDensity_strictMono hv hβ hμ)) _
    have hAtBot : Tendsto net atBot (𝓝 (-νv.real Set.univ)) := by
      rw [hFun]
      simpa using (((bandElectronDensity_tendsto_atBot νc hβ).add
        (bandElectronDensity_tendsto_atBot νv hβ)).sub_const (νv.real Set.univ))
    have hAtTop : Tendsto net atTop (𝓝 (νc.real Set.univ)) := by
      rw [hFun]
      simpa using (((bandElectronDensity_tendsto_atTop νc hβ).add
        (bandElectronDensity_tendsto_atTop νv hβ)).sub_const (νv.real Set.univ))
    obtain ⟨a, ha⟩ := (hAtBot.eventually (Iio_mem_nhds hLow)).exists
    obtain ⟨b, hb⟩ := (hAtTop.eventually (Ioi_mem_nhds hHigh)).exists
    obtain ⟨μ, hμ⟩ := intermediate_value_univ a b hCont
      (show N ∈ Set.Icc (net a) (net b) from ⟨ha.le, hb.le⟩)
    exact ⟨μ, hμ, fun u hu => hStrict.injective (hu.trans hμ.symm)⟩

/-- Net doping at or above the conduction-band capacity leaves no neutral Fermi level. -/
theorem fermiDirac_neutrality_no_solution {νc νv : Measure ℝ} [IsFiniteMeasure νc]
    [IsFiniteMeasure νv] (hc : νc ≠ 0) (hv : νv ≠ 0) {β N : ℝ} (hN : νc.real Set.univ ≤ N) :
    ¬ ∃ μ : ℝ, bandElectronDensity νc β μ - bandHoleDensity νv β μ = N := by
  rintro ⟨μ, hμ⟩
  rw [bandHoleDensity_eq] at hμ
  have hC := (bandElectronDensity_mem_Ioo hc β μ).2
  have hV := (bandElectronDensity_mem_Ioo hv β μ).2
  linarith only [hN, hμ, hC, hV]

end Coelestis.MaterialsResponse
