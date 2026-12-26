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
Catalogue id: MR-13. Draft author: Claude Opus 5.6. Unbuilt.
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

private theorem occupation_pos (β μ E : ℝ) : 0 < fermiDiracOccupation β μ E := by
  unfold fermiDiracOccupation
  positivity

private theorem occupation_lt_one (β μ E : ℝ) : fermiDiracOccupation β μ E < 1 := by
  unfold fermiDiracOccupation
  have h := Real.exp_pos (β * (E - μ))
  rw [div_lt_one (by linarith)]
  linarith

private theorem occupation_strictMono {β : ℝ} (hβ : 0 < β) {μ₁ μ₂ : ℝ} (hμ : μ₁ < μ₂) (E : ℝ) :
    fermiDiracOccupation β μ₁ E < fermiDiracOccupation β μ₂ E := by
  unfold fermiDiracOccupation
  have hExp : Real.exp (β * (E - μ₂)) < Real.exp (β * (E - μ₁)) :=
    Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (by linarith) hβ)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

private theorem occupation_continuous_energy (β μ : ℝ) :
    Continuous (fermiDiracOccupation β μ) := by
  unfold fermiDiracOccupation
  exact continuous_const.div (by fun_prop) fun E => by positivity

private theorem occupation_continuous_potential (β E : ℝ) :
    Continuous (fun μ => fermiDiracOccupation β μ E) := by
  unfold fermiDiracOccupation
  exact continuous_const.div (by fun_prop) fun μ => by positivity

private theorem occupation_norm_le (β μ E : ℝ) : ‖fermiDiracOccupation β μ E‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_pos (occupation_pos β μ E)]
  exact (occupation_lt_one β μ E).le

private theorem occupation_integrable (ν : Measure ℝ) [IsFiniteMeasure ν] (β μ : ℝ) :
    Integrable (fermiDiracOccupation β μ) ν :=
  (integrable_const (1 : ℝ)).mono' (occupation_continuous_energy β μ).aestronglyMeasurable
    (ae_of_all ν (occupation_norm_le β μ))

private theorem integral_pos_of_forall_pos {ν : Measure ℝ} (hν : ν ≠ 0) {f : ℝ → ℝ}
    (hf : ∀ E, 0 < f E) (hInt : Integrable f ν) : 0 < ∫ E, f E ∂ν := by
  rw [integral_pos_iff_support_of_nonneg (fun E => (hf E).le) hInt]
  have hSupport : Function.support f = Set.univ := by
    ext E
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hf E).ne'
  rw [hSupport]
  exact Measure.measure_univ_pos.mpr hν

/-- The hole density is the band capacity minus the electron content. -/
theorem bandHoleDensity_eq (ν : Measure ℝ) [IsFiniteMeasure ν] (β μ : ℝ) :
    bandHoleDensity ν β μ = ν.real Set.univ - bandElectronDensity ν β μ := by
  unfold bandHoleDensity bandElectronDensity
  rw [integral_sub (integrable_const (1 : ℝ)) (occupation_integrable ν β μ), integral_const,
    smul_eq_mul, mul_one]

/-- A nonzero band holds a strictly positive number of electrons, below its capacity. -/
theorem bandElectronDensity_mem_Ioo {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0) (β μ : ℝ) :
    0 < bandElectronDensity ν β μ ∧ bandElectronDensity ν β μ < ν.real Set.univ := by
  constructor
  · exact integral_pos_of_forall_pos hν (occupation_pos β μ) (occupation_integrable ν β μ)
  · have hHole : 0 < bandHoleDensity ν β μ :=
      integral_pos_of_forall_pos hν (fun E => sub_pos.mpr (occupation_lt_one β μ E))
        ((integrable_const (1 : ℝ)).sub (occupation_integrable ν β μ))
    rw [bandHoleDensity_eq] at hHole
    linarith

/-- The electron density increases strictly with the chemical potential. -/
theorem bandElectronDensity_strictMono {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν ≠ 0) {β : ℝ}
    (hβ : 0 < β) : StrictMono (bandElectronDensity ν β) := by
  intro μ₁ μ₂ hμ
  have hPos : 0 < ∫ E, (fermiDiracOccupation β μ₂ E - fermiDiracOccupation β μ₁ E) ∂ν :=
    integral_pos_of_forall_pos hν (fun E => sub_pos.mpr (occupation_strictMono hβ hμ E))
      ((occupation_integrable ν β μ₂).sub (occupation_integrable ν β μ₁))
  rw [integral_sub (occupation_integrable ν β μ₂) (occupation_integrable ν β μ₁)] at hPos
  exact sub_pos.mp hPos

/-- The electron density is continuous in the chemical potential. -/
theorem bandElectronDensity_continuous (ν : Measure ℝ) [IsFiniteMeasure ν] (β : ℝ) :
    Continuous (bandElectronDensity ν β) := by
  unfold bandElectronDensity
  exact continuous_of_dominated (bound := fun _ => (1 : ℝ))
    (fun μ => (occupation_continuous_energy β μ).aestronglyMeasurable)
    (fun μ => ae_of_all ν (occupation_norm_le β μ)) (integrable_const (1 : ℝ))
    (ae_of_all ν fun E => occupation_continuous_potential β E)

/-- The band empties as the chemical potential goes to `-∞`. -/
theorem bandElectronDensity_tendsto_atBot (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 < β) : Tendsto (bandElectronDensity ν β) atBot (𝓝 0) := by
  have hPoint (E : ℝ) : Tendsto (fun μ => fermiDiracOccupation β μ E) atBot (𝓝 0) := by
    unfold fermiDiracOccupation
    have hNeg : Tendsto (fun μ : ℝ => E - μ) atBot atTop :=
      (tendsto_atTop_add_const_left atBot E tendsto_neg_atBot_atTop).congr fun μ => by ring
    exact Tendsto.const_div_atTop (tendsto_atTop_add_const_left atBot 1
      (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hβ hNeg))) 1
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := atBot)
    (F := fun μ E => fermiDiracOccupation β μ E) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun μ => (occupation_continuous_energy β μ).aestronglyMeasurable)
    (Eventually.of_forall fun μ => ae_of_all ν (occupation_norm_le β μ))
    (integrable_const (1 : ℝ)) (ae_of_all ν hPoint)
  rw [integral_zero] at h
  exact h

/-- The band fills to its capacity as the chemical potential goes to `+∞`. -/
theorem bandElectronDensity_tendsto_atTop (ν : Measure ℝ) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 < β) : Tendsto (bandElectronDensity ν β) atTop (𝓝 (ν.real Set.univ)) := by
  have hPoint (E : ℝ) : Tendsto (fun μ => fermiDiracOccupation β μ E) atTop (𝓝 1) := by
    unfold fermiDiracOccupation
    have hNeg : Tendsto (fun μ : ℝ => β * (E - μ)) atTop atBot := by
      have hSub : Tendsto (fun μ : ℝ => E - μ) atTop atBot :=
        (tendsto_atBot_add_const_left atTop E tendsto_neg_atTop_atBot).congr fun μ => by ring
      exact Tendsto.const_mul_atBot hβ hSub
    have hExp := (Real.tendsto_exp_atBot.comp hNeg).const_add 1
    have hInv := (tendsto_const_nhds (x := (1 : ℝ))).div hExp (by norm_num)
    rw [add_zero, div_one] at hInv
    exact hInv
  have h := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := atTop)
    (F := fun μ E => fermiDiracOccupation β μ E) (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun μ => (occupation_continuous_energy β μ).aestronglyMeasurable)
    (Eventually.of_forall fun μ => ae_of_all ν (occupation_norm_le β μ))
    (integrable_const (1 : ℝ)) (ae_of_all ν hPoint)
  rw [integral_const, smul_eq_mul, mul_one] at h
  exact h

/-- **Neutral Fermi level for degenerate bands.** Charge neutrality `n - p = N` has a unique
solution exactly when the net doping lies strictly between the two band capacities. -/
theorem fermiDirac_neutrality_existsUnique_iff {νc νv : Measure ℝ} [IsFiniteMeasure νc]
    [IsFiniteMeasure νv] (hc : νc ≠ 0) (hv : νv ≠ 0) {β : ℝ} (hβ : 0 < β) (N : ℝ) :
    (∃! μ : ℝ, bandElectronDensity νc β μ - bandHoleDensity νv β μ = N) ↔
      -νv.real Set.univ < N ∧ N < νc.real Set.univ := by
  constructor
  · rintro ⟨μ, hμ, -⟩
    change bandElectronDensity νc β μ - bandHoleDensity νv β μ = N at hμ
    rw [bandHoleDensity_eq] at hμ
    have h₁ := bandElectronDensity_mem_Ioo hc β μ
    have h₂ := bandElectronDensity_mem_Ioo hv β μ
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  · rintro ⟨hLow, hHigh⟩
    have hMono : StrictMono fun μ => bandElectronDensity νc β μ + bandElectronDensity νv β μ :=
      (bandElectronDensity_strictMono hc hβ).add (bandElectronDensity_strictMono hv hβ)
    have hCont : Continuous fun μ => bandElectronDensity νc β μ + bandElectronDensity νv β μ :=
      (bandElectronDensity_continuous νc β).add (bandElectronDensity_continuous νv β)
    have hBot := (bandElectronDensity_tendsto_atBot νc hβ).add
      (bandElectronDensity_tendsto_atBot νv hβ)
    have hTop := (bandElectronDensity_tendsto_atTop νc hβ).add
      (bandElectronDensity_tendsto_atTop νv hβ)
    obtain ⟨μ₁, h₁⟩ := (hBot.eventually_lt_const
      (by linarith : (0 : ℝ) + 0 < N + νv.real Set.univ)).exists
    obtain ⟨μ₂, h₂⟩ := (hTop.eventually_const_lt
      (by linarith : N + νv.real Set.univ < νc.real Set.univ + νv.real Set.univ)).exists
    obtain ⟨μ, hμ⟩ := mem_range_of_exists_le_of_exists_ge hCont ⟨μ₁, h₁.le⟩ ⟨μ₂, h₂.le⟩
    change bandElectronDensity νc β μ + bandElectronDensity νv β μ = N + νv.real Set.univ at hμ
    refine ⟨μ, ?_, fun μ' hμ' => ?_⟩
    · change bandElectronDensity νc β μ - bandHoleDensity νv β μ = N
      rw [bandHoleDensity_eq]
      linarith
    · change bandElectronDensity νc β μ' - bandHoleDensity νv β μ' = N at hμ'
      rw [bandHoleDensity_eq] at hμ'
      apply hMono.injective
      change bandElectronDensity νc β μ' + bandElectronDensity νv β μ' =
        bandElectronDensity νc β μ + bandElectronDensity νv β μ
      linarith

/-- Net doping at or above the conduction-band capacity leaves no neutral Fermi level. -/
theorem fermiDirac_neutrality_no_solution {νc νv : Measure ℝ} [IsFiniteMeasure νc]
    [IsFiniteMeasure νv] (hc : νc ≠ 0) (hv : νv ≠ 0) {β N : ℝ} (hN : νc.real Set.univ ≤ N) :
    ¬ ∃ μ : ℝ, bandElectronDensity νc β μ - bandHoleDensity νv β μ = N := by
  rintro ⟨μ, hμ⟩
  rw [bandHoleDensity_eq] at hμ
  linarith [(bandElectronDensity_mem_Ioo hc β μ).2, (bandElectronDensity_mem_Ioo hv β μ).2]

end Coelestis.MaterialsResponse
