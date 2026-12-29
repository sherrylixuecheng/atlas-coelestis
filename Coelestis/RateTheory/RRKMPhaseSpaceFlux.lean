import Coelestis.RateTheory.RRKMPhaseSpaceVolume

/-!
# RT-07 · The RRKM flux from a phase-space integral over the transition state

**What changes against RT-07.** `RateTheory.RRKM` takes `k(E) = N‡(E − E₀)/(h ρ(E))` as the
definition `rrkmRate`. `RateTheory.RRKMFluxDerivation` derives it from the one-way flux
`Φ(E) = (1/h) ∫_{p>0} (p/m) N‡(E − E₀ − p²/(2m)) dp`, but there the product form of the flux
(reaction-coordinate momentum times a transition-state count `N‡`) is the definition
`tstCumulativeFlux`, and `N‡` is an input function. `RateTheory.RRKMPhaseSpaceVolume` derives the
harmonic counts as phase-space volumes. Here the flux itself is written as a phase-space integral
over the whole transition-state phase space, for an arbitrary transition-state Hamiltonian
`H‡`, and the product form and the count `N‡` follow from it.

**Setting.** At the dividing surface `q_x = 0` the reaction coordinate has mass `m > 0` and
momentum `p`; the remaining `n` transition-state degrees of freedom have phase-space points
`z = (q, p) ∈ (Fin n → ℝ) × (Fin n → ℝ)` and Hamiltonian `H‡(z)`. A system on the surface has
total energy `E₀ + p²/(2m) + H‡(z)`. The one-way flux of systems of total energy at most `E`
through the surface, in units of `h^{n+1}` per phase-space cell, is
`Φ(E) = h^{−(n+1)} ∫ (p/m) 1[p > 0] 1[E₀ + p²/(2m) + H‡(z) ≤ E] dp dz`
(`tsPhaseSpaceFlux`; the surface delta function `δ(q_x)` has been integrated out). The
transition-state sum of states is `N‡(ε) = vol{H‡ ≤ ε}/hⁿ` (`phaseSpaceCount`).

Explicit assumptions on `H‡`: it is measurable; every energy region `{H‡ ≤ ε}` has finite
phase-space volume (bound transition-state motion); for the rate, `H‡ ≥ 0` (energies measured
from the bottom of the transition-state well) and the count is continuous at `E − E₀`.

**Model inputs (not derived).** As in `RRKMFluxDerivation`: the reactant is microcanonically
equilibrated at every energy, the surface is crossed at most once and the reaction coordinate is
classical. These remain the statistical assumptions of RRKM theory; trajectory studies show
they can fail (see the RT-07 note).

**Results.**
* `tsPhaseSpaceFlux_eq_tstCumulativeFlux`: the phase-space flux is the product form
  `tstCumulativeFlux m h E₀ N‡` with `N‡ = phaseSpaceCount h H‡`.
* `tsPhaseSpaceRate_eq_rrkmRate`: the microcanonical rate (energy derivative of the phase-space
  flux over the reactant density) is the RRKM formula `rrkmRate N‡ ρ h E₀ E`.
* `tsPhaseSpaceRate_harmonic_eq_kassel`: for a harmonic transition state (`n ≥ 1` oscillators)
  and a harmonic reactant (`n + 1` oscillators, density the derivative of its phase-space
  count), the rate is the Kassel rate `ν̄ (1 − E₀/E)ⁿ` at every energy. No state count or
  density is an input.

**Proof sketch.** Tonelli on `ℝ × Z`: for fixed `p > 0` the `z`-integral of the indicator is
`(p/m) · vol{H‡ ≤ E − E₀ − p²/(2m)}`. Finite volumes allow passing to `toReal`, and the Bochner
integral of the nonnegative product form equals the `toReal` of its lower Lebesgue integral.
The rate then follows from `tstMicrocanonicalRate_eq_rrkmRate`, and the harmonic case from
`tstMicrocanonicalRate_phaseSpace_eq_kassel`.

**Not covered.** The dynamical justification of microcanonical equilibrium and no recrossing;
quantum counts, tunnelling, angular momentum and reaction-path degeneracy.

Catalogue id: RT-07. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set Filter Topology

/-- Classical sum of states of a Hamiltonian `H` of `n` degrees of freedom: the phase-space
volume of `{H ≤ ε}` in units of `hⁿ`. -/
noncomputable def phaseSpaceCount {n : ℕ} (h : ℝ) (H : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (ε : ℝ) : ℝ :=
  (volume {z : (Fin n → ℝ) × (Fin n → ℝ) | H z ≤ ε}).toReal / h ^ n

/-- One-way flux through the dividing surface of the systems with total energy at most `E`,
as a phase-space integral over the reaction-coordinate momentum `p` and the transition-state
phase space `z`: `h^{−(n+1)} ∫ (p/m) 1[p > 0] 1[E₀ + p²/(2m) + H‡(z) ≤ E] dp dz`. -/
noncomputable def tsPhaseSpaceFlux {n : ℕ} (m h E₀ : ℝ)
    (Hts : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (E : ℝ) : ℝ :=
  (∫⁻ w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)),
      {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E}.indicator
        (fun w => ENNReal.ofReal (w.1 / m)) w).toReal / h ^ (n + 1)

/-- Microcanonical rate from the phase-space flux: the flux at energy `E` (energy derivative of
`tsPhaseSpaceFlux`) divided by the reactant density of states `ρ(E)`. -/
noncomputable def tsPhaseSpaceRate {n : ℕ} (m h E₀ : ℝ)
    (Hts : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (ρ : ℝ → ℝ) (E : ℝ) : ℝ :=
  deriv (tsPhaseSpaceFlux m h E₀ Hts) E / ρ E

/-- The harmonic phase-space count of `RRKMPhaseSpaceVolume` is `phaseSpaceCount` of the
harmonic Hamiltonian. -/
theorem phaseSpaceSumStates_eq_phaseSpaceCount {n : ℕ} (h : ℝ) (μ ν : Fin n → ℝ) :
    phaseSpaceSumStates h μ ν = phaseSpaceCount h (harmonicHamiltonian μ ν) := rfl

/-- The phase-space count is monotone when every energy region has finite volume. -/
theorem phaseSpaceCount_monotone {n : ℕ} (h : ℝ) (hh : 0 < h)
    (Hts : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (hfin : ∀ ε, volume {z : (Fin n → ℝ) × (Fin n → ℝ) | Hts z ≤ ε} ≠ ⊤) :
    Monotone (phaseSpaceCount h Hts) := by
  intro a b hab
  unfold phaseSpaceCount
  refine div_le_div_of_nonneg_right ?_ (pow_pos hh n).le
  refine ENNReal.toReal_mono (hfin b) (measure_mono fun z hz => ?_)
  exact le_trans (show Hts z ≤ a from hz) hab

/-- The phase-space count vanishes below the minimum `0` of a nonnegative Hamiltonian. -/
theorem phaseSpaceCount_of_neg {n : ℕ} (h : ℝ) (Hts : (Fin n → ℝ) × (Fin n → ℝ) → ℝ)
    (hnonneg : ∀ z, 0 ≤ Hts z) (ε : ℝ) (hε : ε < 0) : phaseSpaceCount h Hts ε = 0 := by
  unfold phaseSpaceCount
  have hempty : {z : (Fin n → ℝ) × (Fin n → ℝ) | Hts z ≤ ε} = ∅ := by
    ext z
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hε.trans_le (hnonneg z)
  rw [hempty, measure_empty, ENNReal.toReal_zero, zero_div]

/-- **Product form of the flux.** For `m > 0`, `h > 0` and a measurable transition-state
Hamiltonian whose energy regions have finite phase-space volume, the phase-space flux is
`(1/h) ∫_{p>0} (p/m) N‡(E − E₀ − p²/(2m)) dp` with `N‡ = phaseSpaceCount h H‡`. -/
theorem tsPhaseSpaceFlux_eq_tstCumulativeFlux {n : ℕ} (m h E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (Hts : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (hmeas : Measurable Hts)
    (hfin : ∀ ε, volume {z : (Fin n → ℝ) × (Fin n → ℝ) | Hts z ≤ ε} ≠ ⊤) (E : ℝ) :
    tsPhaseSpaceFlux m h E₀ Hts E = tstCumulativeFlux m h E₀ (phaseSpaceCount h Hts) E := by
  set V : ℝ → ENNReal := fun p =>
    volume {z : (Fin n → ℝ) × (Fin n → ℝ) | Hts z ≤ E - E₀ - p ^ 2 / (2 * m)} with hV
  -- Tonelli: integrate out the transition-state phase space.
  have hS : MeasurableSet
      {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E} := by
    have h1 : MeasurableSet {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < w.1} :=
      measurableSet_lt measurable_const measurable_fst
    have hq : Measurable fun w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
        E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 :=
      (measurable_const.add ((measurable_fst.pow_const 2).div_const _)).add
        (hmeas.comp measurable_snd)
    have h2 : MeasurableSet {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
        E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E} :=
      measurableSet_le hq measurable_const
    exact h1.inter h2
  have hf : Measurable fun w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) =>
      {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E}.indicator
        (fun w => ENNReal.ofReal (w.1 / m)) w :=
    (ENNReal.measurable_ofReal.comp (measurable_fst.div_const m)).indicator hS
  have hinner : ∀ p : ℝ,
      ∫⁻ z : (Fin n → ℝ) × (Fin n → ℝ),
        {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E}.indicator
          (fun w => ENNReal.ofReal (w.1 / m)) (p, z) =
        (Ioi (0 : ℝ)).indicator (fun p => ENNReal.ofReal (p / m) * V p) p := by
    intro p
    by_cases hp : 0 < p
    · rw [indicator_of_mem (show p ∈ Ioi (0 : ℝ) from hp)]
      have hfun : (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E}.indicator
            (fun w => ENNReal.ofReal (w.1 / m)) (p, z)) =
          {z : (Fin n → ℝ) × (Fin n → ℝ) | Hts z ≤ E - E₀ - p ^ 2 / (2 * m)}.indicator
            (fun _ => ENNReal.ofReal (p / m)) := by
        funext z
        by_cases hz : Hts z ≤ E - E₀ - p ^ 2 / (2 * m)
        · rw [indicator_of_mem (show z ∈ {z : (Fin n → ℝ) × (Fin n → ℝ) |
              Hts z ≤ E - E₀ - p ^ 2 / (2 * m)} from hz)]
          rw [indicator_of_mem (show (p, z) ∈ {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
              0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E} from ⟨hp, by
                simp only; linarith⟩)]
        · rw [indicator_of_notMem (show z ∉ {z : (Fin n → ℝ) × (Fin n → ℝ) |
              Hts z ≤ E - E₀ - p ^ 2 / (2 * m)} from hz)]
          rw [indicator_of_notMem (show (p, z) ∉ {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) |
              0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E} from fun hmem => hz (by
                have := hmem.2; simp only at this; linarith))]
      rw [hfun, lintegral_indicator_const (measurableSet_le hmeas measurable_const)]
    · rw [indicator_of_notMem (show p ∉ Ioi (0 : ℝ) from hp)]
      have hzero : (fun z : (Fin n → ℝ) × (Fin n → ℝ) =>
          {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E}.indicator
            (fun w => ENNReal.ofReal (w.1 / m)) (p, z)) = fun _ => 0 := by
        funext z
        refine indicator_of_notMem ?_ _
        intro hmem
        exact hp (show 0 < p ∧ E₀ + p ^ 2 / (2 * m) + Hts z ≤ E from hmem).1
      rw [hzero, lintegral_zero]
  have hL : (∫⁻ w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)),
      {w : ℝ × ((Fin n → ℝ) × (Fin n → ℝ)) | 0 < w.1 ∧ E₀ + w.1 ^ 2 / (2 * m) + Hts w.2 ≤ E}.indicator
        (fun w => ENNReal.ofReal (w.1 / m)) w) =
      ∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p / m) * V p := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hf.aemeasurable]
    rw [← lintegral_indicator measurableSet_Ioi]
    exact lintegral_congr fun p => hinner p
  -- The product form as a lower Lebesgue integral.
  have hNmeas : Measurable (phaseSpaceCount h Hts) :=
    (phaseSpaceCount_monotone h hh Hts hfin).measurable
  have hg : Measurable fun p : ℝ =>
      p / m * phaseSpaceCount h Hts (E - E₀ - p ^ 2 / (2 * m)) :=
    (measurable_id.div_const m).mul
      (hNmeas.comp (measurable_const.sub ((measurable_id.pow_const 2).div_const _)))
  have hR : (∫ p in Ioi (0 : ℝ), p / m * phaseSpaceCount h Hts (E - E₀ - p ^ 2 / (2 * m))) =
      (∫⁻ p in Ioi (0 : ℝ), ENNReal.ofReal (p / m) * V p).toReal * (1 / h ^ n) := by
    rw [integral_eq_lintegral_of_nonneg_ae ?_ hg.aestronglyMeasurable]
    · rw [setLIntegral_congr_fun measurableSet_Ioi (g := fun p =>
          ENNReal.ofReal (p / m) * V p * ENNReal.ofReal (1 / h ^ n)) ?_]
      · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
      · intro p hp
        have hp' : (0 : ℝ) < p := hp
        simp only [phaseSpaceCount, hV]
        rw [div_eq_mul_one_div ((volume _).toReal), ← mul_assoc,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (div_nonneg hp'.le hm.le),
          ENNReal.ofReal_toReal (hfin _)]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
      have hp' : (0 : ℝ) < p := hp
      simp only [Pi.zero_apply]
      exact mul_nonneg (div_nonneg hp'.le hm.le)
        (div_nonneg ENNReal.toReal_nonneg (pow_pos hh n).le)
  unfold tsPhaseSpaceFlux tstCumulativeFlux
  rw [hL, hR, pow_succ]
  field_simp

/-- **RRKM formula from the phase-space flux.** For `m > 0`, `h > 0` and a measurable,
nonnegative transition-state Hamiltonian whose energy regions have finite phase-space volume,
the microcanonical rate (flux at energy `E` over the reactant density `ρ(E)`) is the RRKM
formula `N‡(E − E₀)/(h ρ(E))` with `N‡ = phaseSpaceCount h H‡`, and `0` at and below threshold,
whenever `N‡` is continuous at `E − E₀`. -/
theorem tsPhaseSpaceRate_eq_rrkmRate {n : ℕ} (m h E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (Hts : (Fin n → ℝ) × (Fin n → ℝ) → ℝ) (hmeas : Measurable Hts)
    (hnonneg : ∀ z, 0 ≤ Hts z)
    (hfin : ∀ ε, volume {z : (Fin n → ℝ) × (Fin n → ℝ) | Hts z ≤ ε} ≠ ⊤) (ρ : ℝ → ℝ) (E : ℝ)
    (hcont : ContinuousAt (phaseSpaceCount h Hts) (E - E₀)) :
    tsPhaseSpaceRate m h E₀ Hts ρ E = rrkmRate (phaseSpaceCount h Hts) ρ h E₀ E := by
  have hfun : tsPhaseSpaceFlux m h E₀ Hts = tstCumulativeFlux m h E₀ (phaseSpaceCount h Hts) :=
    funext (tsPhaseSpaceFlux_eq_tstCumulativeFlux m h E₀ hm hh Hts hmeas hfin)
  have hrate : tsPhaseSpaceRate m h E₀ Hts ρ E =
      tstMicrocanonicalRate m h E₀ (phaseSpaceCount h Hts) ρ E := by
    unfold tsPhaseSpaceRate tstMicrocanonicalRate
    rw [hfun]
  rw [hrate]
  exact tstMicrocanonicalRate_eq_rrkmRate m h E₀ hm _ ρ
    (phaseSpaceCount_monotone h hh Hts hfin) (phaseSpaceCount_of_neg h Hts hnonneg) E hcont

/-- **Kassel rate from phase-space Hamiltonians.** With a harmonic transition state of `n ≥ 1`
oscillators (masses `μ‡`, frequencies `ν‡`) and, as reactant density, the energy derivative of
the phase-space count of `n + 1` harmonic reactant oscillators, the rate from the phase-space
flux is the Kassel rate `ν̄ (1 − E₀/E)ⁿ` at every energy. -/
theorem tsPhaseSpaceRate_harmonic_eq_kassel {n : ℕ} (hn : 0 < n) (m h : ℝ)
    (μ ν : Fin (n + 1) → ℝ) (μts νts : Fin n → ℝ) (E₀ : ℝ) (hm : 0 < m) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (hμts : ∀ i, 0 < μts i) (hνts : ∀ i, 0 < νts i)
    (hE₀ : 0 < E₀) (E : ℝ) :
    tsPhaseSpaceRate m h E₀ (harmonicHamiltonian μts νts)
        (deriv (phaseSpaceSumStates h μ ν)) E =
      kasselRate ν νts E₀ E := by
  have hmeas : Measurable (harmonicHamiltonian μts νts) := by
    unfold harmonicHamiltonian
    fun_prop
  have hfin : ∀ ε, volume {z : (Fin n → ℝ) × (Fin n → ℝ) |
      harmonicHamiltonian μts νts z ≤ ε} ≠ ⊤ := by
    intro ε
    have hsub : {z : (Fin n → ℝ) × (Fin n → ℝ) | harmonicHamiltonian μts νts z ≤ ε} ⊆
        {z : (Fin n → ℝ) × (Fin n → ℝ) | harmonicHamiltonian μts νts z ≤ max ε 0} :=
      fun z hz => le_trans (show harmonicHamiltonian μts νts z ≤ ε from hz) (le_max_left ε 0)
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [harmonic_phaseVolume μts νts hμts hνts _ (le_max_right ε 0)]
    exact ENNReal.ofReal_ne_top
  have hfun : tsPhaseSpaceFlux m h E₀ (harmonicHamiltonian μts νts) =
      tstCumulativeFlux m h E₀ (phaseSpaceSumStates h μts νts) :=
    funext (tsPhaseSpaceFlux_eq_tstCumulativeFlux m h E₀ hm hh _ hmeas hfin)
  unfold tsPhaseSpaceRate
  rw [hfun]
  exact tstMicrocanonicalRate_phaseSpace_eq_kassel hn m h μ ν μts νts E₀ hm hh hμ hν hμts hνts
    hE₀ E

end Coelestis.RateTheory
