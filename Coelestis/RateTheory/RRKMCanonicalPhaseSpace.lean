import Coelestis.RateTheory.RRKMReactantDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# RT-07 · Canonical averaging of the harmonic phase-space RRKM rate

The reactant has (n+1) independent harmonic modes of positive masses and frequencies.
For every measurable energy observable, integration against reactant phase volume equals
integration against the harmonic density of states on the positive energy axis. The density uses
unit phase cells here because the cell normalization cancels from the canonical quotient.

The one-way flux rate through the planar transition-state surface has (n) transverse harmonic
modes, a positive reaction-coordinate mass, a positive threshold, and a positive phase-cell constant.
Integrating this rate against the reactant Boltzmann distribution gives the Arrhenius expression.
The proof uses the harmonic sublevel volumes to identify the pushforward measure, then applies
the microcanonical flux and thermal averaging theorems. Microcanonical equilibration, a
separable reaction coordinate and no recrossing are the physical conditions for interpreting the
flux as a reaction rate. Quantum counting, tunnelling and collisional fall-off lie outside this model.

Catalogue id: RT-07. Writer: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.RateTheory

open MeasureTheory Set

/-- Integrate a measurable energy observable over harmonic reactant phase space by weighting
the energy integral with the classical density of states in unit phase cells. -/
theorem harmonic_phaseSpace_integral_energy {n : ℕ} (μ ν : Fin (n + 1) → ℝ)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (F : ℝ → ℝ) (hF : Measurable F) :
    (∫ z, F (harmonicHamiltonian μ ν z)) =
      ∫ E in Ioi (0 : ℝ), classicalDensity 1 ν E * F E := by
  let D := (Ioi (0 : ℝ)).indicator (classicalDensity 1 ν)
  let P := Measure.map (harmonicHamiltonian μ ν) volume
  let Q := volume.withDensity (fun E => ENNReal.ofReal (D E))
  have hH : Measurable (harmonicHamiltonian μ ν) := by
    unfold harmonicHamiltonian
    fun_prop
  have hD : Measurable D := by
    apply Measurable.indicator _ measurableSet_Ioi
    unfold classicalDensity
    fun_prop
  have hDpos : ∀ b ∈ Ioi (0 : ℝ), 0 ≤ classicalDensity 1 ν b := by
    intro b hb
    unfold classicalDensity
    exact div_nonneg (pow_nonneg (le_of_lt hb) n)
      (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => mul_nonneg zero_le_one (hν i).le))
  have hC : ∀ b, P (Iic b) = Q (Iic b) ∧ P (Iic b) ≠ ⊤ := by
    intro b
    rw [show P (Iic b) = volume {z | harmonicHamiltonian μ ν z ≤ b} from
      Measure.map_apply hH measurableSet_Iic, show Q (Iic b) = ∫⁻ x in Iic b, ENNReal.ofReal (D x)
      from withDensity_apply _ measurableSet_Iic]
    have hrestrict : (∫⁻ x in Iic b, ENNReal.ofReal (D x)) =
        ∫⁻ x in Ioc 0 b, ENNReal.ofReal (classicalDensity 1 ν x) := by
      have hIndicator : (fun x => ENNReal.ofReal (D x)) =
          (Ioi (0 : ℝ)).indicator (fun x => ENNReal.ofReal (classicalDensity 1 ν x)) := by
        funext x
        by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [D, hx]
      rw [hIndicator, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi]
      rfl
    rw [hrestrict]
    by_cases hb : 0 ≤ b
    · rw [harmonic_phaseVolume μ ν hμ hν b hb]
      refine ⟨?_, ENNReal.ofReal_ne_top⟩
      have hIntegrable : IntegrableOn (classicalDensity 1 ν) (Ioc 0 b) := by
        have hcd : Continuous (classicalDensity 1 ν) := by
          unfold classicalDensity
          fun_prop
        exact (hcd.intervalIntegrable 0 b).1
      have hNN : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] classicalDensity 1 ν := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hDpos x hx.1
      rw [← ofReal_integral_eq_lintegral_ofReal hIntegrable hNN,
        ← intervalIntegral.integral_of_le hb]
      congr 1
      unfold classicalDensity
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      simp only [one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hprod : 0 < ∏ i, ν i := Finset.prod_pos fun i _ => hν i
      have hfact : (0 : ℝ) < (n.factorial : ℝ) := by positivity
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      field_simp [hprod.ne', hfact.ne', hn.ne'] <;> ring
    · have hEmpty : {z | harmonicHamiltonian μ ν z ≤ b} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hNonneg : 0 ≤ harmonicHamiltonian μ ν z := by
          unfold harmonicHamiltonian
          refine Finset.sum_nonneg fun i _ => ?_
          have hμi := hμ i
          positivity
        exact hb (hNonneg.trans hz)
      have hIoc : Ioc 0 b = ∅ := Ioc_eq_empty (fun hlt => hb hlt.le)
      simp [hEmpty, hIoc]
  have hPQ : P = Q := by
    apply Measure.ext_of_Ioc' P Q
    · intro a b _
      exact ne_top_of_le_ne_top (hC b).2 (measure_mono fun _ hx => hx.2)
    · intro a b hab
      rw [← Iic_sdiff_Iic,
        measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic (hC a).2,
        measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic
          (by rw [← (hC a).1]; exact (hC a).2),
        (hC a).1, (hC b).1]
  calc
    (∫ z, F (harmonicHamiltonian μ ν z)) = ∫ E, F E ∂P :=
      (integral_map hH.aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ E in Ioi (0 : ℝ), classicalDensity 1 ν E * F E := by
      rw [hPQ]
      change (∫ E, F E ∂volume.withDensity (ENNReal.ofReal ∘ D)) = _
      rw [integral_withDensity_eq_integral_toReal_smul
        (ENNReal.measurable_ofReal.comp hD)
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards [] with E
      by_cases hE : E ∈ Ioi (0 : ℝ)
      · simp [Function.comp_apply, D, hE, ENNReal.toReal_ofReal (hDpos E hE), smul_eq_mul]
      · simp [Function.comp_apply, D, hE]

/-- The Boltzmann average of the classical one-way phase-space flux rate over harmonic reactant
phase space is the Arrhenius rate. -/
theorem tsPhaseSpaceRate_harmonic_canonical_average {n : ℕ} (hn : 0 < n) (m h E₀ : ℝ)
    (μ ν : Fin (n + 1) → ℝ) (μts νts : Fin n → ℝ) (hm : 0 < m) (hh : 0 < h)
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i) (hμts : ∀ i, 0 < μts i) (hνts : ∀ i, 0 < νts i)
    (hE₀ : 0 < E₀) (kB T : ℝ) (hkB : 0 < kB) (hT : 0 < T) :
    (∫ z, tsPhaseSpaceRate m h E₀ (harmonicHamiltonian μts νts)
        (deriv (phaseSpaceCount h (harmonicHamiltonian μ ν))) (harmonicHamiltonian μ ν z) *
        Real.exp (-harmonicHamiltonian μ ν z / (kB * T))) /
      (∫ z, Real.exp (-harmonicHamiltonian μ ν z / (kB * T))) =
      ((∏ i, ν i) / ∏ i, νts i) * Real.exp (-E₀ / (kB * T)) := by
  have hRate (E : ℝ) :
      tsPhaseSpaceRate m h E₀ (harmonicHamiltonian μts νts)
          (deriv (phaseSpaceCount h (harmonicHamiltonian μ ν))) E =
        rrkmRate (classicalSumStates 1 νts) (classicalDensity 1 ν) 1 E₀ E := by
    rw [tsPhaseSpaceRate_harmonic_eq_kassel_of_reactantVolume hn m h μ ν μts νts E₀ hm hh hμ
      hν hμts hνts hE₀ E, rrkm_classical_eq_kassel 1 ν νts E₀ one_pos hν hνts hE₀ E]
  simp_rw [hRate]
  have hBoltz : Measurable (fun E : ℝ => Real.exp (-E / (kB * T))) := by fun_prop
  have hRRKM : Measurable (rrkmRate (classicalSumStates 1 νts) (classicalDensity 1 ν) 1 E₀) := by
    unfold rrkmRate classicalSumStates classicalDensity
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (by fun_prop)
  rw [harmonic_phaseSpace_integral_energy μ ν hμ hν
    (fun E => rrkmRate (classicalSumStates 1 νts) (classicalDensity 1 ν) 1 E₀ E *
      Real.exp (-E / (kB * T))) (hRRKM.mul hBoltz),
    harmonic_phaseSpace_integral_energy μ ν hμ hν _ hBoltz]
  simp only [← mul_assoc, mul_comm (classicalDensity 1 ν _) (rrkmRate _ _ _ _ _)]
  exact rrkm_classical_thermal_average 1 ν νts E₀ one_pos hν hνts hE₀ kB T hkB hT

end Coelestis.RateTheory
