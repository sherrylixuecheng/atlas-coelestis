import Coelestis.QuantumFieldTheory.GoldstoneWeakSpectralAtom
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# QF-11 · Subsequence convergence of the Goldstone energy probes

A uniform eventual bound on total finite-volume field strength gives a
subsequence and a finite positive measure reproducing the limits of all
Goldstone cutoff integrals. These probes vanish from energy two onward, so
the proof replaces energies above two by two and applies compactness on
the resulting energy interval. The conclusion concerns these infrared
probes. Full weak convergence of the original spectra would require
control of weight escaping to infinite energy.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A bounded field strength ensures convergence for every Goldstone probe
along a common strictly increasing subsequence. -/
theorem goldstone_spectral_probe_subsequence {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ≥0) (a : ∀ n, ι n → ℂ) {M : ℝ}
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure ℝ≥0), StrictMono φ ∧
      ∀ k : ℕ, Tendsto
        (fun n => ∑ i, goldstoneSoftCutoff k (E (φ n) i) * ‖a (φ n) i‖ ^ 2)
        atTop (𝓝 (∫ x, goldstoneSoftCutoff k x ∂(μ : Measure ℝ≥0))) := by
  classical
  let I := Icc (0 : ℝ≥0) 2
  let : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let clamp (x : ℝ≥0) : I := ⟨min x 2, zero_le, min_le_right _ _⟩
  have hContinuous (k : ℕ) : Continuous (goldstoneSoftCutoff k) := by
    unfold goldstoneSoftCutoff
    exact continuous_const.max
      (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_subtypeVal)))
  have hClamp (k : ℕ) (x : ℝ≥0) : goldstoneSoftCutoff k (clamp x).val = goldstoneSoftCutoff k x := by
    by_cases hx : x ≤ 2
    · simp [clamp, min_eq_left hx]
    have hzero (y : ℝ≥0) (hy : 2 ≤ y) : goldstoneSoftCutoff k y = 0 := by
      have hy' : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hy0 : (0 : ℝ) ≤ (y : ℝ) := y.property
      have hprod : (y : ℝ) ≤ ((k : ℝ) + 1) * (y : ℝ) := by
        nlinarith only [mul_nonneg hk hy0]
      have hnonpos : 2 - ((k : ℝ) + 1) * (y : ℝ) ≤ 0 := by linarith
      exact max_eq_left ((min_le_right _ _).trans hnonpos)
    rw [hzero x (le_of_not_ge hx)]
    simpa [clamp, min_eq_right (le_of_not_ge hx)] using hzero 2 le_rfl
  let ν (n : ℕ) : FiniteMeasure I := ⟨
    Measure.sum (fun i => ENNReal.ofReal (‖a n i‖ ^ 2) • Measure.dirac (clamp (E n i))), by
      constructor
      rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
      exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)⟩
  have hMass (n : ℕ) : (ν n).mass = Real.toNNReal (∑ i, ‖a n i‖ ^ 2) := by
    change (Measure.sum (fun i => ENNReal.ofReal (‖a n i‖ ^ 2) •
      Measure.dirac (clamp (E n i))) univ).toNNReal = _
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖a n i‖)]
    rfl
  let probes (ρ : FiniteMeasure I) (k : ℕ) : ℝ :=
    ∫ x, goldstoneSoftCutoff k x.val ∂(ρ : Measure I)
  have hProbes : Continuous probes := by
    apply continuous_pi
    intro k
    exact FiniteMeasure.continuous_integral_continuousMap
      (⟨fun x : I => goldstoneSoftCutoff k x.val,
        (hContinuous k).comp continuous_subtypeVal⟩ : C(I, ℝ))
  have hIntegral (n k : ℕ) : probes (ν n) k =
      ∑ i, goldstoneSoftCutoff k (E n i) * ‖a n i‖ ^ 2 := by
    change (∫ x : I, goldstoneSoftCutoff k x.val ∂Measure.sum (fun i =>
      ENNReal.ofReal (‖a n i‖ ^ 2) • Measure.dirac (clamp (E n i)))) = _
    rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype]
    apply Finset.sum_congr rfl
    intro i _
    rw [hClamp, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  -- Extract in the countable probe coordinates, which form a first-countable space.
  let bounded := {ρ : FiniteMeasure I | ρ.mass ≤ M.toNNReal}
  have hCompact : IsCompact (probes '' bounded) :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace I M.toNNReal).image hProbes
  have hMem : ∀ᶠ n in atTop, probes (ν n) ∈ probes '' bounded := by
    filter_upwards [hField] with n hn
    refine ⟨ν n, ?_, rfl⟩
    change (ν n).mass ≤ M.toNNReal
    rw [hMass]
    exact Real.toNNReal_mono hn
  obtain ⟨_, ⟨ρ, _, rfl⟩, φ, hφ, hLimit⟩ :=
    hCompact.tendsto_subseq' hMem.frequently
  let embed : I → ℝ≥0 := Subtype.val
  have hEmbed : Measurable embed := continuous_subtypeVal.measurable
  refine ⟨φ, ρ.map embed, hφ, fun k => ?_⟩
  have h := tendsto_pi_nhds.mp hLimit k
  change Tendsto (fun n => probes (ν (φ n)) k) atTop (𝓝 (probes ρ k)) at h
  simp_rw [hIntegral] at h
  rw [FiniteMeasure.toMeasure_map, integral_map hEmbed.aemeasurable
    (hContinuous k).aestronglyMeasurable]
  exact h

end Coelestis.QuantumFieldTheory
