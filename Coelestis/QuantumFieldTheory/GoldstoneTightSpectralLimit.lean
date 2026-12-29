import Coelestis.QuantumFieldTheory.GoldstoneBoundaryAtomAssembly
import Coelestis.QuantumFieldTheory.FiniteMassSpectralMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# QF-11 · Weak subsequential Goldstone energy spectra under a field moment bound

The finite-volume spectral measures are weighted by squared field overlaps.
An eventual bound on their first energy moment gives a uniform upper-energy
tail bound. Together with an eventual bound on their total weights, this
gives a common subsequence whose original spectra converge against every
bounded continuous energy test. The local boundary budget, persistent
charge-field pairing and bounded charge strength then give the lower bound
on the zero-energy atom in this measure.

This is an energy measure. Its identification with a joint relativistic
energy–momentum spectrum and a massless one-particle pole remains open.
For the relativistic problem, see Goldstone, Salam and Weinberg,
Phys. Rev. 127, 965–970 (1962), §III, DOI 10.1103/PhysRev.127.965.
The compactness step uses Mathlib's finite-measure Prokhorov theorem.

Catalogue parent: QF-11. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal NNReal Topology

namespace Coelestis.QuantumFieldTheory

/-- A common weakly convergent subsequence of the original spectral measures
exists when the field strength and first field energy moment are bounded. -/
theorem goldstone_tight_field_spectrum_subsequence {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ≥0) (a : ∀ n, ι n → ℂ) {M C : ℝ}
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (E n i : ℝ) * ‖a n i‖ ^ 2) ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure ℝ≥0), StrictMono φ ∧
      ∀ f : BoundedContinuousFunction ℝ≥0 ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 * f (E (φ n) i))
        atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ≥0))) := by
  classical
  let ν (n : ℕ) : FiniteMeasure ℝ≥0 := ⟨finiteMassSpectralMeasure (E n) (a n), by
    constructor
    simp only [finiteMassSpectralMeasure, _root_.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)⟩
  have hMass (n : ℕ) : (ν n).mass = (∑ i, ‖a n i‖ ^ 2).toNNReal := by
    change (finiteMassSpectralMeasure (E n) (a n) univ).toNNReal = _
    simp only [finiteMassSpectralMeasure, _root_.sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖a n i‖)]
    rfl
  let windows (k : ℕ) : Set ℝ≥0 := Icc 0 ((k : ℝ≥0) + 1)
  let tailBound (k : ℕ) : ℝ≥0 := C.toNNReal / ((k : ℝ≥0) + 1)
  have hDecay : Tendsto tailBound atTop (𝓝 0) := by
    apply NNReal.tendsto_coe.mp
    simpa [tailBound, NNReal.coe_div, div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C.toNNReal : ℝ)
  have hCompact := isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le
    M.toNNReal hDecay (K := windows) (fun _ => isCompact_Icc)
    (Or.inl (inferInstance : NormalSpace ℝ≥0))
  have hTail (n k : ℕ) (hn : (∑ i, (E n i : ℝ) * ‖a n i‖ ^ 2) ≤ C) :
      ν n (windows k)ᶜ ≤ tailBound k := by
    let radius : ℝ := (k : ℝ) + 1
    have hRadius : 0 < radius := by dsimp [radius]; positivity
    have hWindow : MeasurableSet (windows k)ᶜ := isClosed_Icc.measurableSet.compl
    have hIntegral : ((ν n) (windows k)ᶜ : ℝ) =
        ∑ i, ‖a n i‖ ^ 2 * ((windows k)ᶜ).indicator (fun _ => (1 : ℝ)) (E n i) := by
      rw [← FiniteMeasure.measureReal_eq_coe_coeFn, ← integral_indicator_one hWindow]
      exact finite_mass_spectral_integral (E n) (a n) _
    have hTailReal : ((ν n) (windows k)ᶜ : ℝ) ≤ (C.toNNReal : ℝ) / radius := by
      rw [hIntegral]
      apply (le_div_iff₀ hRadius).2
      rw [Finset.sum_mul]
      refine (Finset.sum_le_sum fun i _ => ?_).trans
        (hn.trans (Real.le_coe_toNNReal C))
      by_cases hi : E n i ∈ (windows k)ᶜ
      · have hLower : (k : ℝ≥0) + 1 ≤ E n i := by
          apply le_of_not_ge
          exact fun h => hi ⟨zero_le, h⟩
        have hLowerReal : radius ≤ (E n i : ℝ) := by
          dsimp [radius]
          exact_mod_cast hLower
        rw [indicator_of_mem hi, mul_one]
        calc
          _ ≤ ‖a n i‖ ^ 2 * (E n i : ℝ) := mul_le_mul_of_nonneg_left hLowerReal (sq_nonneg _)
          _ = _ := mul_comm _ _
      · rw [indicator_of_notMem hi, mul_zero, zero_mul]
        positivity
    apply NNReal.coe_le_coe.mp
    simpa [tailBound, radius, NNReal.coe_div] using hTailReal
  have hMem : ∀ᶠ n in atTop, (ν n).mass ≤ M.toNNReal ∧
      ∀ k, ν n (windows k)ᶜ ≤ tailBound k := by
    filter_upwards [hField, hFieldMoment] with n hn hnMoment
    exact ⟨(hMass n).trans_le (Real.toNNReal_mono hn), fun k => hTail n k hnMoment⟩
  obtain ⟨μ, _, hCluster⟩ := hCompact.exists_mapClusterPt_of_frequently hMem.frequently
  -- For a nonzero finite measure, mass and normalized measure determine weak convergence.
  have hSubsequence : ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (ν ∘ φ) atTop (𝓝 μ) := by
    by_cases hμ : μ = 0
    · subst μ
      obtain ⟨φ, hφ, hLimit⟩ :=
        (hCluster.continuousAt_comp FiniteMeasure.continuous_mass.continuousAt).tendsto_subseq
      exact ⟨φ, hφ, FiniteMeasure.tendsto_zero_of_tendsto_zero_mass hLimit⟩
    · let coordinates (ρ : FiniteMeasure ℝ≥0) := (ρ.mass, ρ.normalize)
      have hContinuous : ContinuousAt coordinates μ :=
        FiniteMeasure.continuous_mass.continuousAt.prodMk
          (FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id hμ)
      obtain ⟨φ, hφ, hLimit⟩ := (hCluster.continuousAt_comp hContinuous).tendsto_subseq
      exact ⟨φ, hφ, FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass
        hLimit.snd_nhds hLimit.fst_nhds⟩
  obtain ⟨φ, hφ, hLimit⟩ := hSubsequence
  refine ⟨φ, μ, hφ, fun f => ?_⟩
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hLimit f
  change Tendsto (fun n => ∫ x, f x ∂finiteMassSpectralMeasure (E (φ n)) (a (φ n)))
    atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ≥0))) at h
  simpa only [finite_mass_spectral_integral] using h

/-- With a bounded first field energy moment, the boundary budget forces
a zero-energy atom in a weak subsequential limit of the original spectra. -/
theorem goldstone_tight_atom_of_boundary_budget
    {ι X : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)]
    [∀ n, DecidableEq (X n)]
    (E : ∀ n, ι n → ℝ≥0) (o : ∀ n, ι n) (Q : ∀ n, Matrix (ι n) (ι n) ℂ)
    (a : ∀ n, ι n → ℂ) (sites boundary : ∀ n, Finset (X n))
    (H : ∀ n, X n → Matrix (ι n) (ι n) ℂ) (budget : ℕ → ℝ) {b K M C : ℝ}
    (hb : 0 < b) (hK : 0 < K)
    (hGround : ∀ n, E n (o n) = 0) (hExcited : ∀ n i, i ≠ o n → 0 < E n i)
    (hHerm : ∀ n i, Q n (o n) i = conj (Q n i (o n)))
    (hChargeCenter : ∀ n, Q n (o n) (o n) = 0) (hFieldCenter : ∀ n, a n (o n) = 0)
    (hHamiltonian : ∀ n, (∑ x ∈ sites n, H n x) =
      Matrix.diagonal (fun i => ((E n i : ℝ) : ℂ)))
    (hInterior : ∀ n x, x ∈ sites n → x ∉ boundary n → H n x * Q n = Q n * H n x)
    (hLocalBound : ∀ n x, x ∈ sites n → x ∈ boundary n →
      (goldstoneDoubleComm (Q n) (H n x) (o n) (o n)).re ≤ budget n)
    (hBoundary : Tendsto (fun n => (((sites n).filter (· ∈ boundary n)).card : ℝ) * budget n)
      atTop (𝓝 0))
    (hPair : ∀ᶠ n in atTop, b ≤ ‖∑ i, Q n i (o n) * a n i‖)
    (hCharge : ∀ᶠ n in atTop, (∑ i, ‖Q n i (o n)‖ ^ 2) ≤ K)
    (hField : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hFieldMoment : ∀ᶠ n in atTop, (∑ i, (E n i : ℝ) * ‖a n i‖ ^ 2) ≤ C) :
    ∃ (φ : ℕ → ℕ) (μ : FiniteMeasure ℝ≥0), StrictMono φ ∧
      (∀ f : BoundedContinuousFunction ℝ≥0 ℝ, Tendsto
        (fun n => ∑ i, ‖a (φ n) i‖ ^ 2 * f (E (φ n) i))
        atTop (𝓝 (∫ x, f x ∂(μ : Measure ℝ≥0)))) ∧
      b ^ 2 / K ≤ (μ : Measure ℝ≥0).real {0} := by
  obtain ⟨φ, μ, hφ, hWeak⟩ := goldstone_tight_field_spectrum_subsequence E a hField hFieldMoment
  refine ⟨φ, μ, hφ, hWeak, ?_⟩
  have hCofinal := hφ.tendsto_atTop
  have hProbe (k : ℕ) : Tendsto
      (fun n => ∑ i, goldstoneSoftCutoff k (E (φ n) i) * ‖a (φ n) i‖ ^ 2)
      atTop (𝓝 (∫ x, goldstoneSoftCutoff k x ∂(μ : Measure ℝ≥0))) := by
    let f : BoundedContinuousFunction ℝ≥0 ℝ := BoundedContinuousFunction.mkOfBound
      ⟨goldstoneSoftCutoff k, by
        unfold goldstoneSoftCutoff
        exact continuous_const.max
          (continuous_const.min (continuous_const.sub (continuous_const.mul continuous_subtypeVal)))⟩
      1 (fun x y => by
        change dist (goldstoneSoftCutoff k x) (goldstoneSoftCutoff k y) ≤ 1
        have hLower (z : ℝ≥0) : 0 ≤ goldstoneSoftCutoff k z := le_max_left _ _
        have hUpper (z : ℝ≥0) : goldstoneSoftCutoff k z ≤ 1 :=
          max_le zero_le_one (min_le_left _ _)
        rw [Real.dist_eq]
        exact abs_le.mpr ⟨by linarith [hLower x, hUpper y], by linarith [hUpper x, hLower y]⟩)
    simpa only [f, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk, mul_comm]
      using hWeak f
  exact goldstone_atom_of_boundary_budget
    (ι := fun n => ι (φ n)) (X := fun n => X (φ n))
    (fun n => E (φ n)) (fun n => o (φ n)) (fun n => Q (φ n)) (fun n => a (φ n))
    (fun n => sites (φ n)) (fun n => boundary (φ n)) (fun n => H (φ n)) (budget ∘ φ)
    hb hK (fun n => hGround (φ n)) (fun n => hExcited (φ n))
    (fun n => hHerm (φ n)) (fun n => hChargeCenter (φ n)) (fun n => hFieldCenter (φ n))
    (fun n => hHamiltonian (φ n)) (fun n => hInterior (φ n)) (fun n => hLocalBound (φ n))
    (hBoundary.comp hCofinal) (hCofinal.eventually hPair) (hCofinal.eventually hCharge)
    (hCofinal.eventually hField) (μ : Measure ℝ≥0) hProbe

end Coelestis.QuantumFieldTheory
