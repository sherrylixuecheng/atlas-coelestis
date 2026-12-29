import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Coelestis.QuantumFieldTheory.AtomicOSReconstruction

/-!
# QF-20 · Effective energy of a finite Euclidean spectral correlator

For a finite set of real energies with nonnegative spectral weights, use
the Euclidean-time two-point function C(t) = ∑ wᵢ exp(−Eᵢt).
It is the zero-to-t entry of the finite reflected kernel. Its negative
logarithmic derivative is the mean energy under the time-tilted weights.
If an occupied lowest mode is separated from all higher energies by δ > 0,
the effective energy lies above that lowest energy and the error is
bounded by an explicit constant times exp(−δt).

The spectral weights and energies are supplied. This is a finite Euclidean
time argument, before any reconstruction of a continuum Wightman distribution
or identification of its Lorentz-invariant spectral measure.
Catalogue id: QF-20. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Filter
open scoped NNReal Topology

/-- Temporal Euclidean correlator as a finite spectral sum. -/
noncomputable def finiteEuclideanCorrelator {ι : Type*} [Fintype ι] (E w : ι → ℝ)
    (t : ℝ) : ℝ :=
  ∑ i, w i * Real.exp (-(E i) * t)

/-- The finite spectral mean energy under Euclidean evolution. -/
noncomputable def finiteEuclideanEffectiveEnergy {ι : Type*} [Fintype ι] (E w : ι → ℝ)
    (t : ℝ) : ℝ :=
  (∑ i, E i * (w i * Real.exp (-(E i) * t))) / finiteEuclideanCorrelator E w t

/-- The temporal sum is the entry from zero to t of the reflected kernel. -/
theorem finite_euclidean_correlator_os_entry {ι : Type*} [Fintype ι] (E w : ι → ℝ) (t : ℝ≥0) :
    finiteOSKernel E w (![0, t] : Fin 2 → ℝ≥0) 0 1 = (finiteEuclideanCorrelator E w t : ℂ) := by
  simp [finiteOSKernel, finiteEuclideanCorrelator]

/-- The logarithmic decay rate equals the effective energy. -/
theorem finite_euclidean_effective_energy_log_derivative {ι : Type*} [Fintype ι]
    (E w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) (t : ℝ) :
    HasDerivAt (fun s => -Real.log (finiteEuclideanCorrelator E w s))
      (finiteEuclideanEffectiveEnergy E w t) t := by
  classical
  have hPos : 0 < finiteEuclideanCorrelator E w t := by
    unfold finiteEuclideanCorrelator
    exact (mul_pos hj (Real.exp_pos _)).trans_le (Finset.single_le_sum
      (fun i _ => mul_nonneg (hw i) (Real.exp_pos _).le) (Finset.mem_univ j))
  have hTerm (i : ι) : HasDerivAt (fun s : ℝ => w i * Real.exp (-(E i) * s))
      (-(E i * (w i * Real.exp (-(E i) * t)))) t := by
    apply ((((hasDerivAt_id' t).const_mul (-(E i))).exp).const_mul (w i)).congr_deriv
    ring
  have hC : HasDerivAt (finiteEuclideanCorrelator E w)
      (-(∑ i, E i * (w i * Real.exp (-(E i) * t)))) t := by
    change HasDerivAt (fun s : ℝ => ∑ i, w i * Real.exp (-(E i) * s)) _ t
    simpa only [Finset.sum_neg_distrib] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i)
  apply (hC.log hPos.ne').neg.congr_deriv
  simp [finiteEuclideanEffectiveEnergy, neg_div]

/-- The occupied bottom mode controls the effective-energy error at positive time. -/
theorem finite_euclidean_effective_energy_gap {ι : Type*} [Fintype ι] (E w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hMin : ∀ i, E j ≤ E i) (hGap : ∀ i, E j < E i → δ ≤ E i - E j) :
    0 ≤ finiteEuclideanEffectiveEnergy E w t - E j ∧
      finiteEuclideanEffectiveEnergy E w t - E j ≤
        ((∑ i, (E i - E j) * w i) / w j) * Real.exp (-δ * t) := by
  classical
  let μ := E j
  let v : ι → ℝ := fun i => w i * Real.exp (-(E i - μ) * t)
  let S := ∑ i, v i
  let R := ∑ i, (E i - μ) * v i
  let W := ∑ i, (E i - μ) * w i
  have hv (i : ι) : 0 ≤ v i := mul_nonneg (hw i) (Real.exp_pos _).le
  have hS : w j ≤ S := by
    have h := Finset.single_le_sum (f := v) (fun i _ => hv i) (Finset.mem_univ j)
    simpa [v, μ, S] using h
  have hSpos : 0 < S := hj.trans_le hS
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => mul_nonneg (sub_nonneg.mpr (hMin i)) (hv i)
  have hFactor (i : ι) : w i * Real.exp (-(E i) * t) = Real.exp (-μ * t) * v i := by
    dsimp only [v]
    calc
      _ = w i * Real.exp (-μ * t + -(E i - μ) * t) := by
        congr 2
        ring
      _ = _ := by rw [Real.exp_add]; ring
  have hC : finiteEuclideanCorrelator E w t = Real.exp (-μ * t) * S := by
    simp only [finiteEuclideanCorrelator, hFactor, S, Finset.mul_sum]
  have hNum : (∑ i, E i * (w i * Real.exp (-(E i) * t))) =
      Real.exp (-μ * t) * (R + μ * S) := by
    simp only [hFactor, R, S, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hShift : finiteEuclideanEffectiveEnergy E w t - μ = R / S := by
    rw [finiteEuclideanEffectiveEnergy, hC, hNum,
      mul_div_mul_left _ _ (Real.exp_pos _).ne', add_div, mul_div_cancel_right₀ _ hSpos.ne']
    ring
  have hUpper : R ≤ W * Real.exp (-δ * t) := by
    dsimp only [R, W]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases he : E i = μ
    · simp [he]
    · have hStrict : μ < E i := (hMin i).lt_of_ne (Ne.symm he)
      have hExp : Real.exp (-(E i - μ) * t) ≤ Real.exp (-δ * t) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (hGap i hStrict)) ht)
      dsimp only [v]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hExp (mul_nonneg (sub_nonneg.mpr (hMin i)) (hw i))
  change 0 ≤ finiteEuclideanEffectiveEnergy E w t - μ ∧
    finiteEuclideanEffectiveEnergy E w t - μ ≤ (W / w j) * Real.exp (-δ * t)
  rw [hShift]
  refine ⟨div_nonneg hR hSpos.le, ?_⟩
  calc
    R / S ≤ R / w j := div_le_div_of_nonneg_left hR hj hS
    _ ≤ (W * Real.exp (-δ * t)) / w j := div_le_div_of_nonneg_right hUpper hj.le
    _ = _ := by ring


/-- The effective energy tends to the lowest occupied energy at late Euclidean time. -/
theorem finite_euclidean_effective_energy_tendsto {ι : Type*} [Fintype ι] (E w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) {δ : ℝ} (hδ : 0 < δ)
    (hMin : ∀ i, E j ≤ E i) (hGap : ∀ i, E j < E i → δ ≤ E i - E j) :
    Tendsto (finiteEuclideanEffectiveEnergy E w) atTop (𝓝 (E j)) := by
  let B := (∑ i, (E i - E j) * w i) / w j
  have hExp : Tendsto (fun t : ℝ => Real.exp (-δ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hδ)).2 tendsto_id)
  have hRate : Tendsto (fun t : ℝ => B * Real.exp (-δ * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp.const_mul B
  have hNear : ∀ᶠ t : ℝ in atTop,
      0 ≤ finiteEuclideanEffectiveEnergy E w t - E j ∧
        finiteEuclideanEffectiveEnergy E w t - E j ≤ B * Real.exp (-δ * t) :=
    (eventually_ge_atTop (0 : ℝ)).mono fun _ ht =>
      finite_euclidean_effective_energy_gap E w hw j hj hδ ht hMin hGap
  have h := squeeze_zero' (hNear.mono fun _ hz => hz.1) (hNear.mono fun _ hz => hz.2) hRate
  simpa only [zero_add, sub_add_cancel] using h.add_const (E j)

end Coelestis.QuantumFieldTheory
