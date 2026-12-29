import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import CoelestisStatements.QuantumFieldTheory.AtomicOSReconstruction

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
  sorry

/-- The logarithmic decay rate equals the effective energy. -/
theorem finite_euclidean_effective_energy_log_derivative {ι : Type*} [Fintype ι]
    (E w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) (t : ℝ) :
    HasDerivAt (fun s => -Real.log (finiteEuclideanCorrelator E w s))
      (finiteEuclideanEffectiveEnergy E w t) t := by
  sorry

/-- The occupied bottom mode controls the effective-energy error at positive time. -/
theorem finite_euclidean_effective_energy_gap {ι : Type*} [Fintype ι] (E w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) {δ t : ℝ} (hδ : 0 < δ) (ht : 0 ≤ t)
    (hMin : ∀ i, E j ≤ E i) (hGap : ∀ i, E j < E i → δ ≤ E i - E j) :
    0 ≤ finiteEuclideanEffectiveEnergy E w t - E j ∧
      finiteEuclideanEffectiveEnergy E w t - E j ≤
        ((∑ i, (E i - E j) * w i) / w j) * Real.exp (-δ * t) := by
  sorry


/-- The effective energy tends to the lowest occupied energy at late Euclidean time. -/
theorem finite_euclidean_effective_energy_tendsto {ι : Type*} [Fintype ι] (E w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (j : ι) (hj : 0 < w j) {δ : ℝ} (hδ : 0 < δ)
    (hMin : ∀ i, E j ≤ E i) (hGap : ∀ i, E j < E i → δ ≤ E i - E j) :
    Tendsto (finiteEuclideanEffectiveEnergy E w) atTop (𝓝 (E j)) := by
  sorry

end Coelestis.QuantumFieldTheory
