import Coelestis.QuantumFieldTheory.SchwingerVacuumDecay

/-!
# Vacuum persistence from finite spinor mode products (QF-25 supplement)

For independent modes grouped into bins, the negative log of the persistence
product is additive in the bins. Dominated convergence then yields the
Schwinger rate when the normalized bin log densities are measurable, dominated
and pointwise consistent with the supplied constant-field distribution.
Constructing such bins from Dirac modes and deriving their occupation remain open.
-/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false


/-- Independent-mode persistence product, grouped by occupation and multiplicity. -/
noncomputable def spinorVacuumProduct {ι : Type*} (bins : Finset ι)
    (count : ι → ℕ) (occupation : ι → ℝ) : ℝ :=
  ∏ i ∈ bins, (1 - occupation i) ^ count i

/-- The normalized negative log persistence is additive in bins. -/
theorem spinorVacuumProduct_rate {ι : Type*} (bins : Finset ι)
    (count : ι → ℕ) (occupation : ι → ℝ) (vol : ℝ)
    (hOccupation : ∀ i ∈ bins, occupation i < 1) :
    -Real.log (spinorVacuumProduct bins count occupation) / vol =
      ∑ i ∈ bins, (count i : ℝ) / vol * (-Real.log (1 - occupation i)) := by
  rw [spinorVacuumProduct, Real.log_prod (fun i hi =>
    pow_ne_zero _ (sub_pos.mpr (hOccupation i hi)).ne')]
  rw [← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.log_pow]
  ring

/-- Dominated, pointwise consistent log densities give the constant-field spinor
series as the limit of normalized finite-product log rates. -/
theorem spinorVacuumProduct_rate_tendsto
    (bins : ℕ → Finset ℕ) (count : ℕ → ℕ → ℕ) (occupation : ℕ → ℕ → ℝ)
    (vol : ℕ → ℝ) (density : ℕ → ℝ × ℝ → ℝ) (bound : ℝ × ℝ → ℝ)
    (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (hOccupation : ∀ n i, i ∈ bins n → occupation n i < 1)
    (hDensity : ∀ n, AEStronglyMeasurable (density n))
    (hBound : Integrable bound)
    (hDom : ∀ n, ∀ᵐ p, ‖density n p‖ ≤ bound p)
    (hBinIntegral : ∀ n, (∫ p, density n p) =
      ∑ i ∈ bins n, (count n i : ℝ) / vol n * (-Real.log (1 - occupation n i)))
    (hPointwise : ∀ᵐ p : ℝ × ℝ,
      Tendsto (fun n => density n p) atTop
        (𝓝 ((2 * b / (2 * Real.pi) ^ 3) * (-Real.log (1 - schwingerModeOccupation b m p.1 p.2))))) :
    Tendsto (fun n => -Real.log (spinorVacuumProduct (bins n) (count n) (occupation n)) /
      vol n) atTop
      (𝓝 (b ^ 2 / (4 * Real.pi ^ 3) * ∑' k : ℕ,
        Real.exp (-(k + 1 : ℝ) * Real.pi * m ^ 2 / b) / (k + 1 : ℝ) ^ 2)) := by
  have hIntegral := tendsto_integral_of_dominated_convergence
    bound hDensity hBound hDom hPointwise
  rw [integral_const_mul, schwinger_vacuum_decay_series b m hb hm] at hIntegral
  convert hIntegral using 1
  funext n
  rw [spinorVacuumProduct_rate _ _ _ _ (hOccupation n), hBinIntegral]
end Coelestis.QuantumFieldTheory
