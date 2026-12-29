import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedGapBound
import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedDeterminant

/-!
# Joint finite-box limits for the switched homogeneous electric field

A compact transverse momentum bound gives a compact interval of
positive transverse masses. If the normalized longitudinal log
persistence were to miss its Schwinger reference in that compact
region at arbitrarily late stages, select a violating cell at each
such stage. Its mass sequence contradicts the longitudinal
mass-family comparison. This gives uniform convergence of the
longitudinal comparison throughout compact transverse regions.

The physical finite-time mode setting is the constant pulse of
Gavrilov and Gitman, arXiv:hep-th/9603152, Sec. III A. The
finite-grid regulator hypotheses below are specific to that model.
For the proper-time contour interpretation the fixed real-axis start
`δ` lies in `(0, π/(2b)]`.
Catalogue parent QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- On every compact transverse region the actual longitudinal rate
tracks the mass-dependent Schwinger log loss uniformly as the
longitudinal regulators and the transverse mesh vary together. -/
theorem schwinger_switched_compact_transverse_match (b m : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    (∀ n j k, k ∈ bins n → IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
      (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) →
    ∀ K ε : ℝ, 0 ≤ K → 0 < ε →
      ∀ᶠ n in atTop, ∀ j, ‖schwingerTransverseCellPoint n j‖ ≤ K →
        |(∑ k ∈ bins n, -Real.log (1 - schwingerPositiveEnergyWeight
          (p n k + b * T n) (M n j) (u n j k (T n)) (v n j k (T n)))) / (L n * T n) -
          (b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n j) ^ 2 / b)))| ≤ ε := by
  sorry

/-- The expanding square of transverse labels used by the mesh
construction eventually contains the cell of every point in each
bounded transverse region. -/
theorem schwinger_expanding_square_exhausts (cells : ℕ → Finset (ℤ × ℤ))
    (hSquare : ∀ n : ℕ, let K := ((n : ℤ) + 1) ^ 2
      (Finset.Icc (-K) K).product (Finset.Icc (-K) K) ⊆ cells n) :
    ∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K →
      (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋) ∈ cells n := by
  sorry

/-- The integrated physical two-spin cell loss converges along any
common regulator sequence satisfying the longitudinal growth and
switching conditions and eventually containing every bounded
transverse region. No ordering between the longitudinal and
transverse refinements is required. -/
theorem schwinger_switched_joint_cell_integral_tendsto (b m δ : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ))
    (u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    (∀ n j k, k ∈ bins n → IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
      (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) →
    Tendsto (fun n => ∫ x : ℝ × ℝ,
      schwingerSwitchedCellLoss b m (L n) (T n) n (cells n) (bins n) (u n) (v n) x)
      atTop (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
  sorry

/-- Integrating the finite two-spin step function gives exactly the
normalized imaginary trace-log of the finite Dirac overlap block. -/
theorem schwinger_switched_cell_integral_eq_determinant (b m L T r : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hT : 0 ≤ T) (Npos Nneg : ℕ) (n : ℕ)
    (cells : Finset (ℤ × ℤ)) (u v : (ℤ × ℤ) → ℤ → ℝ → ℂ) :
    let M := fun j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun k : ℤ => (2 * Real.pi / L) * (k : ℝ)
    let bins := schwingerSwitchedLongitudinalBins b L T r Npos Nneg
    (∀ j ∈ cells, ∀ k ∈ bins, IsSchwingerDiracMode b (p k) (M j) (u j k) (v j k) ∧
      (∀ t, Complex.normSq (u j k t) + Complex.normSq (v j k t) = 1) ∧
      schwingerPositiveEnergyWeight (p k) (M j) (u j k 0) (v j k 0) = 0) →
    (∫ x : ℝ × ℝ, schwingerSwitchedCellLoss b m L T n cells bins u v x) =
      2 * (schwingerSwitchedMeshAction b m L T r Npos Nneg n cells u v).im /
        (L * T * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2) := by
  sorry

/-- Global Dirac initial-value solutions supply the negative-band
prepared modes. Their normalized finite determinant imaginary
density converges under the joint regulator hypotheses. -/
theorem schwinger_switched_joint_determinant_tendsto (b m δ : ℝ) (hb : 0 < b) (hm : 0 < m)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hWidth : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (cells : ℕ → Finset (ℤ × ℤ)) :
    let J := fun n (x : ℝ × ℝ) => (⌊((n : ℝ) + 1) * x.1⌋, ⌊((n : ℝ) + 1) * x.2⌋)
    let M := fun n j => Real.sqrt (m ^ 2 + (schwingerTransverseCellPoint n j).1 ^ 2 +
      (schwingerTransverseCellPoint n j).2 ^ 2)
    let p := fun n (k : ℤ) => (2 * Real.pi / L n) * (k : ℝ)
    (∀ K : ℝ, ∀ᶠ n in atTop, ∀ x : ℝ × ℝ, ‖x‖ ≤ K → J n x ∈ cells n) →
    ∃ u v : ℕ → (ℤ × ℤ) → ℤ → ℝ → ℂ,
      (∀ n j k, IsSchwingerDiracMode b (p n k) (M n j) (u n j k) (v n j k) ∧
        (∀ t, Complex.normSq (u n j k t) + Complex.normSq (v n j k t) = 1) ∧
        schwingerPositiveEnergyWeight (p n k) (M n j) (u n j k 0) (v n j k 0) = 0) ∧
      Tendsto (fun n =>
        2 * (schwingerSwitchedMeshAction b m (L n) (T n) (r n) (Npos n) (Nneg n)
          n (cells n) (u n) (v n)).im /
          (L n * T n * (2 * Real.pi) ^ 2 * ((n : ℝ) + 1) ^ 2))
        atTop (𝓝 (schwingerCausalProperTimeDecay b m δ)) := by
  sorry

end Coelestis.QuantumFieldTheory
