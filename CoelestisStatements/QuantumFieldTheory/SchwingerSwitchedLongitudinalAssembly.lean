import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedEdgeBands
import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedInteriorOccupation
import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedNoncrossing
import CoelestisStatements.QuantumFieldTheory.SchwingerProductLimit

/-!
# Switched Schwinger longitudinal vacuum persistence (QF-25)

At one fixed transverse mass, the regulated periodic longitudinal box
contains the interior crossings, the two switching bands and finite
portions of both far noncrossing tails. Each momentum label is counted
once, including when an interior crossing meets the closed edge band.
All physical occupations are measured after evolving a normalized
negative-energy preparation. The positive no-pair floor on each finite
mode justifies the log-product identity. Growing the longitudinal box,
pulse duration and switching margin under the stated simultaneous
limits gives the fixed-transverse-channel Schwinger logarithmic rate.
The noncrossing estimates are uniform in both longitudinal tail cutoffs.

The transverse continuum and identification with the imaginary part of
the renormalized effective action involve further limits.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- First positive-tail index and its successive larger momenta. -/
noncomputable def schwingerPositiveTailIndex (L P : ℝ) (i : ℕ) : ℤ :=
  ⌊P / (2 * Real.pi / L)⌋ + 1 + (i : ℤ)

/-- First negative-tail index and its successive smaller momenta. -/
noncomputable def schwingerNegativeTailIndex (b L T P : ℝ) (i : ℕ) : ℤ :=
  ⌈(-P - b * T) / (2 * Real.pi / L)⌉ - 1 - (i : ℤ)

/-- The regulated set of periodic longitudinal momenta. The two tail
cutoffs can be sent to infinity at arbitrary rates. -/
noncomputable def schwingerSwitchedLongitudinalBins
    (b L T r : ℝ) (Npos Nneg : ℕ) : Finset ℤ :=
  ((schwingerInteriorBins b L T r).image (fun j : ℕ => -(j : ℤ)) ∪
    schwingerSwitchEdgeBins b L T (b * r)) ∪
    (Finset.range Npos).image (schwingerPositiveTailIndex L (b * r)) ∪
    (Finset.range Nneg).image (schwingerNegativeTailIndex b L T (b * r))

/-- For masses in a fixed positive compact interval, the physical
longitudinal log-persistence rate tracks its mass-dependent Schwinger
reference. Both longitudinal tail cutoffs may vary independently. -/
theorem schwinger_switched_longitudinal_mass_family_tendsto (b m Mmax : ℝ) (hb : 0 < b)
    (hm : 0 < m) (hRange : m ≤ Mmax) (M : ℕ → ℝ) (hM : ∀ n, m ≤ M n ∧ M n ≤ Mmax)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (u v : ℕ → ℤ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      IsSchwingerDiracMode b ((2 * Real.pi / L n) * (j : ℝ)) (M n) (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      ∀ x, Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      schwingerPositiveEnergyWeight ((2 * Real.pi / L n) * (j : ℝ)) (M n) (u n j 0) (v n j 0) = 0) :
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    let q := fun n (j : ℤ) => schwingerPositiveEnergyWeight
      ((2 * Real.pi / L n) * (j : ℝ) + b * T n) (M n) (u n j (T n)) (v n j (T n))
    (∀ n j, j ∈ bins n → q n j < 1) ∧
      Tendsto (fun n =>
        -Real.log (spinorVacuumProduct (bins n) (fun _ => 1) (q n)) / (L n * T n) -
          (b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n) ^ 2 / b))))
        atTop (𝓝 0) := by
  sorry

/-- The switched product made from physical positive-energy occupation
at the end of the pulse has the fixed-transverse-channel Schwinger rate. -/
theorem schwinger_switched_longitudinal_product_tendsto (b M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n) (hFar : ∀ n, 2 * M ≤ b * r n)
    (hGrowL : Tendsto L atTop atTop) (hGrowT : Tendsto T atTop atTop)
    (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hThin : Tendsto (fun n => (b * r n) ^ 2 / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (Npos Nneg : ℕ → ℕ) (u v : ℕ → ℤ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      IsSchwingerDiracMode b ((2 * Real.pi / L n) * (j : ℝ)) M (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      ∀ x, Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n) →
      schwingerPositiveEnergyWeight ((2 * Real.pi / L n) * (j : ℝ)) M (u n j 0) (v n j 0) = 0) :
    let bins := fun n => schwingerSwitchedLongitudinalBins b (L n) (T n) (r n) (Npos n) (Nneg n)
    let q := fun n (j : ℤ) => schwingerPositiveEnergyWeight
      ((2 * Real.pi / L n) * (j : ℝ) + b * T n) M (u n j (T n)) (v n j (T n))
    (∀ n j, j ∈ bins n → q n j < 1) ∧
      Tendsto (fun n => -Real.log (spinorVacuumProduct (bins n) (fun _ => 1) (q n)) / (L n * T n))
        atTop (𝓝 ((b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * M ^ 2 / b))))) := by
  sorry

end Coelestis.QuantumFieldTheory
