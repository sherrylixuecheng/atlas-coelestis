import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedInteriorBox
import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedNoncrossing

/-!
# Physical occupation of the interior crossing modes of a switched pulse (QF-25)

The state is prepared with zero positive-energy weight at switch-on,
then propagated by the normalized Dirac mode equation and measured
against the instantaneous positive-energy projector at switch-off.
A centered incoming solution supplies a comparison solution for every
longitudinal momentum by time translation. The determinant of two
solutions of the same trace-zero Dirac equation stays constant. It
bounds the difference of their diabatic occupations and supplies a
phase-independent estimate directly on the measured switched weight.

The finite-pulse and asymptotic negative-energy preparations are used
in the sense of Cohen and McGady, Phys. Rev. D 78, 036008 (2008),
Sec. II, arXiv:0807.1117. This result concerns one fixed transverse mass.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators

namespace Coelestis.QuantumFieldTheory

/-- The interior occupation converges uniformly for all positive
transverse masses bounded by `Mmax`. The reference asymptotics are
used at each mass separately. Inverse-momentum bounds determine a
single switch margin for all those masses. -/
theorem schwinger_switched_interior_occupation_mass_uniform (b Mmax : ℝ)
    (hb : 0 < b) (hMmax : 0 < Mmax) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ (M k T : ℝ) (u v : ℝ → ℂ),
      0 < M → M ≤ Mmax → k ≤ -(b * R) → b * R ≤ k + b * T →
      IsSchwingerDiracMode b k M u v →
      (∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) →
      schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0 →
      |schwingerPositiveEnergyWeight (k + b * T) M (u T) (v T) -
        Real.exp (-Real.pi * M ^ 2 / b)| ≤ ε := by
  sorry

/-- The positive-energy probability measured after a switched pulse
approaches the constant-field occupation uniformly as the crossing
moves farther from both switches. -/
theorem schwinger_switched_interior_occupation_uniform (b M : ℝ)
    (hb : 0 < b) (hM : 0 < M) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ (k T : ℝ) (u v : ℝ → ℂ),
      k ≤ -(b * R) → b * R ≤ k + b * T →
      IsSchwingerDiracMode b k M u v →
      (∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) →
      schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0 →
      |schwingerPositiveEnergyWeight (k + b * T) M (u T) (v T) -
        Real.exp (-Real.pi * M ^ 2 / b)| ≤ ε := by
  sorry

/-- A positive lower transverse mass gives one survival floor and a
uniform logarithmic error for the interior modes on the whole compact
mass interval. -/
theorem schwinger_switched_interior_log_mass_uniform (b m Mmax : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hRange : m ≤ Mmax) (ε : ℝ) (hε : 0 < ε) :
    ∃ R > 0, ∀ (M k T : ℝ) (u v : ℝ → ℂ),
      m ≤ M → M ≤ Mmax → k ≤ -(b * R) → b * R ≤ k + b * T →
      IsSchwingerDiracMode b k M u v →
      (∀ x, Complex.normSq (u x) + Complex.normSq (v x) = 1) →
      schwingerPositiveEnergyWeight k M (u 0) (v 0) = 0 →
      let q := schwingerPositiveEnergyWeight (k + b * T) M (u T) (v T)
      let q₀ := Real.exp (-Real.pi * M ^ 2 / b)
      (1 - Real.exp (-Real.pi * m ^ 2 / b)) / 2 ≤ 1 - q ∧
      |(-Real.log (1 - q)) - (-Real.log (1 - q₀))| ≤ ε := by
  sorry

/-- On compact transverse mass intervals the normalized interior loss
tracks its mass-dependent reference value, even with a varying mass. -/
theorem schwinger_switched_interior_mass_family_box_tendsto (b m Mmax : ℝ)
    (hb : 0 < b) (hm : 0 < m) (hRange : m ≤ Mmax) (M : ℕ → ℝ)
    (hM : ∀ n, m ≤ M n ∧ M n ≤ Mmax)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n) (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (u v : ℕ → ℕ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      IsSchwingerDiracMode b (-(b * schwingerCrossingTime b (L n) j)) (M n) (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) → ∀ x,
      Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      schwingerPositiveEnergyWeight (-(b * schwingerCrossingTime b (L n) j)) (M n)
        (u n j 0) (v n j 0) = 0) :
    let q := fun n j => schwingerPositiveEnergyWeight
      ((-(b * schwingerCrossingTime b (L n) j)) + b * T n) (M n) (u n j (T n)) (v n j (T n))
    (∀ᶠ n in atTop, ∀ j ∈ schwingerInteriorBins b (L n) (T n) (r n), q n j < 1) ∧
    Tendsto (fun n => (∑ j ∈ schwingerInteriorBins b (L n) (T n) (r n),
      (-Real.log (1 - q n j)) / (L n * T n)) -
      (b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * (M n) ^ 2 / b))))
      atTop (𝓝 0) := by
  sorry

/-- The logarithmic rate of the physically prepared and measured
interior modes converges in the growing longitudinal box. -/
theorem schwinger_switched_interior_physical_box_tendsto (b M : ℝ)
    (hb : 0 < b) (hM : 0 < M)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n) (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (u v : ℕ → ℕ → ℝ → ℂ)
    (hMode : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      IsSchwingerDiracMode b (-(b * schwingerCrossingTime b (L n) j)) M (u n j) (v n j))
    (hNorm : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) → ∀ x,
      Complex.normSq (u n j x) + Complex.normSq (v n j x) = 1)
    (hPrepare : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      schwingerPositiveEnergyWeight (-(b * schwingerCrossingTime b (L n) j)) M
        (u n j 0) (v n j 0) = 0) :
    let q := fun n j => schwingerPositiveEnergyWeight
      ((-(b * schwingerCrossingTime b (L n) j)) + b * T n) M (u n j (T n)) (v n j (T n))
    (∀ᶠ n in atTop, ∀ j ∈ schwingerInteriorBins b (L n) (T n) (r n), q n j < 1) ∧
    Tendsto (fun n => ∑ j ∈ schwingerInteriorBins b (L n) (T n) (r n),
      (-Real.log (1 - q n j)) / (L n * T n)) atTop
      (𝓝 ((b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * M ^ 2 / b))))) := by
  sorry

end Coelestis.QuantumFieldTheory
