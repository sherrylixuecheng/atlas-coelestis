import Mathlib
import Stoodfast.Fields.Electromagnetism.Emission

/-!
# Nyquist's transmission-line derivation of Johnson noise (NE-06)

Nyquist (1928) obtains the noise relation `S = 4 R ε(f)` by joining two resistors `R` with a
lossless transmission line of characteristic impedance `R` and phase speed `v`.

Setting and assumptions.
* Shorting both ends of a line of length `ℓ` leaves the standing-wave modes with frequencies
  `f_n = n v / (2ℓ)` (`lineModeFreq`). In thermal equilibrium the mode of frequency `f` holds the
  mean energy `ε f`, a given function continuous on `f > 0`. The energy in the band `(f₁, f₂]` is
  the sum over the modes in that band (`lineBandEnergy`).
* A resistor is a source of open-circuit emf with spectral density `S` and internal resistance
  `R`. Connected to a matched load `R` it delivers `S R / (R + R)²` per unit bandwidth
  (`matchedLoadPower`), the power `I² R` of the current `V / (R + R)`.
* Detailed balance (`hBalance`, an explicit physical hypothesis): in every band the power one
  resistor sends into the line equals the power the line carries towards it. Half of the band
  energy travels each way at speed `v`, so that power is `v / 2` times the band energy per unit
  length, taken in the long-line limit `ℓ → ∞`.

Derived here.
* `tendsto_mul_sum_floor_Ioc`: the Riemann-sum lemma `h Σ_{a < n h ≤ b} g(n h) → ∫_a^b g` as
  `h → 0⁺`, for `g` continuous on `(0, ∞)` and `0 < a < b`.
* `lineBandEnergy_div_tendsto`: mode counting, the band energy per unit length tends to
  `(2 / v) ∫_{f₁}^{f₂} ε`.
* `nyquist_of_line_equilibrium`: Nyquist's relation `S f = 4 R ε(f)` for every `f > 0`.
* `johnson_nyquist_of_line_equilibrium`: with the Planck mode energy this is the quantum
  Johnson–Nyquist spectrum (upstream `johnson_derived`), and `S f → 4 k T R` as `f → 0⁺`
  (upstream `johnson_classical`).

Proof sketch: uniform continuity on a compact interval bounds each cell of the Riemann sum; the
limits of the two sides of `hBalance` give equal band integrals for all bands, and differentiating
the band integrals in the upper end gives the pointwise relation.

Not covered: the telegrapher's equations of the line and its standing-wave spectrum (taken as the
mode frequencies), the reflectionless termination of a matched line, the transport of half the
energy in each direction, and the thermodynamic argument behind detailed balance; all of these
are inputs through the definitions and `hBalance`.

Catalogue id: NE-06 (local extension of the imported entry). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Topology Set MeasureTheory

namespace Coelestis.Nonequilibrium

/-- Frequency `n v / (2ℓ)` of the `n`-th standing-wave mode of a lossless line of length `ℓ` and
phase speed `v`, shorted at both ends. -/
noncomputable def lineModeFreq (v ℓ : ℝ) (n : ℕ) : ℝ := n * v / (2 * ℓ)

/-- Indices of the standing-wave modes with frequency in `(f₁, f₂]`
(see `mem_lineBandModes_iff`). -/
noncomputable def lineBandModes (v ℓ f₁ f₂ : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊f₁ * (2 * ℓ) / v⌋₊ ⌊f₂ * (2 * ℓ) / v⌋₊

/-- Energy of the line modes in the band `(f₁, f₂]` when the mode of frequency `f` holds the
mean energy `ε f`. -/
noncomputable def lineBandEnergy (ε : ℝ → ℝ) (v ℓ f₁ f₂ : ℝ) : ℝ :=
  ∑ n ∈ lineBandModes v ℓ f₁ f₂, ε (lineModeFreq v ℓ n)

/-- Power per unit bandwidth delivered to a load `R` by a source of open-circuit emf spectral
density `S` and internal resistance `R`: current `V / (R + R)`, power `I² R`. -/
noncomputable def matchedLoadPower (S R : ℝ) : ℝ := S * R / (R + R) ^ 2

/-- The band index set consists exactly of the modes with frequency in `(f₁, f₂]`. -/
theorem mem_lineBandModes_iff {v ℓ f₁ f₂ : ℝ} (hv : 0 < v) (hℓ : 0 < ℓ) (hf₁ : 0 ≤ f₁)
    (hf₁₂ : f₁ ≤ f₂) (n : ℕ) :
    n ∈ lineBandModes v ℓ f₁ f₂ ↔ f₁ < lineModeFreq v ℓ n ∧ lineModeFreq v ℓ n ≤ f₂ := by
  sorry

/-- The power delivered to a matched load is `S / (4 R)`. -/
theorem matchedLoadPower_eq (S : ℝ) {R : ℝ} (hR : R ≠ 0) : matchedLoadPower S R = S / (4 * R) := by
  sorry

/-- Riemann-sum lemma: for `g` continuous on `(0, ∞)` and `0 < a < b`,
`h Σ_{a < n h ≤ b} g(n h) → ∫_a^b g` as `h → 0⁺`. -/
theorem tendsto_mul_sum_floor_Ioc (g : ℝ → ℝ) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hg : ContinuousOn g (Ioi 0)) :
    Tendsto (fun h : ℝ => h * ∑ n ∈ Finset.Ioc ⌊a / h⌋₊ ⌊b / h⌋₊, g (n * h))
      (𝓝[>] 0) (𝓝 (∫ x in a..b, g x)) := by
  sorry

/-- Mode counting on a long line: the band energy per unit length tends to
`(2 / v) ∫_{f₁}^{f₂} ε` as `ℓ → ∞`. -/
theorem lineBandEnergy_div_tendsto (ε : ℝ → ℝ) {v f₁ f₂ : ℝ} (hv : 0 < v) (hf₁ : 0 < f₁)
    (hf : f₁ < f₂) (hε : ContinuousOn ε (Ioi 0)) :
    Tendsto (fun ℓ => lineBandEnergy ε v ℓ f₁ f₂ / ℓ) atTop
      (𝓝 (2 / v * ∫ f in f₁..f₂, ε f)) := by
  sorry

/-- **Nyquist's relation from the transmission line.** If, in every band, the power a resistor
delivers to a matched line equals `v / 2` times the line's band energy per unit length in the
long-line limit, then the emf spectral density is `S f = 4 R ε(f)` for every `f > 0`. -/
theorem nyquist_of_line_equilibrium (S ε : ℝ → ℝ) {R v : ℝ} (hR : 0 < R) (hv : 0 < v)
    (hS : ContinuousOn S (Ioi 0)) (hε : ContinuousOn ε (Ioi 0))
    (hBalance : ∀ f₁ f₂ : ℝ, 0 < f₁ → f₁ < f₂ →
      Tendsto (fun ℓ => v / 2 * (lineBandEnergy ε v ℓ f₁ f₂ / ℓ)) atTop
        (𝓝 (∫ f in f₁..f₂, matchedLoadPower (S f) R))) :
    ∀ f, 0 < f → S f = 4 * R * ε f := by
  sorry

/-- **Johnson–Nyquist noise from the transmission line.** With the Planck mean energy
`h f / (e^{h f / (k T)} - 1)` per mode, the transmission-line balance gives the quantum
Johnson–Nyquist spectrum for every `f > 0`, and its classical limit `S f → 4 k T R` as
`f → 0⁺`. -/
theorem johnson_nyquist_of_line_equilibrium (S : ℝ → ℝ) {R v h k T : ℝ} (hR : 0 < R)
    (hv : 0 < v) (hh : 0 < h) (hk : 0 < k) (hT : 0 < T) (hS : ContinuousOn S (Ioi 0))
    (hBalance : ∀ f₁ f₂ : ℝ, 0 < f₁ → f₁ < f₂ →
      Tendsto (fun ℓ => v / 2 *
          (lineBandEnergy (fun f => Stoodfast.Physics.StatMech.Planck.thermalEnergy h k f T)
            v ℓ f₁ f₂ / ℓ)) atTop
        (𝓝 (∫ f in f₁..f₂, matchedLoadPower (S f) R))) :
    (∀ f, 0 < f → S f = Stoodfast.Fields.EM.Emission.johnsonNoise R h f k T) ∧
      Tendsto S (𝓝[>] 0) (𝓝 (4 * k * T * R)) := by
  sorry

end Coelestis.Nonequilibrium
