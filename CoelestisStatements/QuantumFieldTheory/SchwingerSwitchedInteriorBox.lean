import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedEnergyFrame
import CoelestisStatements.QuantumFieldTheory.SchwingerSwitchedVacuumComparison

/-!
# Switched Schwinger interior crossing modes in a growing longitudinal box

The pulse runs from time zero to T. A retained mode crosses at time
s = 2πj/(bL) in (r, T-r], where L is the longitudinal box length and
r is a time margin. The incoming constant-sweep solution is evaluated
at -s and, for the reflected outgoing frame, at s-T. Thus the same
centered incoming mode controls all retained longitudinal modes at a
fixed transverse mass M > 0. The natural floor count controls the
number of retained modes per unit length and duration. The endpoint
leakage budget goes to zero and the retained independent-mode
log-persistence density tends to the constant-field contribution of
one transverse channel. The endpoint energy eigenvectors and the
corresponding phase choices are supplied. The estimates exclude
noncrossing modes, the omitted endpoint strips and the transverse
continuum limit.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Longitudinal mode indices with crossing times in the trimmed pulse. -/
noncomputable def schwingerInteriorBins (b L T r : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊b * L / (2 * Real.pi) * r⌋₊ ⌊b * L / (2 * Real.pi) * (T - r)⌋₊

/-- The time of vanishing kinetic momentum in a mode of momentum -2πj/L. -/
noncomputable def schwingerCrossingTime (b L : ℝ) (j : ℕ) : ℝ :=
  (j : ℝ) / (b * L / (2 * Real.pi))

/-- Normalized endpoint vectors in the negative-energy eigenspaces.
The displayed row is sufficient for the energy-frame error estimate. -/
def IsSchwingerInteriorEndpoints (b M s T : ℝ) (X₀ X₁ : ℂ × ℂ) : Prop :=
  Complex.normSq X₀.1 + Complex.normSq X₀.2 = 1 ∧
    Complex.normSq X₁.1 + Complex.normSq X₁.2 = 1 ∧
    (M : ℂ) * X₀.1 - (-(b * s) : ℝ) * X₀.2 =
      -(Real.sqrt ((-(b * s)) ^ 2 + M ^ 2) : ℂ) * X₀.2 ∧
    (↑(b * (T - s)) : ℂ) * X₁.1 + (M : ℂ) * X₁.2 =
      -(Real.sqrt ((b * (T - s)) ^ 2 + M ^ 2) : ℂ) * X₁.1

/-- The retained indices are exactly the crossings in the trimmed interval. -/
theorem schwinger_interior_bins_mem (b L T r : ℝ) (hb : 0 < b) (hL : 0 < L)
    (hr : 0 ≤ r) (hT : 2 * r ≤ T) (j : ℕ) :
    j ∈ schwingerInteriorBins b L T r ↔
      r < schwingerCrossingTime b L j ∧ schwingerCrossingTime b L j ≤ T - r := by
  sorry

/-- The floor error in the trimmed crossing count is at most one mode. -/
theorem schwinger_interior_count_error (b L T r : ℝ) (hb : 0 < b) (hL : 0 < L)
    (hr : 0 ≤ r) (hT : 2 * r ≤ T) :
    |((schwingerInteriorBins b L T r).card : ℝ) -
      (b * L / (2 * Real.pi)) * (T - 2 * r)| ≤ 1 := by
  sorry

/-- The pulse with crossing time s uses the centered solution translated
by s. Its reflected outgoing frame samples the centered solution at s-T,
and its switch-to-switch vacuum amplitude has the same scattering
coefficients as the centered solution. -/
theorem schwinger_switched_translated_crossing_amplitude (b M s T : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b 0 M u v)
    (hNorm : Complex.normSq (u 0) + Complex.normSq (v 0) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0)) (a c : ℂ) :
    let k := -(b * s)
    let U := fun t : ℝ => u (t - s)
    let V := fun t : ℝ => v (t - s)
    let A := schwingerPairGate (schwingerEndpointFirst a) a
    let C := schwingerPairGate (schwingerEndpointFirst c) c
    IsSchwingerDiracMode b k M U V ∧
    schwingerDiracReflectTime b k T - s = s - T ∧
    (Cᴴ * schwingerDiracFramedPairTransfer b k U V 0 T * A) 0 0 =
      schwingerEndpointAmplitude (schwingerDiracRelativeAlpha b 0 u v)
        (schwingerDiracRelativeBeta b 0 u v) a c := by
  sorry

/-- The normalized aggregate of the two endpoint leakage norms vanishes
with a growing margin. This yields the switched log-persistence density
for the retained modes when the margin is also negligible relative to
the duration and the longitudinal spacetime volume grows. -/
theorem schwinger_switched_interior_box_tendsto (b M : ℝ) (hb : 0 < b) (hM : 0 < M)
    (L T r : ℕ → ℝ) (hL : ∀ n, 0 < L n) (hr : ∀ n, 0 < r n)
    (hT : ∀ n, 2 * r n ≤ T n) (hMargin : Tendsto r atTop atTop)
    (hRelative : Tendsto (fun n => r n / T n) atTop (𝓝 0))
    (hVolume : Tendsto (fun n => L n * T n) atTop atTop)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b 0 M u v)
    (hNorm : Complex.normSq (u 0) + Complex.normSq (v 0) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0))
    (X₀ X₁ : ℕ → ℕ → ℂ × ℂ) (a c : ℕ → ℕ → ℂ)
    (hEndpoints : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      IsSchwingerInteriorEndpoints b M (schwingerCrossingTime b (L n) j) (T n) (X₀ n j) (X₁ n j))
    (hPhase : ∀ n j, j ∈ schwingerInteriorBins b (L n) (T n) (r n) →
      let s := schwingerCrossingTime b (L n) j
      ‖a n j‖ = ‖v (-s) * (X₀ n j).1 - u (-s) * (X₀ n j).2‖ ∧
      ‖c n j‖ = ‖star (u (s - T n)) * (X₁ n j).1 - star (v (s - T n)) * (X₁ n j).2‖) :
    Tendsto (fun n => ∑ j ∈ schwingerInteriorBins b (L n) (T n) (r n),
      (‖a n j‖ + ‖c n j‖) / (L n * T n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ∑ j ∈ schwingerInteriorBins b (L n) (T n) (r n),
      (-Real.log (Complex.normSq (schwingerEndpointAmplitude
        (schwingerDiracRelativeAlpha b 0 u v) (schwingerDiracRelativeBeta b 0 u v)
        (a n j) (c n j)))) / (L n * T n)) atTop
      (𝓝 ((b / (2 * Real.pi)) * (-Real.log (1 - Real.exp (-Real.pi * M ^ 2 / b))))) := by
  sorry

end Coelestis.QuantumFieldTheory
