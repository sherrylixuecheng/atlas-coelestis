import CoelestisStatements.MaterialsResponse.ShockleyQueisserOpenCircuitTail
import CoelestisStatements.MaterialsResponse.ShockleyQueisserInfiniteSpectrum

/-!
# MR-15 · Global attainment in the infinite-spectrum radiative diode model

The spectrum is bounded by T e at low energies. Its integral above a gap
therefore varies continuously all the way to zero. At each gap choose
the unique optimal positive voltage. Its power tends to zero at infinity,
so a single positive reference cell excludes all sufficiently large gaps.
A lower bound on the dark current bounds the remaining optimizing voltages.
No artificial energy, gap or voltage cutoff remains in the conclusion.
This proves existence of the global maximum; it gives no numerical efficiency
or optimal gap for a particular solar spectrum.
-/

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace Coelestis.MaterialsResponse

noncomputable def sqPhotonTail (T g : ℝ) : ℝ := ∫ e in Ioi g, planckPhotonSpectrum T e

noncomputable def sqPower (source cell gain emission g v : ℝ) : ℝ :=
  v * (gain * sqPhotonTail source g - emission * sqPhotonTail cell g * (Real.exp v - 1))

/-- Low-energy integrability includes the endpoint where the formula has a removable singularity. -/
theorem sq_integrable_at_zero {T : ℝ} (ht : 0 < T) :
    IntegrableOn (planckPhotonSpectrum T) (Ioi 0) := by
  sorry

/-- A nonnegative gap always retains positive photon mass. -/
theorem sq_tail_properties {T : ℝ} (ht : 0 < T) :
    ContinuousOn (sqPhotonTail T) (Ici 0) ∧ AntitoneOn (sqPhotonTail T) (Ici 0) ∧
      ∀ g : ℝ, 0 ≤ g → 0 < sqPhotonTail T g := by
  sorry

/-- Simultaneous maximization over every nonnegative gap and reduced voltage.
The diode optimum obeys its stationary equation, and the attained power is positive. -/
theorem sq_global_power_maximum (source cell gain emission : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧
      (1 + v) * Real.exp v = 1 + gain * sqPhotonTail source g / (emission * sqPhotonTail cell g) ∧
      0 < sqPower source cell gain emission g v ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u ≤ sqPower source cell gain emission g v := by
  sorry

/-- Dividing by any fixed positive incident power preserves the joint optimum. -/
theorem sq_global_efficiency_maximum (source cell gain emission incident : ℝ)
    (hs : 0 < source) (hc : 0 < cell) (hg : 0 < gain) (he : 0 < emission)
    (hi : 0 < incident) :
    ∃ g v : ℝ, 0 ≤ g ∧ 0 < v ∧ 0 < sqPower source cell gain emission g v / incident ∧
      ∀ b u : ℝ, 0 ≤ b → 0 ≤ u →
        sqPower source cell gain emission b u / incident ≤
          sqPower source cell gain emission g v / incident := by
  sorry

end Coelestis.MaterialsResponse
