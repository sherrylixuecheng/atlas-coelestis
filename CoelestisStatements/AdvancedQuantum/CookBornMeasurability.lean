import CoelestisStatements.AdvancedQuantum.CookDistortedPacket

/-!
# QA-15 · Measurability from outgoing Born iteration

For a Borel integrable potential, finite Born iterates are jointly
measurable in momentum and position. Above the cutoff their error is
exactly a power of a strict contraction applied to the outgoing solution.
This supplies the energy measurability needed for the L² time estimate
without assuming that the plane waves vary continuously in supremum norm.
-/

set_option autoImplicit false
open MeasureTheory Real FourierTransform Filter
open scoped BoundedContinuousFunction Topology
namespace Coelestis.AdvancedQuantum

noncomputable def cookIterate (V : ℝ → ℝ) (right : Bool) : ℕ → ℝ → ℝ → ℂ
  | 0 => fun _ _ => 0
  | n+1 => fun k x => cookPlaneWave right k x +
      ∫ y, cookOutgoing k x y * (V y : ℂ) * cookIterate V right n k y

theorem cook_iterate_measurable {V : ℝ → ℝ} (hm : Measurable V) (right : Bool) (n : ℕ) :
    Measurable (fun z : ℝ × ℝ => cookIterate V right n z.1 z.2) := by
  sorry

theorem cook_iterate_tendsto {V : ℝ → ℝ} (hv : Integrable V)
    {a k : ℝ} (ha : 0 < a) (hak : a ≤ k) (hweak : π * (∫ y, |V y|) < a)
    (right : Bool) (u : ℝ →ᵇ ℂ)
    (hu : ∀ x, u x = cookPlaneWave right k x + cookInteraction V k u x) (x : ℝ) :
    Tendsto (fun n => cookIterate V right n k x) atTop (𝓝 (u x)) := by
  sorry

theorem cook_borel_packet_bound {V : ℝ → ℝ} (hv : Integrable V) (hm : Measurable V)
    {a : ℝ} (ha : 0 < a) (hweak : π * (∫ y, |V y|) < a) (right : Bool)
    (u : ℝ → ℝ →ᵇ ℂ)
    (hu : ∀ k, a ≤ k → ∀ x, u k x = cookPlaneWave right k x + cookInteraction V k (u k) x)
    (x : ℝ) (φ : ℝ → ℂ) (hφ : MemLp φ 2 volume) (hcut : ∀ E < a^2, φ E = 0) :
    ∃ hg : MemLp (fun E => u (√E) x * φ E) 2 volume,
      ‖𝓕 (hg.toLp _)‖ ≤ a / (a - π * (∫ y, |V y|)) * ‖hφ.toLp φ‖ := by
  sorry

end Coelestis.AdvancedQuantum
