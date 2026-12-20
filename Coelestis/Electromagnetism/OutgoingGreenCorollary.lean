import Coelestis.Electromagnetism.OutgoingGreenDecay
namespace Coelestis.Electromagnetism
/-- Zero source produces zero outgoing potential under the scaled bound. -/
theorem outgoingGreen_zero_source {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
    (μ : Measure V) (k : ℝ) (x : V) : outgoingGreenPotential μ k (fun _ => (0 : ℂ)) x = 0 := by
  simp [outgoingGreenPotential]
end Coelestis.Electromagnetism
