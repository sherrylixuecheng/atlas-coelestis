import Coelestis.QuantumFieldTheory.AnalyticScatteringCharge

open Set Filter Topology
namespace Coelestis.QuantumFieldTheory

example : (fun _ : ℝ => (0 : ℝ)) 0 = 0 := by
  refine scattering_channel_charge (A := fun t => (t : ℂ)) (D := fun _ => 0)
    Complex.continuous_ofReal analyticOnNhd_const ⟨1, by simp⟩ (by simp) 0

#check scattering_channel_charge_at_live_point

example : (0 : ℂ) * ((3 : ℝ) : ℂ) = 0 := by simp

end Coelestis.QuantumFieldTheory
