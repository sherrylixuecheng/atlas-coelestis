import Coelestis.QuantumFieldTheory.WilsonLocalElitzur

open YangMills
namespace Coelestis.QuantumFieldTheory

example {g : GaugeGroup} {l : ℕ+} (v : Site l) (U : Configuration g l) :
    wilsonLocalLinks v 1 U = U := by
  funext e
  simp [wilsonLocalLinks, wilsonLocalRotation]

example {g : GaugeGroup} {l : ℕ+} (v : Site l) (a : g.image) (U : Configuration g l) :
    wilsonEnergy (wilsonLocalLinks v a (wilsonLocalLinks v a⁻¹ U)) = wilsonEnergy U := by
  rw [wilson_local_energy, wilson_local_energy]

end Coelestis.QuantumFieldTheory
