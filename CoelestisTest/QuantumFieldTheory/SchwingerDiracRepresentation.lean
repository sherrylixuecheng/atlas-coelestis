import Coelestis.QuantumFieldTheory.SchwingerDiracRepresentation

/-! Known-answer checks for `SchwingerDiracRepresentation`. -/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Fermion.Dirac

example (k : Lorentz.Vector) :
    qedGammaSandwich schwingerFrameMetric schwingerFrameGamma (gammaMatrix k) =
      (-2 : ℝ) • gammaMatrix k := by
  have h := schwinger_dirac_representation_contraction 0 0 k 1 0 0
  simpa [schwingerContractedNumerator] using h

end Coelestis.QuantumFieldTheory
