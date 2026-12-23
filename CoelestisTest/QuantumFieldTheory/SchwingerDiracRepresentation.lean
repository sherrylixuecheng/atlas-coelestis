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

open Fermion in
open scoped Lorentz.Vector in
/-- Massive known answer (`m = 3`, `q = 0`, `x = y = 0`):
`γ_μ (p̸ + 3) k̸ (3) γ^μ = 3 (4 k·p - 6 k̸) = 12 k·p - 18 k̸`. -/
example (p k : Lorentz.Vector) :
    qedGammaSandwich schwingerFrameMetric schwingerFrameGamma
      ((gammaMatrix p + (3 : ℝ) • (1 : Module.End ℂ Dirac)) * gammaMatrix k *
        ((3 : ℝ) • (1 : Module.End ℂ Dirac))) =
      (12 * ⟪k, p⟫ₘ) • (1 : Module.End ℂ Dirac) - (18 : ℝ) • gammaMatrix k := by
  have h := schwinger_dirac_representation_contraction p 0 k 3 0 0
  simp only [schwingerContractedNumerator] at h
  simp at h ⊢
  rw [h]
  module

end Coelestis.QuantumFieldTheory
