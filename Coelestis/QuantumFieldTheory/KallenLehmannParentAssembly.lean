import Coelestis.QuantumFieldTheory.KallenLehmannShellMeasure
set_option autoImplicit false
open MeasureTheory
open scoped BigOperators
namespace Coelestis.QuantumFieldTheory
/-- Human reference: the Källén--Lehmann spectral representation is the
standard mass-shell decomposition; this module formalizes its Fubini pairing
under explicit sigma-finiteness and integrability hypotheses. -/
theorem kallen_lehmann_parent_shell_pairing
    (ρ : Measure ℝ) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ρ] [SigmaFinite ν]
    (f : (ℝ × (Fin 3 → ℝ)) → ℂ)
    (hf : AEStronglyMeasurable f
      (Measure.map (fun z : ℝ × (Fin 3 → ℝ) =>
        (Real.sqrt (z.1 + ∑ j, (z.2 j)^2), z.2)) (ρ.prod ν)))
    (hi : Integrable (fun z : ℝ × (Fin 3 → ℝ) =>
      f (Real.sqrt (z.1 + ∑ j, (z.2 j)^2), z.2)) (ρ.prod ν)) :
    (∫ z, f z ∂(Measure.map (fun z : ℝ × (Fin 3 → ℝ) =>
      (Real.sqrt (z.1 + ∑ j, (z.2 j)^2), z.2)) (ρ.prod ν))) =
      ∫ m, ∫ p, f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ :=
  kallen_lehmann_shell_pairing ρ ν f hf hi
end Coelestis.QuantumFieldTheory
