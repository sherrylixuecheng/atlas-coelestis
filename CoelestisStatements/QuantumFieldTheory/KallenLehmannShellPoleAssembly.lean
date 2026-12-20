import CoelestisStatements.QuantumFieldTheory.KallenLehmannAssembly
import CoelestisStatements.QuantumFieldTheory.MasslessPoleWeightBridge

/-! QF-20 · Finite-shell Källén–Lehmann assembly with massless residue.

Under the shell-recovery hypotheses, an explicitly supplied finite nonnegative
mass-square measure identifies the recovered real shell measure by coercion.
The result assembles the recovered representation, its nonpositive/positive
split, and the massless pole residue limit.  The spectral profile and
forward-cone support are assumptions.  This is a finite-shell statement and
does not assert a general continuum construction.
Human route: Reed--Simon, vol. II, p. 80,
https://www.astrosen.unam.mx/~aceves/Metodos/ebooks/reed_simon2.pdf#page=80.
-/

open MeasureTheory Set Filter
open scoped Topology NNReal
set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

theorem kl_recovered_shell_pole_assembly
    (μ : Measure (ℝ × (Fin 3 → ℝ))) (ν : Measure (Fin 3 → ℝ)) [SigmaFinite ν]
    (W : Set (Fin 3 → ℝ)) (hW : MeasurableSet W) (hn : ν W = 1)
    (hpos : ∀ᵐ z ∂μ, 0 ≤ z.1)
    (hfin : IsFiniteMeasure ((μ.map klMassCoordinates).restrict (univ ×ˢ W)))
    (hprofile : ∀ S T, MeasurableSet S → MeasurableSet T →
      μ.map klMassCoordinates (S ×ˢ T) = μ.map klMassCoordinates (S ×ˢ W) * ν T)
    (hσ : ∀ ρ : Measure ℝ, μ.map klMassCoordinates = ρ.prod ν → SigmaFinite ρ)
    (hcone : ∀ᵐ z ∂μ, (∑ j, z.2 j ^ 2) ≤ z.1 ^ 2)
    (μ0 : Measure ℝ≥0) [IsFiniteMeasure μ0]
    (hcoerce : ∀ ρ : Measure ℝ,
      (μ.map klMassCoordinates = ρ.prod ν ∧
        μ = (ρ.prod ν).map klEnergyCoordinates ∧
        (∀ f : (ℝ × (Fin 3 → ℝ)) → ℂ,
          AEStronglyMeasurable f μ → Integrable f μ →
          (∫ z, f z ∂μ) = ∫ m, ∫ p,
            f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ) ∧
        ρ (Iio 0) = 0 ∧ ρ (Iic 0) = ρ ({0} : Set ℝ) ∧
        ρ (Ioi 0) + ρ (Iic 0) = ρ univ) →
      ρ = Measure.map (fun s : ℝ≥0 => (s : ℝ)) μ0) :
    ∃! ρ : Measure ℝ,
      μ.map klMassCoordinates = ρ.prod ν ∧
      μ = (ρ.prod ν).map klEnergyCoordinates ∧
      (∀ f : (ℝ × (Fin 3 → ℝ)) → ℂ,
        AEStronglyMeasurable f μ → Integrable f μ →
        (∫ z, f z ∂μ) = ∫ m, ∫ p,
          f (Real.sqrt (m + ∑ j, (p j)^2), p) ∂ν ∂ρ) ∧
      ρ (Iio 0) = 0 ∧ ρ (Iic 0) = ρ ({0} : Set ℝ) ∧
      ρ (Ioi 0) + ρ (Iic 0) = ρ univ ∧
      ρ = Measure.map (fun s : ℝ≥0 => (s : ℝ)) μ0 ∧
      Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ *
        ∫ s : ℝ≥0, (((n : ℝ) + 1)⁻¹ + (s : ℝ))⁻¹ ∂μ0) atTop
        (𝓝 (ρ.real {0})) := by
  sorry

end Coelestis.QuantumFieldTheory
