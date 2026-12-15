import BoltzmannGaussian.Preparation
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite Hilbert-coefficient preparation

This module machine-checks the mass-cancellation and finite-family quantifier
steps in Paper A's coefficient-preparation lemma. The remaining literature-scale
input is exposed as `HilbertFiniteMapping`: construction of the finite
coefficient family and its pointwise Maxwellian-power decay from the local
linearized-collision pseudo-inverse and higher linearized Euler systems.
-/

open MeasureTheory

namespace BoltzmannGaussian

/-- Exact scalar form of one Hilbert coefficient at a fixed spatial point. The
velocity and temperature shapes are centered, while `micro` has zero collision-
invariant density moment. -/
noncomputable def hilbertCoefficientAt
    {V : Type*} (micro M velocityShape temperatureShape : V → ℝ)
    (ρ ρj : ℝ) (v : V) : ℝ :=
  micro v + M v * (ρj / ρ) + velocityShape v + temperatureShape v

/-- Maxwellian normalization and centered macro/micro moments imply that the
velocity integral of a coefficient is exactly its density coefficient. -/
theorem hilbertCoefficient_velocityIntegral
    {V : Type*} [MeasurableSpace V] {μv : Measure V}
    {micro M velocityShape temperatureShape : V → ℝ} {ρ ρj : ℝ}
    (hρ : ρ ≠ 0)
    (hIntMicro : Integrable micro μv)
    (hIntM : Integrable M μv)
    (hIntVelocity : Integrable velocityShape μv)
    (hIntTemperature : Integrable temperatureShape μv)
    (hMicro : ∫ v, micro v ∂μv = 0)
    (hMass : ∫ v, M v ∂μv = ρ)
    (hVelocity : ∫ v, velocityShape v ∂μv = 0)
    (hTemperature : ∫ v, temperatureShape v ∂μv = 0) :
    ∫ v, hilbertCoefficientAt micro M velocityShape temperatureShape ρ ρj v ∂μv = ρj := by
  have hIntDensity : Integrable (fun v => M v * (ρj / ρ)) μv := hIntM.mul_const _
  simp only [hilbertCoefficientAt]
  have hsumTwo :
      (∫ v, micro v + M v * (ρj / ρ) ∂μv) =
        (∫ v, micro v ∂μv) + ∫ v, M v * (ρj / ρ) ∂μv :=
    integral_add hIntMicro hIntDensity
  have hsumThree :
      (∫ v, micro v + M v * (ρj / ρ) + velocityShape v ∂μv) =
        (∫ v, micro v + M v * (ρj / ρ) ∂μv) +
          ∫ v, velocityShape v ∂μv :=
    integral_add (hIntMicro.add hIntDensity) hIntVelocity
  calc
    (∫ v, micro v + M v * (ρj / ρ) + velocityShape v + temperatureShape v ∂μv) =
        (∫ v, micro v + M v * (ρj / ρ) + velocityShape v ∂μv) +
          ∫ v, temperatureShape v ∂μv :=
      integral_add ((hIntMicro.add hIntDensity).add hIntVelocity) hIntTemperature
    _ = ((∫ v, micro v + M v * (ρj / ρ) ∂μv) +
          ∫ v, velocityShape v ∂μv) + ∫ v, temperatureShape v ∂μv := by
      rw [hsumThree]
    _ = (((∫ v, micro v ∂μv) + ∫ v, M v * (ρj / ρ) ∂μv) +
          ∫ v, velocityShape v ∂μv) + ∫ v, temperatureShape v ∂μv := by
      rw [hsumTwo]
    _ = ρj := by
      rw [integral_mul_const, hMicro, hMass, hVelocity, hTemperature]
      field_simp
      ring

/-- Pointwise velocity integration followed by zero spatial mean gives zero
iterated total mass. This is the Fubini target used by the manuscript. -/
theorem hilbertCoefficient_iteratedTotalMassZero
    {X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    {μx : Measure X} {μv : Measure V}
    {F : X → V → ℝ} {ρj : X → ℝ}
    (hvelocity : ∀ x, ∫ v, F x v ∂μv = ρj x)
    (hmean : ∫ x, ρj x ∂μx = 0) :
    ∫ x, (∫ v, F x v ∂μv) ∂μx = 0 := by
  simp_rw [hvelocity]
  exact hmean

/-- The explicit finite-order analytic mapping theorem retained at the
high-confidence stopping line. It is narrower than assuming the manuscript's
final conclusion: it supplies the coefficient construction, pointwise decay,
and the density/micro moment identities from which preparation is derived. -/
structure HilbertFiniteMapping
    (Index X V : Type*) [MeasurableSpace X] [MeasurableSpace V]
    (μx : Measure X) (μv : Measure V) where
  coefficient : Index → X → V → ℝ
  densityCoefficient : Index → X → ℝ
  decayProfile : X → V → ℝ
  decayConstant : Index → ℝ
  decay_nonneg : ∀ j, 0 ≤ decayConstant j
  coefficient_decay : ∀ j x v,
    |coefficient j x v| ≤ decayConstant j * decayProfile x v
  velocity_mass : ∀ j x,
    ∫ v, coefficient j x v ∂μv = densityCoefficient j x
  density_mean_zero : ∀ j,
    ∫ x, densityCoefficient j x ∂μx = 0

/-- Every coefficient supplied by the finite mapping theorem has zero iterated
total mass. -/
theorem hilbertFiniteMapping_totalMassZero
    {Index X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    {μx : Measure X} {μv : Measure V}
    (H : HilbertFiniteMapping Index X V μx μv) (j : Index) :
    ∫ x, (∫ v, H.coefficient j x v ∂μv) ∂μx = 0 := by
  exact hilbertCoefficient_iteratedTotalMassZero (H.velocity_mass j)
    (H.density_mean_zero j)

/-- Finite Hilbert preparation: decay and zero higher total masses are direct
kernel-checked consequences of the one explicit analytic mapping package. -/
theorem hilbertFinitePreparation
    {Index X V : Type*} [MeasurableSpace X] [MeasurableSpace V]
    {μx : Measure X} {μv : Measure V}
    (H : HilbertFiniteMapping Index X V μx μv) :
    (∀ j x v, |H.coefficient j x v| ≤
      H.decayConstant j * H.decayProfile x v) ∧
    (∀ j, ∫ x, (∫ v, H.coefficient j x v ∂μv) ∂μx = 0) := by
  exact ⟨H.coefficient_decay, hilbertFiniteMapping_totalMassZero H⟩

end BoltzmannGaussian
