import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import CoelestisStatements.SoftMatter.MaierSaupeOblateExclusion

/-!
# PS-14 · Maier–Saupe coexistence over signed fixed-axis uniaxial densities

The order parameter is the P₂ moment of a normalized nonnegative density
in the polar cosine. The moment may have either sign. The Gibbs entropy
inequality at field x = m/(2b) bounds the density free energy below by the
signed scalar-field free energy. At the continuum coexistence coupling
the isotropic density and a positive-order Gibbs density attain zero.
Every admissible negative-order density has strictly positive free
energy there. The director is fixed, and the biaxial tensor problem is
separate.

PS-14. Restrict the fixed-axis coexistence theorem to nonnegative order.
The isotropic minimizer cannot have negative order, since every such
density has strictly positive free energy at coexistence.
-/

set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace Coelestis.SoftMatter

/-- Isotropic angular measure in the polar-cosine coordinate. -/
noncomputable def maierSaupeAngularMeasure : Measure ℝ :=
  (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioc (-1 : ℝ) 1)

/-- The angular quadrupole. -/
noncomputable def maierSaupePolarOrder (u : ℝ) : ℝ := (3 * u ^ 2 - 1) / 2

/-- The order parameter of an angular density. -/
noncomputable def maierSaupeDensityMoment (f : ℝ → ℝ) : ℝ :=
  ∫ u, f u * maierSaupePolarOrder u ∂maierSaupeAngularMeasure

/-- The physical free energy, with coupling 1/(2b). -/
noncomputable def maierSaupeDensityEnergy (b : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ u, f u * Real.log (f u) ∂maierSaupeAngularMeasure) -
    maierSaupeDensityMoment f ^ 2 / (4 * b)

/-- The normalized Boltzmann density for the scalar molecular field. -/
noncomputable def maierSaupeGibbsDensity (x u : ℝ) : ℝ :=
  Real.exp (x * maierSaupePolarOrder u) / maierSaupeAngularZ x

/-- Normalized uniaxial density with finite entropy and either sign of the order parameter. -/
def IsMaierSaupeUniaxialDensity (f : ℝ → ℝ) : Prop :=
  (∀ u, 0 ≤ f u) ∧ Integrable f maierSaupeAngularMeasure ∧
    (∫ u, f u ∂maierSaupeAngularMeasure) = 1 ∧
    Integrable (fun u => f u * maierSaupePolarOrder u) maierSaupeAngularMeasure ∧
    Integrable (fun u => f u * Real.log (f u)) maierSaupeAngularMeasure

private theorem maierSaupe_signed_angular_integral (f : ℝ → ℝ) :
    (∫ u, f u ∂maierSaupeAngularMeasure) = ∫ u in (-1 : ℝ)..1, f u / 2 := by
  sorry

private theorem maierSaupe_signed_angular_integrable (f : ℝ → ℝ) (hf : Continuous f) :
    Integrable f maierSaupeAngularMeasure := by
  sorry

private theorem maierSaupe_signed_angularZ_positive (x : ℝ) : 0 < maierSaupeAngularZ x := by
  sorry

private theorem maierSaupe_signed_gibbs_log (x u : ℝ) :
    Real.log (maierSaupeGibbsDensity x u) =
      x * maierSaupePolarOrder u - Real.log (maierSaupeAngularZ x) := by
  sorry

/-- Every real field gives a normalized angular Gibbs density. -/
theorem maierSaupe_signed_gibbs_admissible (x : ℝ) :
    IsMaierSaupeUniaxialDensity (maierSaupeGibbsDensity x) := by
  sorry

private theorem maierSaupe_signed_gibbs_bound (f : ℝ → ℝ) (hf : IsMaierSaupeUniaxialDensity f)
    (x : ℝ) :
    x * maierSaupeDensityMoment f - Real.log (maierSaupeAngularZ x) ≤
      ∫ u, f u * Real.log (f u) ∂maierSaupeAngularMeasure := by
  sorry

/-- The scalar field at the density's signed moment gives a lower bound on its free energy. -/
theorem maierSaupe_signed_density_energy_lower (b : ℝ) (hb : 0 < b)
    (f : ℝ → ℝ) (hf : IsMaierSaupeUniaxialDensity f) :
    let x := maierSaupeDensityMoment f / (2 * b)
    b * x ^ 2 - Real.log (maierSaupeAngularZ x) ≤ maierSaupeDensityEnergy b f := by
  sorry

/-- The Gibbs energy equals the scalar field free energy minus a nonnegative square. -/
theorem maierSaupe_signed_gibbs_energy (b : ℝ) (hb : 0 < b) (x : ℝ) :
    let q := maierSaupeGibbsDensity x
    maierSaupeDensityEnergy b q = b * x ^ 2 - Real.log (maierSaupeAngularZ x) -
      (maierSaupeDensityMoment q - 2 * b * x) ^ 2 / (4 * b) := by
  sorry

/-- The isotropic and positive-order Gibbs densities attain the global signed uniaxial minimum. -/
theorem maierSaupe_signed_density_coexistence :
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧
      IsMaierSaupeUniaxialDensity (fun _ => 1) ∧
      IsMaierSaupeUniaxialDensity (maierSaupeGibbsDensity y) ∧
      maierSaupeDensityMoment (maierSaupeGibbsDensity y) = 2 * b * y ∧
      maierSaupeDensityEnergy b (fun _ => 1) = 0 ∧
      maierSaupeDensityEnergy b (maierSaupeGibbsDensity y) = 0 ∧
      (∀ f, IsMaierSaupeUniaxialDensity f → 0 ≤ maierSaupeDensityEnergy b f) ∧
      (∀ f, IsMaierSaupeUniaxialDensity f → maierSaupeDensityMoment f < 0 →
        0 < maierSaupeDensityEnergy b f) := by
  sorry

def IsMaierSaupeProlateDensity (f : ℝ → ℝ) : Prop :=
  IsMaierSaupeUniaxialDensity f ∧ 0 ≤ maierSaupeDensityMoment f

theorem maierSaupe_prolate_density_coexistence :
    ∃ b y : ℝ, 1 / 10 < b ∧ 0 < y ∧
      IsMaierSaupeProlateDensity (fun _ => 1) ∧ IsMaierSaupeProlateDensity (maierSaupeGibbsDensity y) ∧
      0 < maierSaupeDensityMoment (maierSaupeGibbsDensity y) ∧
      maierSaupeDensityEnergy b (fun _ => 1) = 0 ∧
      maierSaupeDensityEnergy b (maierSaupeGibbsDensity y) = 0 ∧
      ∀ f, IsMaierSaupeProlateDensity f → 0 ≤ maierSaupeDensityEnergy b f := by
  sorry

end Coelestis.SoftMatter
