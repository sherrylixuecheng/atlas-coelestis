import CoelestisStatements.SoftMatter.MaierSaupeSignedDensities
import Mathlib.MeasureTheory.Measure.Prod

/-!
# PS-14 · Fixed-axis Maier–Saupe equilibrium on an orientation law

The reference measure has uniform polar-cosine pushforward. A trial
density can vary arbitrarily on the underlying orientation space.
The interaction is the scalar square of its polar quadrupole moment.

The strict Gibbs entropy bound identifies the form of every equilibrium.
Scalar minimizers yield genuine orientation equilibria, and comparison
of the same density energies at two couplings gives a uniform order jump.
The free energy considered here uses a prescribed axis and scalar order.
-/

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology

namespace Coelestis.SoftMatter

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The order measured along the prescribed axis. -/
noncomputable def maierSaupeOrientationMoment (μ : Measure Ω) (cosine f : Ω → ℝ) : ℝ :=
  ∫ z, f z * maierSaupePolarOrder (cosine z) ∂μ

/-- Entropy relative to the isotropic law minus the fixed-axis aligning interaction. -/
noncomputable def maierSaupeOrientationEnergy (μ : Measure Ω) (cosine : Ω → ℝ) (b : ℝ)
    (f : Ω → ℝ) : ℝ :=
  (∫ z, f z * Real.log (f z) ∂μ) - maierSaupeOrientationMoment μ cosine f ^ 2 / (4 * b)

/-- A probability density of finite entropy and integrable polar moment. -/
def IsMaierSaupeOrientationDensity (μ : Measure Ω) (cosine f : Ω → ℝ) : Prop :=
  (∀ᵐ z ∂μ, 0 ≤ f z) ∧ Integrable f μ ∧ (∫ z, f z ∂μ) = 1 ∧
    Integrable (fun z => f z * maierSaupePolarOrder (cosine z)) μ ∧
    Integrable (fun z => f z * Real.log (f z)) μ

/-- Global minimization over all admissible densities on the orientation space. -/
def IsMaierSaupeOrientationMinimizer (μ : Measure Ω) (cosine : Ω → ℝ)
    (b : ℝ) (f : Ω → ℝ) : Prop :=
  IsMaierSaupeOrientationDensity μ cosine f ∧ ∀ g, IsMaierSaupeOrientationDensity μ cosine g →
    maierSaupeOrientationEnergy μ cosine b f ≤ maierSaupeOrientationEnergy μ cosine b g

/-- An equilibrium is the lifted Gibbs density at its self-consistent signed
field, and that field minimizes the signed scalar potential. -/
theorem maierSaupe_orientation_minimizer_iff (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure)
    (b : ℝ) (hb : 0 < b) (f : Ω → ℝ) (hf : IsMaierSaupeOrientationDensity μ cosine f) :
    let x := maierSaupeOrientationMoment μ cosine f / (2 * b)
    IsMaierSaupeOrientationMinimizer μ cosine b f ↔
      (∀ a : ℝ, b * x ^ 2 - Real.log (maierSaupeAngularZ x) ≤
        b * a ^ 2 - Real.log (maierSaupeAngularZ a)) ∧
      f =ᵐ[μ] fun z => maierSaupeGibbsDensity x (cosine z) := by
  sorry

/-- The fixed-axis orientation free energy admits equilibria at every positive
inverse coupling. A positive order coexists with the isotropic equilibrium
and is a uniform lower bound on the order of every stronger-coupling equilibrium. -/
theorem maierSaupe_orientation_first_order_transition (μ : Measure Ω) (cosine : Ω → ℝ)
    (hCos : Measurable cosine) (hLaw : Measure.map cosine μ = maierSaupeAngularMeasure) :
    ∃ b₀ y δ : ℝ, 1 / 10 < b₀ ∧ 0 < y ∧ 0 < δ ∧ δ = 2 * b₀ * y ∧
      maierSaupeOrientationMoment μ cosine (fun _ => 1) = 0 ∧
      IsMaierSaupeOrientationMinimizer μ cosine b₀ (fun _ => 1) ∧
      IsMaierSaupeOrientationMinimizer μ cosine b₀ (fun z => maierSaupeGibbsDensity y (cosine z)) ∧
      maierSaupeOrientationMoment μ cosine (fun z => maierSaupeGibbsDensity y (cosine z)) = δ ∧
      (∀ c : ℝ, 0 < c → ∃ f, IsMaierSaupeOrientationMinimizer μ cosine c f) ∧
      (∀ c : ℝ, b₀ < c → IsMaierSaupeOrientationMinimizer μ cosine c (fun _ => 1) ∧
        ∀ f, IsMaierSaupeOrientationMinimizer μ cosine c f → f =ᵐ[μ] fun _ => 1) ∧
      (∀ c : ℝ, 0 < c → c < b₀ → ∀ f, IsMaierSaupeOrientationMinimizer μ cosine c f →
        δ ≤ maierSaupeOrientationMoment μ cosine f) := by
  sorry

end Coelestis.SoftMatter
