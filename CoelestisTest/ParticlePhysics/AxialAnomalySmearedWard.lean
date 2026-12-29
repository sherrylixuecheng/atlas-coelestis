import Coelestis.ParticlePhysics.AxialAnomalySmearedWard

/-!
A constant polarized mode in the free coordinate model has frequency zero,
vanishing axial current, and unit chiral density. Its smeared Ward identity
therefore gives minus twice the integral of the test function.
-/

set_option autoImplicit false

open MeasureTheory
open scoped BigOperators Distributions Matrix

namespace CoelestisTest.ParticlePhysics
open Coelestis.ParticlePhysics

noncomputable section

local notation "Point₄" => (Fin 4 → ℝ)
local notation "AllPoints" => (⊤ : TopologicalSpace.Opens Point₄)
local notation "AxialTest" => 𝓓(AllPoints, ℝ)

private def gamma : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := fun _ => !![0, 1; 1, 0]
private def chirality : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
private def spinor : Unit → Point₄ → Fin 2 → ℂ := fun _ _ => ![1, 0]

private theorem gamma_hermitian (μ : Fin 4) : (gamma μ).IsHermitian := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [gamma, Matrix.conjTranspose_apply]

private theorem gamma_anticommutes (μ : Fin 4) : gamma μ * chirality = -(chirality * gamma μ) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [gamma, chirality, Matrix.mul_apply, Fin.sum_univ_two]

private theorem spinor_mode (x : Point₄) :
    abjModeDirac gamma 1 (fun _ _ => 0) (spinor ()) x =
      (Complex.I * (0 : ℂ)) • spinor () x := by
  simp [abjModeDirac, abjModePartial, spinor]

example (φ : AxialTest) :
    (abjDistributionDivergence
        (abjWardCurrent {()} gamma chirality spinor (fun _ => 0)
          (abjWardHeatWeight (fun _ => 0) 2) 1) -
      (2 : ℝ) • abjWardPseudoscalar {()} chirality spinor (fun _ => 0)
        (abjWardHeatWeight (fun _ => 0) 2) 1) φ =
      (-2 : ℝ) • ∫ x, φ x • (1 : ℂ) := by
  have heq := abj_finite_mode_distributional_ward {()} gamma chirality
    gamma_hermitian gamma_anticommutes 1 (fun _ _ => 0) spinor (fun _ => 0)
      (abjWardHeatWeight (fun _ => 0) 2) 1 (by norm_num)
      (fun k _ j => contDiff_const) (fun k _ x => by
        cases k
        simpa only [Complex.ofReal_zero] using spinor_mode x)
  have hChiral :
      abjWardChiralDensity {()} chirality spinor (abjWardHeatWeight (fun _ => 0) 2) =
        abjRegularDistribution (fun _ => 1) := by
    simp [abjWardChiralDensity, abjWardHeatWeight, abjModeChirality, chirality, spinor,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [mul_one] at heq
  rw [heq, hChiral, _root_.smul_apply]
  exact congrArg ((-2 : ℝ) • ·) (Distribution.ofFun_apply
    (continuous_const.locallyIntegrable.locallyIntegrableOn Set.univ))

end
end CoelestisTest.ParticlePhysics
