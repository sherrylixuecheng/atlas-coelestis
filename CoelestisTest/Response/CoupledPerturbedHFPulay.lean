import Coelestis.Response.CoupledPerturbedHFPulay
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! # RS-08 · A nonzero overlap correction in a one-orbital model

The orbital is normalized in its moving overlap. The direct one- and
two-electron terms contribute 6 and 1. The overlap correction contributes
−4, leaving the electronic energy derivative 3. -/

set_option autoImplicit false

open Filter Matrix Coelestis.MeanField Coelestis.Response
open scoped Matrix Topology

namespace CoelestisTest.Response

private def aoOverlap (t : ℝ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ => ((1 + t) ^ 2 : ℝ)
private def aoOneBody (t : ℝ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ => (1 + 3 * t : ℝ)
private def aoERI (t : ℝ) (_ _ _ _ : Unit) : ℂ := t
private noncomputable def aoCoefficients (t : ℝ) : Matrix Unit Unit ℂ := Matrix.of fun _ _ => ((1 + t)⁻¹ : ℝ)

private theorem aoNormalized :
    ∀ᶠ t in 𝓝 (0 : ℝ), (aoCoefficients t)ᴴ * aoOverlap t * aoCoefficients t = 1 := by
  have hContinuous : ContinuousAt (fun t : ℝ => 1 + t) 0 := (continuous_const.add continuous_id).continuousAt
  have hNe : ∀ᶠ t in 𝓝 (0 : ℝ), (1 : ℝ) + t ≠ 0 := hContinuous.eventually_ne (by norm_num)
  filter_upwards [hNe] with t ht
  ext p q
  cases p
  cases q
  simp [aoCoefficients, aoOverlap, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have htC : (1 : ℂ) + (t : ℂ) ≠ 0 := by exact_mod_cast ht
  field_simp

/-- The derivative uses the moving overlap, both changing integral terms,
and a nonconstant occupied coefficient curve. -/
example : HasDerivAt (fun t =>
    closedShellEnergy (aoOneBody t) (aoERI t) (aoCoefficients t * (aoCoefficients t)ᴴ)) 3 0 := by
  have hS (p q : Unit) : HasDerivAt (fun t => aoOverlap t p q) 2 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).ofReal_comp
    simpa [aoOverlap, id] using h
  have hh (p q : Unit) : HasDerivAt (fun t => aoOneBody t p q) 3 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_mul 3).const_add 1).ofReal_comp
    simpa [aoOneBody, id] using h
  have hg (p q r s : Unit) : HasDerivAt (fun t => aoERI t p q r s) 1 0 := by
    simpa [aoERI, id] using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hC (p i : Unit) : HasDerivAt (fun t => aoCoefficients t p i) (-1) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).const_add 1).inv (by norm_num [id])).ofReal_comp
    simpa [aoCoefficients, id] using h
  have hS0 : aoOverlap 0 = 1 := by ext p q; cases p; cases q; simp [aoOverlap]
  have hH0 : aoOneBody 0 = 1 := by ext p q; cases p; cases q; simp [aoOneBody]
  have hC0 : aoCoefficients 0 = 1 := by
    ext p q
    cases p
    cases q
    simp [aoCoefficients]
  have hStationary :
      closedShellFock (aoOneBody 0) (aoERI 0) (aoCoefficients 0 * (aoCoefficients 0)ᴴ) *
        aoCoefficients 0 = aoOverlap 0 * aoCoefficients 0 * (1 : Matrix Unit Unit ℂ) := by
    rw [hS0, hH0, hC0]
    ext p q
    simp [closedShellFock, closedShellTwoElectron, aoERI]
  have hMetric : (aoOverlap 0).IsHermitian := by rw [hS0]; exact isHermitian_one
  have hOneBody : (aoOneBody 0).IsHermitian := by rw [hH0]; exact isHermitian_one
  have hResult := closedShellEnergy_hasDerivAt_pulay aoOverlap aoOneBody aoERI aoCoefficients
    (1 : Matrix Unit Unit ℂ) 0 (Matrix.of fun _ _ => 2) (Matrix.of fun _ _ => 3)
    (fun _ _ _ _ => 1) (Matrix.of fun _ _ => -1) hS hh hg hC
    hMetric hOneBody (fun _ _ _ _ => rfl)
    (by intros; simp [aoERI]) isHermitian_one aoNormalized hStationary
  norm_num [hC0, closedShellTwoElectron, Matrix.trace, Matrix.diag_apply, Matrix.one_apply,
    Matrix.smul_apply, Complex.mul_re] at hResult
  exact hResult

end CoelestisTest.Response
