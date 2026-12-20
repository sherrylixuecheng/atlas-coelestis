import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# PL-06 · Magnetic flux on a material surface

At each fixed surface parameter, the first column of the flux frame is the
magnetic field and the other two are the material tangents. All three columns
stretch with the local velocity gradient. The field also has the compressible
induction term minus divergence times field. Differentiating the determinant
cancels its trace term against the induction term. The local frame equations
are inputs. Integration is over a fixed parameter measure and no regular
embedded surface, geometric change of variables, or PDE is constructed here.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory

/-- A material flux frame with columns in the order (field, first tangent, second tangent). -/
def materialFluxFrame (b u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if j = 0 then b i else if j = 1 then u i else v i

/-- The compressible material equations give zero derivative of the signed flux density. -/
theorem hasDerivAt_materialFluxFrame_det
    (b u v : ℝ → Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (hb : ∀ i, HasDerivAt (fun s => b s i)
      (A.mulVec (b t) i - (A 0 0 + A 1 1 + A 2 2) * b t i) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (A.mulVec (u t) i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (A.mulVec (v t) i) t) :
    HasDerivAt (fun s => (materialFluxFrame (b s) (u s) (v s)).det) 0 t := by
  have hd := (((((hb 0).mul (hu 1)).mul (hv 2)).sub
    (((hb 0).mul (hv 1)).mul (hu 2))).sub
    (((hu 0).mul (hb 1)).mul (hv 2))).add
    (((hu 0).mul (hv 1)).mul (hb 2))
  have h := (hd.add (((hv 0).mul (hb 1)).mul (hu 2))).sub
    (((hv 0).mul (hu 1)).mul (hb 2))
  convert h using 1
  · funext s
    simp [Matrix.det_fin_three, materialFluxFrame]
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.mul_apply]
    ring

/-- The flux integrated over material labels is unchanged between any two times.
The parameter-dependence of the gradient, field, and tangents is arbitrary.
For physical fluxes the density is integrable on the chosen parameter domain. -/
theorem material_surface_flux_eq
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (b u v : X → ℝ → Fin 3 → ℝ) (A : X → ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (hb : ∀ x t i, HasDerivAt (fun s => b x s i)
      ((A x t).mulVec (b x t) i -
        (A x t 0 0 + A x t 1 1 + A x t 2 2) * b x t i) t)
    (hu : ∀ x t i, HasDerivAt (fun s => u x s i) ((A x t).mulVec (u x t) i) t)
    (hv : ∀ x t i, HasDerivAt (fun s => v x s i) ((A x t).mulVec (v x t) i) t)
    (s t : ℝ) :
    (∫ x, (materialFluxFrame (b x t) (u x t) (v x t)).det ∂μ) =
      ∫ x, (materialFluxFrame (b x s) (u x s) (v x s)).det ∂μ := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have h τ := hasDerivAt_materialFluxFrame_det (b x) (u x) (v x) (A x τ) τ
    (hb x τ) (hu x τ) (hv x τ)
  exact is_const_of_deriv_eq_zero (fun τ => (h τ).differentiableAt) (fun τ => (h τ).deriv) t s

/-- In the incompressible case the induction equation has no trace correction. -/
theorem hasDerivAt_materialFluxFrame_det_incompressible
    (b u v : ℝ → Fin 3 → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ)
    (htr : A 0 0 + A 1 1 + A 2 2 = 0)
    (hb : ∀ i, HasDerivAt (fun s => b s i) (A.mulVec (b t) i) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (A.mulVec (u t) i) t)
    (hv : ∀ i, HasDerivAt (fun s => v s i) (A.mulVec (v t) i) t) :
    HasDerivAt (fun s => (materialFluxFrame (b s) (u s) (v s)).det) 0 t := by
  apply hasDerivAt_materialFluxFrame_det b u v A t
  · intro i
    simpa [htr] using hb i
  · exact hu
  · exact hv

end Coelestis.Plasma
