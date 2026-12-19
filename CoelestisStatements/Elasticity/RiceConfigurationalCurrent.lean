import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

set_option autoImplicit false

/-!
# Rice configurational current in plane elasticity (EA-38, partial result toward EA-23)

Use Cartesian coordinates with the first axis parallel to the crack.
The two components of the current are W δⱼ₀ − ∑ᵢ σᵢⱼ ∂₀uᵢ.
The local conservation proof uses equilibrium without body forces and the
homogeneous elastic energy chain rule after commuting mixed displacement
partials. Straight traction-free crack faces contribute zero flux.
A contour comparison additionally needs the divergence theorem on the
region between the contours.
-/

namespace Coelestis.Elasticity

open scoped BigOperators

/-- Configurational current for translations in the first coordinate. -/
def riceCurrent (W : ℝ) (stress : Fin 2 → Fin 2 → ℝ) (ux : Fin 2 → ℝ)
    (j : Fin 2) : ℝ :=
  (if j = 0 then W else 0) - ∑ i, stress i j * ux i

/-- The derivative of the first component in x and the derivative of the second
component in y exist and sum to zero under the local equilibrium and chain rule. -/
theorem rice_current_divergence_zero
    {W : Fin 2 → ℝ → ℝ} {stress : Fin 2 → Fin 2 → ℝ → ℝ}
    {ux : Fin 2 → Fin 2 → ℝ → ℝ} {t : ℝ} {Wx : ℝ}
    {ds : Fin 2 → Fin 2 → ℝ} {dux : Fin 2 → Fin 2 → ℝ}
    (hW : HasDerivAt (W 0) Wx t)
    (hs : ∀ i j, HasDerivAt (stress i j) (ds i j) t)
    (hu : ∀ i j, HasDerivAt (ux i j) (dux i j) t)
    (hSameGradient : ∀ i, ux i 0 t = ux i 1 t)
    (hEquil : ∀ i, ds i 0 + ds i 1 = 0)
    (hChain : Wx = ∑ i, (stress i 0 t * dux i 0 + stress i 1 t * dux i 1)) :
    ∃ qx qy, qx + qy = 0 ∧
      HasDerivAt (fun s => riceCurrent (W 0 s) (fun i j => stress i j s)
        (fun i => ux i 0 s) 0) qx t ∧
      HasDerivAt (fun s => riceCurrent (W 1 s) (fun i j => stress i j s)
        (fun i => ux i 1 s) 1) qy t := by
  sorry

/-- Each straight traction-free crack face has zero normal flux. -/
theorem rice_current_crack_face_zero (W : ℝ) {stress : Fin 2 → Fin 2 → ℝ}
    (ux : Fin 2 → ℝ) (hTraction : ∀ i, stress i 1 = 0) :
    riceCurrent W stress ux 1 = 0 := by
  sorry

end Coelestis.Elasticity
