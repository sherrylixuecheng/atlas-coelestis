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
  let rate (i j : Fin 2) := ds i j * ux i j t + stress i j t * dux i j
  have hsum (j : Fin 2) :
      HasDerivAt (fun s => ∑ i : Fin 2, stress i j s * ux i j s) (∑ i, rate i j) t :=
    HasDerivAt.fun_sum fun i _ => (hs i j).mul (hu i j)
  refine ⟨Wx - ∑ i, rate i 0, 0 - ∑ i, rate i 1, ?_, ?_, ?_⟩
  · rw [hChain, zero_sub, ← sub_eq_add_neg, sub_sub, ← Finset.sum_add_distrib]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro i _
    have h := congrArg (fun x => x * ux i 1 t) (hEquil i)
    dsimp [rate]
    rw [hSameGradient i]
    linear_combination -h
  · convert hW.sub (hsum 0) using 1
    ext s
    simp [riceCurrent, Pi.sub_apply]
  · convert (hasDerivAt_const t (0 : ℝ)).sub (hsum 1) using 1
    ext s
    simp [riceCurrent, Pi.sub_apply]

/-- Each straight traction-free crack face has zero normal flux. -/
theorem rice_current_crack_face_zero (W : ℝ) {stress : Fin 2 → Fin 2 → ℝ}
    (ux : Fin 2 → ℝ) (hTraction : ∀ i, stress i 1 = 0) :
    riceCurrent W stress ux 1 = 0 := by
  simp [riceCurrent, hTraction]

end Coelestis.Elasticity
