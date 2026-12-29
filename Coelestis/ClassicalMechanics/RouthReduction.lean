import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-!
# Routh reduction with several cyclic and several noncyclic coordinates (CM-24)

Theory. A Lagrangian `L(q, v, w)` that does not depend on the cyclic coordinates `s`, only on
their velocities `w`. The momenta `p = ∂L/∂w` are conserved.

Setting. `E` (noncyclic) and `F` (cyclic) are arbitrary real normed spaces; `L` is Fréchet
differentiable and need not be quadratic. `Y(q, v)` is a differentiable velocity reconstruction
with `∂L/∂w (q, v, Y(q, v)) = p`. The Routhian is `R(q, v) = L(q, v, Y(q, v)) - p(Y(q, v))`.

Main results.
* `routhian_hasFDerivAt`: the partial derivatives of `R` in `(q, v)` are those of `L` at the
  reconstructed velocity; the derivative of `Y` drops out.
* `routh_euler_lagrange_iff`: a curve solves the noncyclic Euler-Lagrange equation of `L` at the
  reconstructed cyclic velocity iff it solves the Euler-Lagrange equation of `R`.
* `restricted_lagrangian_wrong_force`: without the term `-p(Y)` the force has the wrong sign
  already for the free particle in polar coordinates.

Proof sketch. Chain rule; `L'(a, b, Y'(a, b)) - p(Y'(a, b)) = L'(a, b, 0)`.

Not covered: existence of `Y` (invertibility of the cyclic Hessian; see CM-60 for the quadratic
case), dependence on time, reduction by nonabelian groups.

Catalogue id: CM-24. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Routhian of a Lagrangian `L(q, v, w)` at cyclic momentum `p` with reconstruction `Y`. -/
def generalRouthian (L : E × E × F → ℝ) (p : F →L[ℝ] ℝ) (Y : E × E → F) (r : E × E) : ℝ :=
  L (r.1, r.2, Y r) - p (Y r)

/-- **Partial derivatives of the Routhian.** -/
theorem routhian_hasFDerivAt (L : E × E × F → ℝ) (L' : E × E × F →L[ℝ] ℝ) (p : F →L[ℝ] ℝ)
    (Y : E × E → F) (Y' : E × E →L[ℝ] F) (r : E × E)
    (hL : HasFDerivAt L L' (r.1, r.2, Y r)) (hY : HasFDerivAt Y Y' r)
    (hMomentum : ∀ w : F, L' (0, 0, w) = p w) :
    HasFDerivAt (generalRouthian L p Y)
      (L'.comp ((fst ℝ E E).prod ((snd ℝ E E).prod (0 : E × E →L[ℝ] F)))) r := by
  have hMap := (fst ℝ E E).hasFDerivAt.prodMk ((snd ℝ E E).hasFDerivAt.prodMk hY)
  have hComp := hL.comp r hMap
  have hCost := p.hasFDerivAt.comp r hY
  have hLinear :
      L'.comp ((fst ℝ E E).prod ((snd ℝ E E).prod Y')) - p.comp Y' =
        L'.comp ((fst ℝ E E).prod ((snd ℝ E E).prod (0 : E × E →L[ℝ] F))) := by
    apply ContinuousLinearMap.ext
    intro w
    change L' (w.1, w.2, Y' w) - p (Y' w) = L' (w.1, w.2, 0)
    have hSplit : L' (w.1, w.2, Y' w) = L' (w.1, w.2, 0) + p (Y' w) := by
      rw [← hMomentum (Y' w), ← map_add]
      simp
    rw [hSplit, add_sub_cancel_right]
  rw [← hLinear]
  exact hComp.sub hCost

/-- **Reduced equations.** Along any curve `(q, v)`, the noncyclic Euler-Lagrange equation of `L`
at the reconstructed cyclic velocity is the Euler-Lagrange equation of the Routhian. -/
theorem routh_euler_lagrange_iff (L : E × E × F → ℝ) (dL : E × E × F → (E × E × F →L[ℝ] ℝ))
    (p : F →L[ℝ] ℝ) (Y : E × E → F) (dY : E × E → (E × E →L[ℝ] F))
    (hL : ∀ x, HasFDerivAt L (dL x) x) (hY : ∀ r, HasFDerivAt Y (dY r) r)
    (hMomentum : ∀ (r : E × E) (w : F), dL (r.1, r.2, Y r) (0, 0, w) = p w) (q v : ℝ → E) :
    (∀ t, HasDerivAt
        (fun τ => (dL (q τ, v τ, Y (q τ, v τ))).comp ((inr ℝ E (E × F)).comp (inl ℝ E F)))
        ((dL (q t, v t, Y (q t, v t))).comp (inl ℝ E (E × F))) t) ↔
      ∀ t, HasDerivAt
        (fun τ => (fderiv ℝ (generalRouthian L p Y) (q τ, v τ)).comp (inr ℝ E E))
        ((fderiv ℝ (generalRouthian L p Y) (q t, v t)).comp (inl ℝ E E)) t := by
  have hR (r : E × E) :
      fderiv ℝ (generalRouthian L p Y) r =
        (dL (r.1, r.2, Y r)).comp (fst ℝ E E |>.prod ((snd ℝ E E).prod (0 : E × E →L[ℝ] F))) :=
    (routhian_hasFDerivAt L _ p Y _ r (hL _) (hY _) (hMomentum r)).fderiv
  have hQ (r : E × E) :
      (fderiv ℝ (generalRouthian L p Y) r).comp (inl ℝ E E) =
        (dL (r.1, r.2, Y r)).comp (inl ℝ E (E × F)) := by
    rw [hR]
    ext w
    rfl
  have hV (r : E × E) :
      (fderiv ℝ (generalRouthian L p Y) r).comp (inr ℝ E E) =
        (dL (r.1, r.2, Y r)).comp ((inr ℝ E (E × F)).comp (inl ℝ E F)) := by
    rw [hR]
    ext w
    rfl
  simp only [hQ, hV]

/-- **The term `-p(Y)` cannot be omitted.** For the free unit-mass particle in polar coordinates,
`L = v²/2 + q² w²/2`, at `q = 1`, `w = 1` (so `p = 1`, `Y(q) = 1/q²`): the true radial force is
`+1`, the Routhian gives `+1`, and the restricted Lagrangian gives `-1`. -/
theorem restricted_lagrangian_wrong_force :
    HasDerivAt (fun q : ℝ => 1 / 2 * q ^ 2 * 1 ^ 2) 1 1 ∧
      HasDerivAt (fun q : ℝ => 1 / 2 * q ^ 2 * ((q ^ 2)⁻¹) ^ 2 - 1 * (q ^ 2)⁻¹) 1 1 ∧
      HasDerivAt (fun q : ℝ => 1 / 2 * q ^ 2 * ((q ^ 2)⁻¹) ^ 2) (-1) 1 := by
  have hSquare := hasDerivAt_pow 2 (1 : ℝ)
  have hInv : HasDerivAt (fun q : ℝ => (q ^ 2)⁻¹) (-2) 1 := by
    convert hSquare.inv (by norm_num : (1 : ℝ) ^ 2 ≠ 0) using 1 <;> norm_num
  have hPart := (hSquare.const_mul (1 / 2)).mul (hInv.pow 2)
  refine ⟨?_, ?_, ?_⟩
  · convert (hSquare.const_mul (1 / 2)).mul_const (1 ^ 2 : ℝ) using 1 <;> norm_num
  · convert hPart.sub (hInv.const_mul 1) using 1 <;> norm_num
  · convert hPart using 1 <;> norm_num

end Coelestis.ClassicalMechanics
