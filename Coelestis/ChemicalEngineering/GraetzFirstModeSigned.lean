import Mathlib
import Coelestis.ChemicalEngineering.GraetzFirstModeUnique

/-!
# CE-10 · Simplicity of the first Graetz mode without a sign assumption

On the unit-radius Hagen–Poiseuille tube, suppose a positive regular radial
mode exists at separation constant `q`. Any continuous profile `S` and flux
`K` with the same constant, zero wall profile, zero axis flux, and the
radial Graetz differential equations on `(0,1)` are a common real multiple
of the reference profile and flux on `[0,1]`. The multiplier is fixed by
the profile ratio at half radius. The equal-parameter Lagrange identity
makes the Wronskian constant, and its value at the wall is zero. The
profile ratio then has derivative zero throughout the open interval.

This gives simplicity at an eigenvalue with a positive mode. Existence
and simplicity of higher modes, completeness, reconstruction from inlet
data, and the tube Nusselt limit are separate problems.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Set

namespace Coelestis.ChemicalEngineering

/-- At the positive first-mode eigenvalue, the regular radial eigenspace is one-dimensional. -/
theorem graetz_first_mode_signed (q : ℝ) (R J S K : ℝ → ℝ)
    (hReference : IsGraetzPositiveMode q R J)
    (hS : Continuous S) (hK : Continuous K) (_hAxis : K 0 = 0) (hWall : S 1 = 0)
    (hEq : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt S (K r / r) r ∧
      HasDerivAt K (-q * (r * (1 - r ^ 2)) * S r) r) :
    ∀ r ∈ Icc (0 : ℝ) 1,
      S r = (S (1 / 2) / R (1 / 2)) * R r ∧
      K r = (S (1 / 2) / R (1 / 2)) * J r := by
  obtain ⟨hR, hJ, -, hRWall, hPos, hRefEq⟩ := hReference
  have hWronskian (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      R r * K r - S r * J r = 0 := by
    obtain ⟨t, ht, hSlope⟩ := exists_hasDerivAt_eq_slope
      (fun x => R x * K x - S x * J x) (fun _ => (0 : ℝ)) hr.2 (by fun_prop)
      (fun t ht => by
        have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨hr.1.trans ht.1, ht.2⟩
        simpa using graetz_lagrange_identity q q t R J S K
          (hRefEq t ht').1 (hRefEq t ht').2 (hEq t ht').1 (hEq t ht').2)
    have hDenom : (1 : ℝ) - r ≠ 0 := sub_ne_zero.mpr hr.2.ne'
    simp only [hRWall, hWall, zero_mul, sub_zero] at hSlope
    field_simp at hSlope
    linarith
  let c := S (1 / 2) / R (1 / 2)
  have hHalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hRatioDerivative (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun t => S t / R t) 0 r := by
    have h := ((hEq r hr).1.div (hRefEq r hr).1 (hPos r hr).ne')
    have hNum : K r / r * R r - S r * (J r / r) = 0 := by
      calc
        _ = (R r * K r - S r * J r) / r := by ring
        _ = 0 := by rw [hWronskian r hr, zero_div]
    rw [hNum, zero_div] at h
    exact h
  have hRatio : EqOn (fun t => S t / R t) (fun _ => c) (Ioo (0 : ℝ) 1) :=
    isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo (0 : ℝ) 1).isPreconnected
      (fun r hr => (hRatioDerivative r hr).differentiableAt.differentiableWithinAt)
      (differentiableOn_const c)
      (fun r hr => by rw [(hRatioDerivative r hr).deriv, deriv_const])
      hHalf rfl
  have hProfile : EqOn S (fun r => c * R r) (Ioo (0 : ℝ) 1) := by
    intro r hr
    exact (div_eq_iff (hPos r hr).ne').mp (hRatio hr)
  have hFlux : EqOn K (fun r => c * J r) (Ioo (0 : ℝ) 1) := by
    intro r hr
    apply mul_left_cancel₀ (hPos r hr).ne'
    have h := sub_eq_zero.mp (hWronskian r hr)
    rw [hProfile hr] at h
    exact h.trans (by ring)
  rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
  have hProfileClosed := hProfile.closure hS (hR.const_mul c)
  have hFluxClosed := hFlux.closure hK (hJ.const_mul c)
  exact fun _ hr => ⟨hProfileClosed hr, hFluxClosed hr⟩

end Coelestis.ChemicalEngineering
