import Mathlib

/-!
# CD-20 · First integral for the critical planar Ginzburg–Landau profile

For a positive order parameter f and magnetic potential A obeying
the critical first-order equations, A² − f² + 2 log f is constant.
The superconducting endpoint (f,A)=(1,0) gives constant −1.
On the branch A ≥ 0 this yields an explicit autonomous scalar
profile equation. Construction of the trajectory across the whole
line and the unrestricted energy-sign theorem remain separate.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

theorem gl_planar_critical_first_integral (f A : ℝ → ℝ) (hp : ∀ x, 0 < f x)
    (hf : ∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2) x)
    (hA : ∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x)
    (s t : ℝ) :
    A s ^ 2 - f s ^ 2 + 2 * Real.log (f s) =
      A t ^ 2 - f t ^ 2 + 2 * Real.log (f t) := by
  let E (x : ℝ) := A x ^ 2 - f x ^ 2 + 2 * Real.log (f x)
  have hE (x : ℝ) : HasDerivAt E 0 x := by
    have hlog := (Real.hasDerivAt_log (hp x).ne').comp x (hf x)
    apply ((((hA x).pow 2).sub ((hf x).pow 2)).add (hlog.const_mul 2)).congr_deriv
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, inv_eq_one_div]
    have h₂ : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [(hp x).ne', h₂] <;> ring
  exact is_const_of_deriv_eq_zero (fun x => (hE x).differentiableAt)
    (fun x => (hE x).deriv) s t

theorem gl_planar_critical_superconducting_branch (f A : ℝ → ℝ) (hp : ∀ x, 0 < f x)
    (hf : ∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2) x)
    (hA : ∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x)
    (hfEnd : Tendsto f atBot (𝓝 1)) (hAEnd : Tendsto A atBot (𝓝 0))
    (x : ℝ) (hAx : 0 ≤ A x) :
    HasDerivAt f (-(f x * Real.sqrt (f x ^ 2 - 1 - 2 * Real.log (f x))) / Real.sqrt 2) x := by
  let E (x : ℝ) := A x ^ 2 - f x ^ 2 + 2 * Real.log (f x)
  have hconst : Tendsto E atBot (𝓝 (E x)) :=
    tendsto_const_nhds.congr (fun y => (gl_planar_critical_first_integral f A hp hf hA x y))
  have hlog : Tendsto (fun y => Real.log (f y)) atBot (𝓝 0) := by
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hfEnd
  have hlim : Tendsto E atBot (𝓝 (-1)) := by
    simpa [E] using ((hAEnd.pow 2).sub (hfEnd.pow 2)).add (hlog.const_mul 2)
  have h := tendsto_nhds_unique hconst hlim
  have hsq : f x ^ 2 - 1 - 2 * Real.log (f x) = A x ^ 2 := by
    dsimp [E] at h
    linarith
  rw [hsq, Real.sqrt_sq hAx, mul_comm]
  exact hf x

theorem gl_planar_first_integral_at_superconducting_endpoint
    (f A : ℝ → ℝ) (hp : ∀ x, 0 < f x)
    (hf : ∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2) x)
    (hA : ∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x)
    (hfEnd : Tendsto f atBot (𝓝 1)) (hAEnd : Tendsto A atBot (𝓝 0)) (x : ℝ) :
    A x ^ 2 - f x ^ 2 + 2 * Real.log (f x) = -1 := by
  have hlog : Tendsto (fun y => 2 * Real.log (f y)) atBot (𝓝 (2 * Real.log 1)) := by
    simpa only [Function.comp_def] using
      ((Real.continuousAt_log one_ne_zero).tendsto.comp hfEnd).const_mul 2
  have hconst : Tendsto (fun _ : ℝ => A x ^ 2 - f x ^ 2 + 2 * Real.log (f x))
      atBot (𝓝 (A x ^ 2 - f x ^ 2 + 2 * Real.log (f x))) := tendsto_const_nhds
  have htotal : Tendsto (fun y : ℝ => A y ^ 2 - f y ^ 2 + 2 * Real.log (f y))
      atBot (𝓝 (0 ^ 2 - 1 ^ 2 + 2 * Real.log 1)) := by
    exact ((hAEnd.pow 2).sub (hfEnd.pow 2)).add hlog
  have h := tendsto_nhds_unique
    (hconst.congr (fun y => gl_planar_critical_first_integral f A hp hf hA x y)) htotal
  simpa using h

end Coelestis.CondensedMatter
