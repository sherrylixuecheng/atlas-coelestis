import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Circular-tube Taylor–Aris dispersion (CE-12)

A passive scalar with molecular diffusivity `D > 0` is transported in steady, fully developed
laminar Poiseuille flow through a straight circular tube of radius `a > 0`. In squared
normalized radius `s = (r/a)^2`, the normalized cross-sectional averaging measure is `ds`
on `[0, 1]`. The velocity relative to the mean `U` is `U (1 - 2 s)`.

In the long-time reduction, the radial corrector solves the steady cell problem. Its
cross-section average is zero, and the radial flux vanishes at the center and wall.
The effective axial diffusivity is the molecular contribution plus the average of the
velocity fluctuation times the corrector. The proof evaluates this average using a
polynomial antiderivative. The variance-rate result separately assumes the integrated
axial moment balance and relaxation of the shear moment to its steady corrector value.
Deriving that balance or relaxation from the time-dependent transport equation, and proving
convergence of the full concentration profile to the one-dimensional model, are outside scope.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.ChemicalEngineering

/-- Poiseuille velocity relative to the cross-section mean. -/
def taylorArisShear (U s : ℝ) : ℝ := U * (1 - 2 * s)

/-- The zero-mean corrector on the squared normalized radial coordinate. -/
noncomputable def taylorArisCorrector (a D U s : ℝ) : ℝ :=
  -(a ^ 2 * U / (4 * D)) * (s - s ^ 2 / 2 - 1 / 3)

/-- The effective axial diffusivity in the steady cell reduction. -/
noncomputable def taylorArisDispersion (a D U : ℝ) : ℝ :=
  D + ∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s

private theorem corrector_derivative (a D U s : ℝ) :
    HasDerivAt (taylorArisCorrector a D U) (-(a ^ 2 * U / (4 * D)) * (1 - s)) s := by
  have h := (((hasDerivAt_id s).sub ((hasDerivAt_pow 2 s).div_const 2)).sub_const
    (1 / 3)).const_mul (-(a ^ 2 * U / (4 * D)))
  convert h using 1
  · rfl
  · simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]
    ring

/-- The circular Poiseuille corrector solves the radial cell equation with zero radial flux
at the center and wall, and with zero cross-section mean. -/
theorem taylor_aris_cell_problem {a D : ℝ} (ha : 0 < a) (hD : 0 < D) (U : ℝ) :
    (∀ s : ℝ, -(4 * D / a ^ 2) *
      deriv (fun x => x * deriv (taylorArisCorrector a D U) x) s = taylorArisShear U s) ∧
    deriv (taylorArisCorrector a D U) 1 = 0 ∧
    (0 : ℝ) * deriv (taylorArisCorrector a D U) 0 = 0 ∧
    (∫ s in (0 : ℝ)..1, taylorArisCorrector a D U s) = 0 := by
  have hFlux : ∀ s : ℝ, (s * deriv (taylorArisCorrector a D U) s) =
      -(a ^ 2 * U / (4 * D)) * (s - s ^ 2) := by
    intro s
    rw [(corrector_derivative a D U s).deriv]
    ring
  refine ⟨?_, ?_, by ring, ?_⟩
  · intro s
    simp only [hFlux, taylorArisShear]
    have h := ((hasDerivAt_id s).sub (hasDerivAt_pow 2 s)).const_mul
      (-(a ^ 2 * U / (4 * D)))
    rw [show deriv (fun x => -(a ^ 2 * U / (4 * D)) * (x - x ^ 2)) s =
        -(a ^ 2 * U / (4 * D)) * (1 - 2 * s) from by
      convert h.deriv using 1 <;> simp [id]]
    field_simp [ne_of_gt ha, ne_of_gt hD]
  · rw [(corrector_derivative a D U 1).deriv]
    ring
  · have hMean : ∀ s : ℝ, HasDerivAt
        (fun x => -(a ^ 2 * U / (4 * D)) * (x ^ 2 / 2 - x ^ 3 / 6 - x / 3))
        (taylorArisCorrector a D U s) s := by
      intro s
      have h := ((((hasDerivAt_pow 2 s).div_const 2).sub
        ((hasDerivAt_pow 3 s).div_const 6)).sub ((hasDerivAt_id s).div_const 3)).const_mul
        (-(a ^ 2 * U / (4 * D)))
      convert h using 1 <;> simp only [taylorArisCorrector, Pi.sub_apply, id_eq, Nat.reduceSub,
        Nat.cast_ofNat, pow_one]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hMean s)
      (Continuous.intervalIntegrable (by unfold taylorArisCorrector; fun_prop) _ _)]
    ring

/-- In the long-time cell reduction, circular Poiseuille shear adds
`a² U² / (48 D)` to the molecular diffusivity. -/
theorem taylor_aris_dispersion {a D : ℝ} (_ha : 0 < a) (hD : 0 < D) (U : ℝ) :
    taylorArisDispersion a D U = D + a ^ 2 * U ^ 2 / (48 * D) := by
  have hPrimitive : ∀ s : ℝ, HasDerivAt
      (fun x => -(a ^ 2 * U ^ 2 / (4 * D)) *
        (x ^ 4 / 4 - 5 * x ^ 3 / 6 + 5 * x ^ 2 / 6 - x / 3))
      (taylorArisShear U s * taylorArisCorrector a D U s) s := by
    intro s
    have h := (((((hasDerivAt_pow 4 s).div_const 4).sub
        (((hasDerivAt_pow 3 s).const_mul 5).div_const 6)).add
        (((hasDerivAt_pow 2 s).const_mul 5).div_const 6)).sub
        ((hasDerivAt_id s).div_const 3)).const_mul (-(a ^ 2 * U ^ 2 / (4 * D)))
    convert h using 1 <;> simp only [taylorArisCorrector, taylorArisShear, Pi.sub_apply, Pi.add_apply, id_eq,
      Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring
  unfold taylorArisDispersion
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hPrimitive s)
    (Continuous.intervalIntegrable (by unfold taylorArisShear taylorArisCorrector; fun_prop) _ _)]
  field_simp [ne_of_gt hD]; ring

/-- The axial variance growth rate tends to twice the effective diffusivity, assuming
the integrated second-moment balance and relaxation of its shear moment. -/
theorem taylor_aris_asymptotic_variance_rate {a D U : ℝ} (ha : 0 < a) (hD : 0 < D)
    (variance shearMoment : ℝ → ℝ)
    (hBalance : ∀ᶠ t in atTop, HasDerivAt variance (2 * (D + shearMoment t)) t)
    (hRelax : Tendsto shearMoment atTop
      (𝓝 (∫ s in (0 : ℝ)..1, taylorArisShear U s * taylorArisCorrector a D U s))) :
    Tendsto (deriv variance) atTop (𝓝 (2 * (D + a ^ 2 * U ^ 2 / (48 * D)))) := by
  have hDLimit : Tendsto (fun _ : ℝ => D) atTop (𝓝 D) := tendsto_const_nhds
  have hLimit := (hDLimit.add hRelax).const_mul 2
  rw [← taylor_aris_dispersion ha hD U]
  refine hLimit.congr' ?_
  filter_upwards [hBalance] with t ht
  exact ht.deriv.symm

end Coelestis.ChemicalEngineering
