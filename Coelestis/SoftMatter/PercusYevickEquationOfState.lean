import Coelestis.SoftMatter.PercusYevickParentAssembly
import Coelestis.SoftMatter.PercusYevickCoreMoment
import Mathlib

/-!
# PS-21 · Percus–Yevick hard spheres: compressibility equation of state

Three-dimensional hard spheres of unit diameter at packing fraction `η`, `0 < η < 1`.
The compressibility route relates the reduced pressure `Z = βP/ρ` to the direct
correlation function `c`: `β (∂P/∂ρ)_T = 1 − ρ ∫ c(r) d³r`. At unit diameter
`ρ = 6η/π`, so in terms of the packing fraction this reads
`d(η Z)/dη = 1 − 24 η ∫₀¹ r² c(η, r) dr`, with `c` vanishing outside the core.

Setting and assumptions (all explicit hypotheses):
* `hRoute`: for every packing fraction in `(0, η)` the function `x ↦ x Z(x)` has the
  compressibility-route derivative computed from the core direct correlation;
* `hContinuous`: `x ↦ x Z(x)` is continuous on `[0, η]` (the dilute limit is regular,
  so `η Z(η) → 0` as `η → 0`);
* for the version from the Baxter factor, the two Baxter moment equations and the
  Baxter direct-correlation equation hold at every packing fraction in `(0, η)`
  and every `r ∈ (0, 1]`.

Results.
* `percusYevick_pressure_derivative_of_baxter`: the core moment of the direct
  correlation determined by the Baxter equations is the Percus–Yevick inverse
  compressibility `(1 + 2η)²/(1 − η)⁴`, which is the derivative of the
  compressibility-route pressure `η(1 + η + η²)/(1 − η)³`.
* `percusYevick_compressibility_equation_of_state`: integrating the compressibility
  route from zero density gives the Percus–Yevick compressibility equation of state
  `Z = (1 + η + η²)/(1 − η)³`.
* `percusYevick_equation_of_state_of_baxter`: the same equation of state with the
  direct correlation supplied only through the Baxter factor equations.

Proof sketch: the Baxter equations fix the core polynomial (PS-72.1), its moment is
the inverse compressibility (PS-35.1), and the rational pressure has that derivative
(PS-32.1). The difference of `x Z(x)` and the rational pressure has zero derivative
on `(0, η)` and vanishes at zero, so by the mean value theorem it vanishes at `η`.

Not covered: the reduction of the Ornstein–Zernike convolution equation with the
Percus–Yevick closure to the Baxter factor equations; the virial-route equation of
state; thermodynamic consistency of the two routes; potentials other than hard spheres.

Catalogue id: PS-21 (with a proposed link proposition for PS-72).
Written by Claude Opus 5.5 medium; builds on modules by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory

/-- PS-72 link: the core moment of the direct correlation fixed by the Baxter factor
equations equals the Percus–Yevick inverse compressibility, and it is the derivative of
the compressibility-route pressure. -/
theorem percusYevick_pressure_derivative_of_baxter (η a b : ℝ) (c : ℝ → ℝ) (hη : η < 1)
    (ha : a = 1 - 12 * η * (∫ x in (0 : ℝ)..1, percusYevickBaxterFactor a b x))
    (hb : b = 12 * η * (∫ x in (0 : ℝ)..1, x * percusYevickBaxterFactor a b x))
    (hDirect : ∀ r ∈ Set.Ioc (0 : ℝ) 1, r * c r = -(a * r + b) +
      12 * η * (∫ x in r..1, (a * x + b) * percusYevickBaxterFactor a b (x - r))) :
    1 - 24 * η * (∫ r in (0 : ℝ)..1, r ^ 2 * c r) = (1 + 2 * η) ^ 2 / (1 - η) ^ 4 ∧
      HasDerivAt (fun x : ℝ => x * (1 + x + x ^ 2) / (1 - x) ^ 3)
        (1 - 24 * η * (∫ r in (0 : ℝ)..1, r ^ 2 * c r)) η := by
  have hCore : (∫ r in (0 : ℝ)..1, r ^ 2 * c r) =
      ∫ r in (0 : ℝ)..1, r ^ 2 * percusYevickCore η r := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le zero_le_one] at hr
    rw [percusYevick_baxter_core η a b r (c r) hη hr.1 ha hb (hDirect r hr)]
  have hMoment :
      1 - 24 * η * (∫ r in (0 : ℝ)..1, r ^ 2 * c r) = (1 + 2 * η) ^ 2 / (1 - η) ^ 4 := by
    rw [hCore]
    exact percusYevick_inverse_compressibility η hη
  refine ⟨hMoment, ?_⟩
  rw [hMoment]
  exact percusYevick_reduced_pressure η hη

/-- PS-21: integrating the compressibility route from zero density gives the
Percus–Yevick compressibility equation of state. -/
theorem percusYevick_compressibility_equation_of_state (η : ℝ) (hPos : 0 < η)
    (hPacking : η < 1) (Z : ℝ → ℝ)
    (hContinuous : ContinuousOn (fun x : ℝ => x * Z x) (Set.Icc 0 η))
    (hRoute : ∀ x ∈ Set.Ioo 0 η, HasDerivAt (fun y : ℝ => y * Z y)
      (1 - 24 * x * (∫ r in (0 : ℝ)..1, r ^ 2 * percusYevickCore x r)) x) :
    Z η = (1 + η + η ^ 2) / (1 - η) ^ 3 := by
  have hFcont : ContinuousOn (fun x : ℝ => x * (1 + x + x ^ 2) / (1 - x) ^ 3)
      (Set.Icc 0 η) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx
    exact pow_ne_zero 3 (sub_ne_zero.mpr (lt_of_le_of_lt hx.2 hPacking).ne')
  have hFlat : ∀ x ∈ Set.Ioo 0 η, HasDerivAt
      (fun y : ℝ => y * Z y - y * (1 + y + y ^ 2) / (1 - y) ^ 3) 0 x := by
    intro x hx
    have hx1 : x < 1 := lt_trans hx.2 hPacking
    have hZ := hRoute x hx
    rw [percusYevick_inverse_compressibility x hx1] at hZ
    exact (hZ.sub (percusYevick_reduced_pressure x hx1)).congr_deriv (sub_self _)
  obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope
    (fun y : ℝ => y * Z y - y * (1 + y + y ^ 2) / (1 - y) ^ 3) (fun _ => 0) hPos
    (hContinuous.sub hFcont) hFlat
  simp only [zero_mul, zero_div, sub_zero, sub_self] at hξ
  have hDiff : η * Z η - η * (1 + η + η ^ 2) / (1 - η) ^ 3 = 0 := by
    rw [eq_comm, div_eq_zero_iff] at hξ
    rcases hξ with hξ | hξ
    · exact hξ
    · exact absurd hξ hPos.ne'
  have hMul : η * Z η = η * ((1 + η + η ^ 2) / (1 - η) ^ 3) := by
    rw [← mul_div_assoc]
    linarith
  exact mul_left_cancel₀ hPos.ne' hMul

/-- PS-21: the compressibility equation of state with the direct correlation supplied
only through the Baxter factor equations at each packing fraction. -/
theorem percusYevick_equation_of_state_of_baxter (η : ℝ) (hPos : 0 < η)
    (hPacking : η < 1) (Z a b : ℝ → ℝ) (c : ℝ → ℝ → ℝ)
    (hContinuous : ContinuousOn (fun x : ℝ => x * Z x) (Set.Icc 0 η))
    (ha : ∀ x ∈ Set.Ioo 0 η,
      a x = 1 - 12 * x * (∫ s in (0 : ℝ)..1, percusYevickBaxterFactor (a x) (b x) s))
    (hb : ∀ x ∈ Set.Ioo 0 η,
      b x = 12 * x * (∫ s in (0 : ℝ)..1, s * percusYevickBaxterFactor (a x) (b x) s))
    (hDirect : ∀ x ∈ Set.Ioo 0 η, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      r * c x r = -(a x * r + b x) +
        12 * x * (∫ s in r..1, (a x * s + b x) * percusYevickBaxterFactor (a x) (b x) (s - r)))
    (hRoute : ∀ x ∈ Set.Ioo 0 η, HasDerivAt (fun y : ℝ => y * Z y)
      (1 - 24 * x * (∫ r in (0 : ℝ)..1, r ^ 2 * c x r)) x) :
    Z η = (1 + η + η ^ 2) / (1 - η) ^ 3 := by
  refine percusYevick_compressibility_equation_of_state η hPos hPacking Z hContinuous ?_
  intro x hx
  have hx1 : x < 1 := lt_trans hx.2 hPacking
  obtain ⟨hMoment, -⟩ := percusYevick_pressure_derivative_of_baxter x (a x) (b x) (c x) hx1
    (ha x hx) (hb x hx) (hDirect x hx)
  have hZ := hRoute x hx
  rw [hMoment] at hZ
  rwa [percusYevick_inverse_compressibility x hx1]

end Coelestis.SoftMatter
