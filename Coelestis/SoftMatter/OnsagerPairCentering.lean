import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# PS-13 · Centered interaction energy relative to isotropy

On a probability orientation space, take an integrable unit-mass
density and a bounded measurable symmetric excluded-volume kernel
whose row average is the constant `m`. The physical pair energy
relative to the density 1 equals the interaction of the density
deviation with itself against the centered kernel `K - m`.
Fubini cancels the two linear terms and the mass constraint cancels
the constant-kernel quadratic term. This relates the usual pair
energy to the centered functional used in the global threshold
argument.

The constant spherical marginal and the other assumptions must be
verified when applying this result to a specific kernel. This step
does not establish minimizer existence or symmetry breaking.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.SoftMatter

theorem onsager_pair_energy_centered {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (K : X × X → ℝ) (f : X → ℝ) (m B : ℝ)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBound : ∀ z, |K z| ≤ B)
    (hSymm : ∀ x y, K (x, y) = K (y, x))
    (hRow : ∀ x, (∫ y, K (x, y) ∂μ) = m)
    (hf : Integrable f μ) (hNorm : (∫ x, f x ∂μ) = 1) :
    (∫ z, K z * (f z.1 * f z.2) ∂(μ.prod μ)) - m =
      ∫ z, (K z - m) * ((f z.1 - 1) * (f z.2 - 1)) ∂(μ.prod μ) := by
  let d : X → ℝ := f - 1
  let J (g h : X → ℝ) (z : X × X) := K z * (g z.1 * h z.2)
  have hOne : Integrable (1 : X → ℝ) μ := integrable_const 1
  have hd : Integrable d μ := hf.sub hOne
  have hMass : (∫ x, d x ∂μ) = 0 := by
    unfold d
    rw [integral_sub' hf hOne, hNorm]
    simp
  have hInt {g h : X → ℝ} (hg : Integrable g μ) (hh : Integrable h μ) :
      Integrable (J g h) (μ.prod μ) := by
    have hMajor := (hg.abs.mul_prod hh.abs).const_mul B
    refine hMajor.mono' (hK.mul (hg.mul_prod hh).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun z => by
      change ‖J g h z‖ ≤ B * (|g z.1| * |h z.2|)
      dsimp only [J]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hBound z) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hLeft {g : X → ℝ} (hg : Integrable g μ) :
      (∫ z, J g 1 z ∂(μ.prod μ)) = (∫ x, g x ∂μ) * m := by
    rw [integral_prod _ (hInt hg hOne), ← integral_mul_const]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [J, Pi.one_apply, mul_one]
      rw [integral_mul_const, hRow, mul_comm]
  have hRight : (∫ z, J 1 d z ∂(μ.prod μ)) = 0 := by
    rw [integral_prod_symm _ (hInt hOne hd)]
    calc
      _ = ∫ y, (∫ x, J d 1 (y, x) ∂μ) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            simp [J, hSymm x y]
      _ = 0 := by rw [← integral_prod _ (hInt hd hOne), hLeft hd, hMass, zero_mul]
  have hOnePair : (∫ z, J 1 1 z ∂(μ.prod μ)) = m := by
    rw [hLeft hOne]
    simp
  have hDecomp :
      (∫ z, J f f z ∂(μ.prod μ)) = m + ∫ z, J d d z ∂(μ.prod μ) := by
    have hPoint : J f f = J 1 1 + J d 1 + J 1 d + J d d := by
      funext z
      simp only [J, Pi.add_apply, Pi.sub_apply, Pi.one_apply, d]
      ring
    rw [hPoint, integral_add' (((hInt hOne hOne).add (hInt hd hOne)).add
      (hInt hOne hd)) (hInt hd hd),
      integral_add' ((hInt hOne hOne).add (hInt hd hOne)) (hInt hOne hd),
      integral_add' (hInt hOne hOne) (hInt hd hOne), hOnePair, hLeft hd,
      hMass, hRight]
    ring
  have hShift : (∫ z, m * (d z.1 * d z.2) ∂(μ.prod μ)) = 0 := by
    rw [integral_const_mul, integral_prod_mul d d, hMass, zero_mul, mul_zero]
  change (∫ z, J f f z ∂(μ.prod μ)) - m =
    ∫ z, (K z - m) * (d z.1 * d z.2) ∂(μ.prod μ)
  simp_rw [sub_mul]
  rw [integral_sub (hInt hd hd) ((hd.mul_prod hd).const_mul m), hShift, hDecomp]
  ring

end Coelestis.SoftMatter
