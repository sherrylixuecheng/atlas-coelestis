import Coelestis.SoftMatter.OnsagerDiluteGlobalMinimum
import Coelestis.SoftMatter.OnsagerPairCentering

/-!
# PS-13 · Kernel-range bound for the dilute Onsager functional

The orientation law is a probability measure and the admissible density is nonnegative,
normalized, and has finite relative entropy. A constant added to a quadratic interaction of
the density deviation has no effect because the deviation has zero mass. For a kernel with
values in `[lo, hi]`, subtracting its midpoint reduces its absolute bound to `(hi − lo)/2`.
The existing entropy estimate thus gives the coefficient `1 − 2 C (hi − lo)` for coupling `C`.
For a symmetric kernel with constant row mean, the estimate applies to the original pair
energy relative to the isotropic density.

This is a sufficient dilute bound, with the excluded-volume kernel supplied as an input.
The exact transition and coexistence are outside the scope of the argument.
The underlying model is due to Onsager (1949), DOI `10.1111/j.1749-6632.1949.tb27296.x`.
Catalogue id PS-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open MeasureTheory Filter

/-- The centered free-energy bound depends on the width of the interaction kernel's range. -/
theorem onsager_dilute_kernel_range {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (K : X × X → ℝ) (C lo hi : ℝ)
    (hC : 0 ≤ C) (hRange : lo ≤ hi)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hNorm : ∫ x, f x ∂μ = 1)
    (hEnt : Integrable (fun x => f x * Real.log (f x) - f x + 1) μ)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBounds : ∀ z, lo ≤ K z ∧ K z ≤ hi) :
    (1 - 2 * C * (hi - lo)) * (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) ≤
      (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) +
        C * (∫ z, K z * ((f z.1 - 1) * (f z.2 - 1)) ∂(μ.prod μ)) := by
  let center := (lo + hi) / 2
  let radius := (hi - lo) / 2
  let K₀ (z : X × X) := K z - center
  have hRadius : 0 ≤ radius := div_nonneg (sub_nonneg.mpr hRange) (by norm_num)
  have hK₀ : AEStronglyMeasurable K₀ (μ.prod μ) := hK.sub aestronglyMeasurable_const
  have hK₀Bound (z : X × X) : |K₀ z| ≤ radius := by
    have ⟨hLo, hHi⟩ := hBounds z
    unfold K₀ center radius
    rw [abs_le]
    constructor <;> linarith
  let d (x : X) := f x - 1
  have hd : Integrable d μ := hf.sub (integrable_const 1)
  have hMass : (∫ x, d x ∂μ) = 0 := by
    unfold d
    rw [integral_sub hf (integrable_const 1), hNorm]
    simp
  have hProd : Integrable (fun z => d z.1 * d z.2) (μ.prod μ) := hd.mul_prod hd
  have hPair : Integrable (fun z => K₀ z * (d z.1 * d z.2)) (μ.prod μ) := by
    refine (hProd.norm.const_mul radius).mono' (hK₀.mul hProd.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hK₀Bound z) (norm_nonneg _)
  have hConstant : (∫ z, center * (d z.1 * d z.2) ∂(μ.prod μ)) = 0 := by
    rw [integral_const_mul, integral_prod_mul d d, hMass, zero_mul, mul_zero]
  have hSame :
      (∫ z, K z * (d z.1 * d z.2) ∂(μ.prod μ)) =
        ∫ z, K₀ z * (d z.1 * d z.2) ∂(μ.prod μ) := calc
    _ = ∫ z, K₀ z * (d z.1 * d z.2) + center * (d z.1 * d z.2) ∂(μ.prod μ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by unfold K₀; ring
    _ = _ := by rw [integral_add hPair (hProd.const_mul center), hConstant, add_zero]
  have h := onsager_dilute_global_minimum μ f K₀ C radius hC hRadius
    hf0 hf hNorm hEnt hK₀ hK₀Bound
  have hFactor : 1 - 4 * C * radius = 1 - 2 * C * (hi - lo) := by unfold radius; ring
  rw [hFactor, ← hSame] at h
  exact h

/-- For a symmetric constant-row kernel, the same bound compares physical pair energies. -/
theorem onsager_dilute_pair_energy_range {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X → ℝ) (K : X × X → ℝ) (C lo hi m : ℝ)
    (hC : 0 ≤ C) (hRange : lo ≤ hi)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f μ) (hNorm : ∫ x, f x ∂μ = 1)
    (hEnt : Integrable (fun x => f x * Real.log (f x) - f x + 1) μ)
    (hK : AEStronglyMeasurable K (μ.prod μ)) (hBounds : ∀ z, lo ≤ K z ∧ K z ≤ hi)
    (hSymm : ∀ x y, K (x, y) = K (y, x)) (hRow : ∀ x, (∫ y, K (x, y) ∂μ) = m) :
    (1 - 2 * C * (hi - lo)) * (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) ≤
      (∫ x, (f x * Real.log (f x) - f x + 1) ∂μ) +
        C * ((∫ z, K z * (f z.1 * f z.2) ∂(μ.prod μ)) - m) := by
  have hAbs (z : X × X) : |K z| ≤ max |lo| |hi| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · exact (neg_le_neg (le_max_left |lo| |hi|)).trans ((neg_abs_le lo).trans (hBounds z).1)
    · exact (hBounds z).2.trans ((le_abs_self hi).trans (le_max_right |lo| |hi|))
  rw [onsager_pair_energy_centered μ K f m (max |lo| |hi|) hK hAbs hSymm hRow hf hNorm]
  have hShiftMeas : AEStronglyMeasurable (fun z => K z - m) (μ.prod μ) :=
    hK.sub aestronglyMeasurable_const
  have hShiftBounds (z : X × X) : lo - m ≤ K z - m ∧ K z - m ≤ hi - m :=
    ⟨sub_le_sub_right (hBounds z).1 m, sub_le_sub_right (hBounds z).2 m⟩
  have h := onsager_dilute_kernel_range μ f (fun z => K z - m) C (lo - m) (hi - m)
    hC (sub_le_sub_right hRange m) hf0 hf hNorm hEnt hShiftMeas hShiftBounds
  have hWidth : hi - m - (lo - m) = hi - lo := by ring
  rwa [hWidth] at h

end Coelestis.SoftMatter
