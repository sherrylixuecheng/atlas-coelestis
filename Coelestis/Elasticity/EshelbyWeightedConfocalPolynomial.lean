import Coelestis.Elasticity.EshelbyWeightedConfocalKernel
import Coelestis.Elasticity.EshelbyEllipsoidInteriorPotential

/-!
# EA-14 · Fixed-cutoff polynomial of the weighted confocal integral

For positive semiaxes and a fixed nonnegative lower cutoff, the absolute
integrals of the confocal moments exist. The weighted confocal expression
for density power `m` is a polynomial in the coordinate squares, of
degree at most `m + 1` in those squares. The powers `m = 1, 2` give
quartic and sextic spatial polynomials. The normalization comes from
Bollimpalli (2022), §2, Eq. (6), DOI 10.1093/mnras/stac2153, converted
to the Newtonian `1/(4π)` convention. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter MeasureTheory Set

namespace Coelestis.Elasticity

/-- The moment from a finite product of confocal reciprocal denominators. -/
noncomputable def eshelbyWeightedConfocalMoment {k : ℕ} (a : Fin 3 → ℝ)
    (j : Fin k → Fin 3) (t : ℝ) : ℝ :=
  ∫ s in Ioi t, eshelbyConfocalWeight a s * ∏ i, (a (j i) ^ 2 + s)⁻¹

/-- The weighted confocal integral with a fixed lower cutoff. -/
noncomputable def eshelbyFixedWeightedConfocalPotential (a x : Fin 3 → ℝ)
    (m : ℕ) (t : ℝ) : ℝ :=
  (4 * ((m : ℝ) + 1))⁻¹ * ∫ s in Ioi t, eshelbyConfocalWeight a s * eshelbyConfocalDeficit a x s ^ (m + 1)

/-- Confocal moments of any finite order are absolutely integrable. -/
theorem eshelby_weighted_confocal_moment_integrable {k : ℕ} (a : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (j : Fin k → Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun s => eshelbyConfocalWeight a s * ∏ i, (a (j i) ^ 2 + s)⁻¹) (Ioi t) := by
  let U := fun s => ∏ i, (a (j i) ^ 2 + s)⁻¹
  let C := ∏ i, (a (j i) ^ 2)⁻¹
  have hW0 : IntegrableOn (eshelbyConfocalWeight a) (Ioi 0) := by
    simpa using (eshelby_interior_confocal_quadratic a ha 0).1
  have hW : IntegrableOn (eshelbyConfocalWeight a) (Ioi t) :=
    hW0.mono_set (Ioi_subset_Ioi_iff.mpr ht)
  have hWmeas : Measurable (eshelbyConfocalWeight a) := by
    unfold eshelbyConfocalWeight
    simp only [Fin.prod_univ_three]
    fun_prop
  have hUmeas : Measurable U := by unfold U; fun_prop
  refine (hW.const_mul C).mono' (hWmeas.mul hUmeas).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 ≤ s := ht.trans hs.le
  have hWpos : 0 ≤ eshelbyConfocalWeight a s := by
    unfold eshelbyConfocalWeight
    exact Finset.prod_nonneg fun i _ => mul_nonneg (ha i).le
      (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hs0) _)
  have hUpos : 0 ≤ U s := Finset.prod_nonneg fun i _ => inv_nonneg.mpr (by positivity)
  have hUC : U s ≤ C := Finset.prod_le_prod₀
    (fun i _ => inv_nonneg.mpr (by positivity)) (fun i _ => by
      simp only [← one_div]
      exact one_div_le_one_div_of_le (sq_pos_of_pos (ha (j i))) (le_add_of_nonneg_right hs0))
  change ‖eshelbyConfocalWeight a s * U s‖ ≤ C * eshelbyConfocalWeight a s
  rw [Real.norm_of_nonneg (mul_nonneg hWpos hUpos), mul_comm C]
  exact mul_le_mul_of_nonneg_left hUC hWpos

/-- The fixed-cutoff integral is absolutely integrable and equals its finite confocal polynomial. -/
theorem eshelby_fixed_weighted_confocal_polynomial (a x : Fin 3 → ℝ)
    (ha : ∀ i, 0 < a i) (m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    IntegrableOn (fun s => eshelbyConfocalWeight a s * eshelbyConfocalDeficit a x s ^ (m + 1)) (Ioi t) ∧
      eshelbyFixedWeightedConfocalPotential a x m t =
        (4 * ((m : ℝ) + 1))⁻¹ * ∑ k ∈ Finset.range (m + 2),
          (((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k) *
            ∑ j : Fin k → Fin 3, (∏ i, x (j i) ^ 2) * eshelbyWeightedConfocalMoment a j t := by
  let W := eshelbyConfocalWeight a
  let Q := eshelbyConfocalLevel a x
  let n := m + 1
  let c (k : ℕ) (j : Fin k → Fin 3) := ∏ i, x (j i) ^ 2
  let T (k : ℕ) (j : Fin k → Fin 3) (s : ℝ) := W s * ∏ i, (a (j i) ^ 2 + s)⁻¹
  let P (k : ℕ) (s : ℝ) := W s * Q s ^ k
  let A (k : ℕ) := ((n.choose k : ℕ) : ℝ) * (-1 : ℝ) ^ k
  have hM (k : ℕ) (j : Fin k → Fin 3) : IntegrableOn (T k j) (Ioi t) :=
    eshelby_weighted_confocal_moment_integrable a ha j t ht
  have hPowEq (k : ℕ) : P k = fun s => ∑ j : Fin k → Fin 3, c k j * T k j s := by
    funext s
    unfold P Q eshelbyConfocalLevel
    rw [Fintype.sum_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, T, div_eq_mul_inv, Finset.prod_mul_distrib]
    ring
  have hPowInt (k : ℕ) : IntegrableOn (P k) (Ioi t) := by
    rw [hPowEq]
    exact integrable_finsetSum _ fun j _ => (hM k j).const_mul (c k j)
  have hPowIntegral (k : ℕ) :
      (∫ s in Ioi t, P k s) = ∑ j : Fin k → Fin 3, c k j * eshelbyWeightedConfocalMoment a j t := by
    rw [hPowEq, integral_finsetSum _ (fun j _ => (hM k j).const_mul (c k j))]
    simp only [integral_const_mul, T, W, eshelbyWeightedConfocalMoment]
  have hBin (s : ℝ) : W s * eshelbyConfocalDeficit a x s ^ n =
      ∑ k ∈ Finset.range (n + 1), A k * P k s := by
    change W s * (1 - Q s) ^ n = _
    rw [sub_eq_add_neg, add_comm 1, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [show -(Q s) = (-1 : ℝ) * Q s by ring, mul_pow]
    simp only [one_pow, mul_one, A, P]
    ring
  have hFirst : (fun s => W s * eshelbyConfocalDeficit a x s ^ n) =
      (fun s => ∑ k ∈ Finset.range (n + 1), A k * P k s) := funext hBin
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun s => W s * eshelbyConfocalDeficit a x s ^ n) (Ioi t)
    rw [hFirst]
    exact integrable_finsetSum _ fun k _ => (hPowInt k).const_mul (A k)
  · unfold eshelbyFixedWeightedConfocalPotential
    change (4 * ((m : ℝ) + 1))⁻¹ * (∫ s in Ioi t, W s * eshelbyConfocalDeficit a x s ^ n) = _
    rw [hFirst, integral_finsetSum _ (fun k _ => (hPowInt k).const_mul (A k))]
    simp_rw [integral_const_mul, hPowIntegral]
    rfl

end Coelestis.Elasticity
