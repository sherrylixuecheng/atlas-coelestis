import Coelestis.Elasticity.EshelbyEllipsoidShapeFactors

/-!
# EA-14 · Interior confocal potential of a triaxial ellipsoid

In principal-axis coordinates and for positive semiaxes, use the
three-dimensional interior confocal integral with lower cutoff zero.
Its integrand is the confocal weight times
`1 - Σᵢ xᵢ² / (aᵢ² + s)` and the normalization is `1/4`.
The weight and the first confocal kernels are absolutely integrable.
Splitting their integrals yields a quadratic function whose Hessian is
the negative diagonal matrix of the EA-69 shape factors. The
normalization of those factors gives Hessian trace `-1`.

The theorem computes the interior expression, with its polynomial
continuation used for derivatives. It does not identify this integral
with the Newtonian volume potential of the ellipsoid or construct the
elastic transmission solution. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Elasticity

/-- Normalized interior confocal expression with lower cutoff zero.
Outside the ellipsoid this same expression is used only as an algebraic
continuation of the interior formula. -/
noncomputable def eshelbyInteriorConfocalPotential (a x : Fin 3 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∫ s in Ioi (0 : ℝ),
    eshelbyConfocalWeight a s * (1 - ∑ i, x i ^ 2 / (a i ^ 2 + s))

private theorem eshelby_confocal_weight_integrable (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    IntegrableOn (eshelbyConfocalWeight a) (Ioi (0 : ℝ)) := by
  let m := min (a 0 ^ 2) (min (a 1 ^ 2) (a 2 ^ 2))
  have hm : 0 < m :=
    lt_min (sq_pos_of_pos (ha 0)) (lt_min (sq_pos_of_pos (ha 1)) (sq_pos_of_pos (ha 2)))
  have hmLe (i : Fin 3) : m ≤ a i ^ 2 := by
    fin_cases i
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hb : IntegrableOn (fun s : ℝ => (s + m) ^ (-(3 / 2 : ℝ))) (Ioi (0 : ℝ)) :=
    integrableOn_add_rpow_Ioi_of_lt (by norm_num) (neg_lt_zero.mpr hm)
  have hMeas : Measurable (eshelbyConfocalWeight a) := by
    have he : eshelbyConfocalWeight a = fun s =>
        (a 0 * (a 0 ^ 2 + s) ^ (-(1 / 2 : ℝ))) *
          (a 1 * (a 1 ^ 2 + s) ^ (-(1 / 2 : ℝ))) *
          (a 2 * (a 2 ^ 2 + s) ^ (-(1 / 2 : ℝ))) := by
      funext s
      simp [eshelbyConfocalWeight, Fin.prod_univ_three]
    rw [he]
    fun_prop
  refine (hb.const_mul (∏ i, a i)).mono' hMeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with s hs
  have hs0 : 0 < s := hs
  have hsm : 0 < s + m := add_pos hs0 hm
  have hPos (i : Fin 3) : 0 ≤ a i * (a i ^ 2 + s) ^ (-(1 / 2 : ℝ)) :=
    mul_nonneg (ha i).le (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hs0.le) _)
  unfold eshelbyConfocalWeight
  rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => hPos i)]
  calc
    _ ≤ ∏ i, a i * (s + m) ^ (-(1 / 2 : ℝ)) := by
      apply Finset.prod_le_prod₀ (fun i _ => hPos i)
      intro i _
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hsm (by linarith [hmLe i]) (by norm_num)) (ha i).le
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← Real.rpow_mul_natCast hsm.le]
      norm_num

/-- The interior confocal integrand is absolutely integrable, and the
integral is a quadratic polynomial with the EA-69 coefficients. -/
theorem eshelby_interior_confocal_quadratic (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Fin 3 → ℝ) :
    IntegrableOn
      (fun s => eshelbyConfocalWeight a s * (1 - ∑ i, x i ^ 2 / (a i ^ 2 + s)))
      (Ioi (0 : ℝ)) ∧
    eshelbyInteriorConfocalPotential a x =
      (1 / 4 : ℝ) * (∫ s in Ioi (0 : ℝ), eshelbyConfocalWeight a s) -
        (1 / 2 : ℝ) * ∑ i, eshelbyEllipsoidShape a i * x i ^ 2 := by
  let K (i : Fin 3) (s : ℝ) := eshelbyConfocalKernel a i s * x i ^ 2
  have hK (i : Fin 3) : IntegrableOn (K i) (Ioi (0 : ℝ)) :=
    (eshelby_confocal_kernel_integrable a ha i).mul_const _
  have hWeight := eshelby_confocal_weight_integrable a ha
  have hSum : IntegrableOn (fun s => ∑ i, K i s) (Ioi (0 : ℝ)) :=
    integrable_finsetSum' Finset.univ (fun i _ => hK i)
  have hSplit : EqOn
      (fun s => eshelbyConfocalWeight a s * (1 - ∑ i, x i ^ 2 / (a i ^ 2 + s)))
      (fun s => eshelbyConfocalWeight a s - 2 * ∑ i, K i s) (Ioi (0 : ℝ)) := by
    intro s hs
    change eshelbyConfocalWeight a s * (1 - ∑ i, x i ^ 2 / (a i ^ 2 + s)) =
      eshelbyConfocalWeight a s - 2 * ∑ i, K i s
    rw [mul_sub, mul_one, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hPos : 0 < a i ^ 2 + s := add_pos_of_nonneg_of_pos (sq_nonneg _) hs
    unfold K eshelbyConfocalKernel
    field_simp [hPos.ne']
  have hTwo : IntegrableOn (fun s => 2 * ∑ i, K i s) (Ioi (0 : ℝ)) := hSum.const_mul 2
  refine ⟨(integrableOn_congr_fun hSplit measurableSet_Ioi).mpr (hWeight.sub hTwo), ?_⟩
  unfold eshelbyInteriorConfocalPotential
  rw [setIntegral_congr_fun measurableSet_Ioi hSplit, integral_sub hWeight hTwo,
    integral_const_mul, integral_finsetSum Finset.univ (fun i _ => hK i)]
  simp only [K, integral_mul_const, eshelbyEllipsoidShape]
  ring

/-- The actual iterated Fréchet derivative of the interior expression
is the negative diagonal form of the normalized shape factors. -/
theorem eshelby_interior_confocal_hessian (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x v w : Fin 3 → ℝ) :
    fderiv ℝ (fderiv ℝ (eshelbyInteriorConfocalPotential a)) x v w =
      -∑ i, eshelbyEllipsoidShape a i * v i * w i := by
  let P (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L := eshelbyEllipsoidShape a
  let G : (Fin 3 → ℝ) →L[ℝ] ((Fin 3 → ℝ) →L[ℝ] ℝ) :=
    -∑ i, (P i).smulRight (L i • P i)
  have hTerm (i : Fin 3) (y : Fin 3 → ℝ) :
      HasFDerivAt (fun z : Fin 3 → ℝ => L i / 2 * z i ^ 2)
        ((L i * y i) • P i) y := by
    have hPi : HasFDerivAt (fun z : Fin 3 → ℝ => z i) (P i) y := (P i).hasFDerivAt
    refine ((hPi.pow 2).const_mul (L i / 2)).congr_fderiv ?_
    ext z
    simp [P, smul_eq_mul]
    ring
  have hFirst (y : Fin 3 → ℝ) : fderiv ℝ (eshelbyInteriorConfocalPotential a) y = G y := by
    have hEq : eshelbyInteriorConfocalPotential a = fun z =>
        (1 / 4 : ℝ) * (∫ s in Ioi (0 : ℝ), eshelbyConfocalWeight a s) -
          ∑ i, L i / 2 * z i ^ 2 := by
      funext z
      rw [(eshelby_interior_confocal_quadratic a ha z).2, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [L]
      ring
    have hDer := (hasFDerivAt_const ((1 / 4 : ℝ) * (∫ s in Ioi (0 : ℝ),
      eshelbyConfocalWeight a s)) y).sub
      (HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hTerm i y))
    have hD := hDer.fderiv
    change fderiv ℝ (fun z => (1 / 4 : ℝ) * (∫ s in Ioi (0 : ℝ), eshelbyConfocalWeight a s) -
      ∑ i, L i / 2 * z i ^ 2) y = _ at hD
    rw [hEq, hD]
    ext z
    simp [G, P, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm, mul_left_comm]
  rw [show fderiv ℝ (eshelbyInteriorConfocalPotential a) = G from funext hFirst,
    (G.hasFDerivAt (x := x)).fderiv]
  simp [G, P, L, ContinuousLinearMap.smulRight_apply, smul_eq_mul, mul_comm, mul_left_comm]

/-- The Cartesian Hessian trace of the normalized expression is minus one. -/
theorem eshelby_interior_confocal_hessian_trace (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (eshelbyInteriorConfocalPotential a)) x
      (Pi.single i 1) (Pi.single i 1)) = -1 := by
  simp_rw [eshelby_interior_confocal_hessian a ha]
  have hDiag (i : Fin 3) :
      (∑ j, eshelbyEllipsoidShape a j * (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j *
        (Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) = eshelbyEllipsoidShape a i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  simp_rw [hDiag]
  rw [Finset.sum_neg_distrib, eshelby_ellipsoid_shape_sum a ha]

end Coelestis.Elasticity
