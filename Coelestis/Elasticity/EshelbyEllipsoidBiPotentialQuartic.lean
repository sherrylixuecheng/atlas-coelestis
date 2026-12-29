import Coelestis.Elasticity.EshelbyEllipsoidInteriorBiPotential
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# EA-14 · Quartic polynomial for the ellipsoid's interior radius potential

For positive semiaxes, the actual radius volume potential agrees throughout
the open ellipsoid with a single coordinate polynomial of total degree at
most four. The coefficients are formed from the fixed-cutoff confocal
moments. The weighted polynomial degrees are two, four and six, and the
directional derivatives in the radius expression act as polynomial
partial derivatives. See Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open LiebThirring MvPolynomial WithLp

namespace Coelestis.Elasticity

private abbrev Poly := MvPolynomial (Fin 3) ℝ

private noncomputable def weightedConfocalMvPolynomial (a : Fin 3 → ℝ) (m : ℕ) : Poly :=
  C ((4 * ((m : ℝ) + 1))⁻¹) * ∑ k ∈ Finset.range (m + 2),
    C (((m + 1).choose k : ℝ) * (-1 : ℝ) ^ k) *
      ∑ j : Fin k → Fin 3, (∏ i, (X (j i) : Poly) ^ 2) * C (eshelbyWeightedConfocalMoment a j 0)

private theorem weightedConfocalMvPolynomial_eval (a x : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) (m : ℕ) :
    eval x (weightedConfocalMvPolynomial a m) = eshelbyFixedWeightedConfocalPotential a x m 0 := by
  rw [(eshelby_fixed_weighted_confocal_polynomial a x ha m 0 le_rfl).2]
  simp only [weightedConfocalMvPolynomial, map_mul, map_sum, map_prod, eval_C, eval_X, map_pow]

private theorem weightedConfocalMvPolynomial_degree (a : Fin 3 → ℝ) (m : ℕ) :
    (weightedConfocalMvPolynomial a m).totalDegree ≤ 2 * (m + 1) := by
  unfold weightedConfocalMvPolynomial
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro k hk
  have hk' := Finset.mem_range.mp hk
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, add_zero]
  refine (totalDegree_finsetProd _ _).trans ?_
  have hPow (i : Fin k) : ((X (j i) : Poly) ^ 2).totalDegree = 2 := totalDegree_X_pow _ _
  simp_rw [hPow]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact (Nat.mul_le_mul_right 2 (show k ≤ m + 1 by omega)).trans (Nat.mul_comm _ _).le

private theorem ellipsoid_pderiv_degree (p : Poly) (i : Fin 3) (n : ℕ) (hn : p.totalDegree ≤ n + 1) :
    (pderiv i p).totalDegree ≤ n := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro d hd
  have hd' : (pderiv i p).coeff d ≠ 0 := mem_support_iff.mp hd
  have hp : d + Finsupp.single i 1 ∈ p.support := by
    apply mem_support_iff.mpr
    intro h
    exact hd' (by rw [coeff_pderiv, h, zero_mul])
  have hg := (le_totalDegree hp).trans hn
  have hSum : (d + Finsupp.single i 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index']
    · simp
    · intro _
      rfl
    · intros
      rfl
  rw [hSum] at hg
  omega

private theorem ellipsoid_eval_on_coordinate_line (x : Position) (i : Fin 3) (p : Poly) (t₀ : ℝ) :
    let b : Position := toLp 2 (Pi.single i (1 : ℝ))
    HasDerivAt (fun t : ℝ => eval (ofLp (x + t • b)) p)
      (eval (ofLp (x + t₀ • b)) (pderiv i p)) t₀ := by
  let b : Position := toLp 2 (Pi.single i (1 : ℝ))
  let y (t : ℝ) := ofLp (x + t • b)
  change HasDerivAt (fun t => eval (y t) p) (eval (y t₀) (pderiv i p)) t₀
  have hY (j : Fin 3) : HasDerivAt (fun t : ℝ => y t j) ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j) t₀ := by
    simpa only [y, b, ofLp_add, ofLp_smul, ofLp_toLp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, id_eq, one_mul] using
      (((hasDerivAt_id t₀).mul_const ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j)).const_add (ofLp x j))
  induction p using MvPolynomial.induction_on with
  | C r => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const t₀ r
  | add p q hp hq =>
    have hAddition : HasDerivAt (fun t : ℝ => eval (y t) p + eval (y t) q)
        (eval (y t₀) (pderiv i p) + eval (y t₀) (pderiv i q)) t₀ := hp.add hq
    simpa only [map_add] using hAddition
  | mul_X p j hp =>
    have hDerivative : HasDerivAt (fun t : ℝ => eval (y t) p * y t j)
        (eval (y t₀) (pderiv i p) * y t₀ j + eval (y t₀) p * ((Pi.single i (1 : ℝ) : Fin 3 → ℝ) j)) t₀ :=
      hp.mul (hY j)
    by_cases hj : j = i
    · subst j
      simpa only [map_mul, eval_X, pderiv_mul, pderiv_X_self, map_add, map_one, Pi.single_eq_same,
        mul_one, one_mul, mul_comm, add_comm] using hDerivative
    · simpa only [map_mul, eval_X, pderiv_mul, pderiv_X_of_ne hj, map_add, map_zero, Pi.single_eq_of_ne hj,
        mul_zero, zero_mul, zero_add, add_zero, mul_comm] using hDerivative

set_option maxHeartbeats 650000 in
/-- A single quartic polynomial gives the actual radius potential over the open ellipsoid. -/
theorem eshelby_ellipsoid_bipotential_interior_quartic (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i) :
    ∃ p : MvPolynomial (Fin 3) ℝ, p.totalDegree ≤ 4 ∧
      ∀ x : Position, eshelbyConfocalLevel a (ofLp x) 0 < 1 →
        eshelbyEllipsoidBiPotential a x = eval (ofLp x) p := by
  let Q := weightedConfocalMvPolynomial a
  let N : Poly := ∑ i : Fin 3, (X i : Poly) ^ 2
  let J (i : Fin 3) : Poly :=
    C (a i ^ 2) * X i * pderiv i (Q 1) +
      C (a i ^ 4 / 8) * pderiv i (pderiv i (Q 2)) + C (a i ^ 2 / 2) * Q 1
  refine ⟨C (-(1 / 2 : ℝ)) * (N * Q 0 + ∑ i : Fin 3, J i), ?_, ?_⟩
  · have hN : N.totalDegree ≤ 2 :=
      totalDegree_finsetSum_le fun i _ => (totalDegree_X_pow i 2).le
    have hQ₀ : (Q 0).totalDegree ≤ 2 := weightedConfocalMvPolynomial_degree a 0
    have hQ₁ : (Q 1).totalDegree ≤ 4 := weightedConfocalMvPolynomial_degree a 1
    have hQ₂ : (Q 2).totalDegree ≤ 6 := weightedConfocalMvPolynomial_degree a 2
    have hJ (i : Fin 3) : (J i).totalDegree ≤ 4 := by
      have h1 := ellipsoid_pderiv_degree (Q 1) i 3 hQ₁
      have h2 := ellipsoid_pderiv_degree (pderiv i (Q 2)) i 4 (ellipsoid_pderiv_degree (Q 2) i 5 hQ₂)
      have hA : (C (a i ^ 2) * X i * pderiv i (Q 1)).totalDegree ≤ 4 := by
        have hAX := totalDegree_mul (C (a i ^ 2)) (X i)
        have h := totalDegree_mul (C (a i ^ 2) * X i) (pderiv i (Q 1))
        simp only [totalDegree_C, totalDegree_X, zero_add] at hAX
        omega
      have hB : (C (a i ^ 4 / 8) * pderiv i (pderiv i (Q 2))).totalDegree ≤ 4 := by
        exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using h2)
      have hC : (C (a i ^ 2 / 2) * Q 1).totalDegree ≤ 4 := by
        exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hQ₁)
      exact (totalDegree_add _ _).trans
        (max_le ((totalDegree_add _ _).trans (max_le hA hB)) hC)
    have hNQ : (N * Q 0).totalDegree ≤ 4 :=
      (totalDegree_mul _ _).trans (by omega)
    have hSum : (∑ i : Fin 3, J i).totalDegree ≤ 4 := totalDegree_finsetSum_le fun i _ => hJ i
    exact (totalDegree_mul _ _).trans
      (by simpa only [totalDegree_C, zero_add] using (totalDegree_add _ _).trans (max_le hNQ hSum))
  · intro x hx
    let b : Fin 3 → Position := fun i => toLp 2 (Pi.single i (1 : ℝ))
    have hNorm : eval (ofLp x) N = ‖x‖ ^ 2 := by
      unfold N
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖ofLp x i‖)]
      simp only [map_sum, map_pow, eval_X, Real.norm_eq_abs, sq_abs]
    have hFirst (i : Fin 3) : eval (ofLp x) (pderiv i (Q 1)) =
        deriv (fun t : ℝ => eshelbyFixedWeightedConfocalPotential a (ofLp (x + t • b i)) 1 0) 0 := by
      have h := (ellipsoid_eval_on_coordinate_line x i (Q 1) 0).deriv
      simp only [zero_smul, add_zero] at h
      simp_rw [show ∀ y : Fin 3 → ℝ, eval y (Q 1) = eshelbyFixedWeightedConfocalPotential a y 1 0
        from fun y => weightedConfocalMvPolynomial_eval a y ha 1] at h
      exact h.symm
    have hSecond (i : Fin 3) : eval (ofLp x) (pderiv i (pderiv i (Q 2))) =
        deriv (deriv (fun t : ℝ => eshelbyFixedWeightedConfocalPotential a (ofLp (x + t • b i)) 2 0)) 0 := by
      have hD (t : ℝ) : deriv (fun s : ℝ => eval (ofLp (x + s • b i)) (Q 2)) t =
          eval (ofLp (x + t • b i)) (pderiv i (Q 2)) :=
        (ellipsoid_eval_on_coordinate_line x i (Q 2) t).deriv
      have h := (ellipsoid_eval_on_coordinate_line x i (pderiv i (Q 2)) 0).deriv
      simp only [zero_smul, add_zero] at h
      rw [← funext hD] at h
      simp_rw [show ∀ y : Fin 3 → ℝ, eval y (Q 2) = eshelbyFixedWeightedConfocalPotential a y 2 0
        from fun y => weightedConfocalMvPolynomial_eval a y ha 2] at h
      exact h.symm
    rw [eshelby_ellipsoid_bipotential_interior_fixed a ha x hx]
    unfold eshelbyEllipsoidInteriorBiPotential
    have hQ (m : ℕ) : eval (ofLp x) (Q m) = eshelbyFixedWeightedConfocalPotential a (ofLp x) m 0 :=
      weightedConfocalMvPolynomial_eval a (ofLp x) ha m
    simp only [map_mul, map_add, map_sum, eval_C, eval_X, hNorm, J, hFirst, hSecond, hQ]
    rfl

end Coelestis.Elasticity
