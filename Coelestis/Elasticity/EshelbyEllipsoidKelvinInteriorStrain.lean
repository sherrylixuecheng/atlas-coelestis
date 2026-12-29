import Coelestis.Elasticity.EshelbyKelvinVolumeKernel
import Coelestis.Elasticity.EshelbyEllipsoidBiPotentialQuartic

/-!
# EA-14 · Uniform interior strain of the Kelvin scalar-potential field

For a constant eigenstrain in the equal-modulus isotropic ellipsoid,
the differentiated Newtonian and radius volume potentials define the
scalar-potential form of the Kelvin displacement. In the open interior,
the Newtonian volume potential is quadratic and the radius volume
potential is quartic. Contracting the derivatives with the isotropic
eigenstress gives a displacement of degree at most one, and its
symmetrized coordinate gradient is constant. The proof uses the actual
volume potentials of the closed ellipsoid. The pointwise Kelvin
splitting is from Thomson, DOI 10.1017/CBO9780511996009.038. The
inclusion context is Eshelby (1957), DOI 10.1098/rspa.1957.0133.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter LiebThirring MeasureTheory MvPolynomial Set WithLp
open scoped Topology

namespace Coelestis.Elasticity

/-- The scalar-potential form of the Kelvin displacement, using the actual ellipsoid volume potentials. -/
noncomputable def eshelbyEllipsoidKelvinPotentialDisplacement (a : Fin 3 → ℝ) (lam μ : ℝ)
    (E : Fin 3 → Fin 3 → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let Φ := fun y : Fin 3 → ℝ => eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 y)
  let Ψ := fun y : Fin 3 → ℝ => eshelbyEllipsoidBiPotential a (toLp 2 y)
  let K := fun j : Fin 3 => fun y : Fin 3 → ℝ =>
    μ⁻¹ * ((Pi.single j (1 : ℝ) : Fin 3 → ℝ) i) * Φ y +
      ((lam + μ) / (μ * (lam + 2 * μ))) * kelvinPartial (kelvinPartial Ψ i) j y
  let W := fun j k : Fin 3 => eshelbyIsotropicEigenstress lam μ E j k
  0 - ∑ j : Fin 3, ∑ k : Fin 3, W j k * kelvinPartial (K j) k x

private abbrev Cartesian := Fin 3 → ℝ
private abbrev Poly := MvPolynomial (Fin 3) ℝ

private theorem kelvin_polynomial_derivative_degree (p : Poly) (i : Fin 3) (n : ℕ)
    (hp : p.totalDegree ≤ n + 1) : (pderiv i p).totalDegree ≤ n := by
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro d hd
  have hnz : (pderiv i p).coeff d ≠ 0 := mem_support_iff.mp hd
  have hm : d + Finsupp.single i 1 ∈ p.support := by
    apply mem_support_iff.mpr
    intro h
    exact hnz (by rw [coeff_pderiv, h, zero_mul])
  have hdeg := (le_totalDegree hm).trans hp
  have hSum : (d + Finsupp.single i 1).sum (fun _ e => e) = d.sum (fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index']
    · simp
    · intro _
      rfl
    · intros
      rfl
  rw [hSum] at hdeg
  omega

private theorem kelvin_polynomial_line_derivative (x : Cartesian) (i : Fin 3) (p : Poly) :
    kelvinPartial (fun y => eval y p) i x = eval x (pderiv i p) := by
  let y := kelvinTranslate x i
  have hY₀ : y 0 = x := by funext j; simp [y, kelvinTranslate]
  have hY (j : Fin 3) : HasDerivAt (fun t : ℝ => y t j) ((Pi.single i (1 : ℝ) : Cartesian) j) 0 := by
    simpa [y, kelvinTranslate, Pi.single_apply] using
      (((hasDerivAt_id (0 : ℝ)).mul_const (if j = i then (1 : ℝ) else 0)).const_add (x j))
  have hP : HasDerivAt (fun t => eval (y t) p) (eval (y 0) (pderiv i p)) 0 := by
    induction p using MvPolynomial.induction_on with
    | C r => simpa only [eval_C, pderiv_C, map_zero] using hasDerivAt_const (0 : ℝ) r
    | add p q hp hq =>
      have hA : HasDerivAt (fun t : ℝ => eval (y t) p + eval (y t) q)
          (eval (y 0) (pderiv i p) + eval (y 0) (pderiv i q)) 0 := hp.add hq
      simpa only [map_add] using hA
    | mul_X p j hp =>
      have hh : HasDerivAt (fun t : ℝ => eval (y t) p * y t j)
          (eval (y 0) (pderiv i p) * y 0 j + eval (y 0) p * ((Pi.single i (1 : ℝ) : Cartesian) j)) 0 :=
        hp.mul (hY j)
      by_cases hj : j = i
      · subst j
        simpa only [map_mul, eval_X, pderiv_mul, pderiv_X_self, map_add, map_one, Pi.single_eq_same,
          mul_one, one_mul, mul_comm, add_comm] using hh
      · simpa only [map_mul, eval_X, pderiv_mul, pderiv_X_of_ne hj, map_add, map_zero, Pi.single_eq_of_ne hj,
          mul_zero, zero_mul, zero_add, add_zero, mul_comm] using hh
  exact hP.deriv.trans (congrArg (fun z => eval z (pderiv i p)) hY₀)

private theorem kelvin_partial_eqOn_of_open {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {f g : Cartesian → ℝ} (h : EqOn f g Ω) (i : Fin 3) :
    EqOn (kelvinPartial f i) (kelvinPartial g i) Ω := by
  intro x hx
  have hY : Continuous (kelvinTranslate x i) := by
    apply continuous_pi
    intro j
    change Continuous (fun t : ℝ => x j + t * if j = i then 1 else 0)
    fun_prop
  have hY₀ : kelvinTranslate x i 0 = x := by funext j; simp [kelvinTranslate]
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, kelvinTranslate x i t ∈ Ω :=
    hY.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hY₀.symm ▸ hx))
  have hEq : (fun t => f (kelvinTranslate x i t)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t => g (kelvinTranslate x i t)) := hNear.mono fun _ ht => h ht
  exact hEq.deriv_eq

private theorem kelvin_polynomial_partial_eqOn {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    {f : Cartesian → ℝ} {p : Poly} (hf : EqOn f (fun x => eval x p) Ω) (i : Fin 3) :
    EqOn (kelvinPartial f i) (fun x => eval x (pderiv i p)) Ω := by
  intro x hx
  exact (kelvin_partial_eqOn_of_open hΩ hf i hx).trans (kelvin_polynomial_line_derivative x i p)

private theorem ellipsoid_newtonian_interior_polynomial (a : Cartesian) (ha : ∀ i, 0 < a i) :
    ∃ p : Poly, p.totalDegree ≤ 2 ∧
      EqOn (fun x => eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 x))
        (fun x => eval x p) {x | eshelbyConfocalLevel a x 0 < 1} := by
  let center := (1 / 4 : ℝ) * ∫ s in Ioi (0 : ℝ), eshelbyConfocalWeight a s
  let P : Poly := C center - C (1 / 2 : ℝ) * ∑ i : Fin 3, C (eshelbyEllipsoidShape a i) * X i ^ 2
  refine ⟨P, ?_, ?_⟩
  · have hSum : (∑ i : Fin 3, C (eshelbyEllipsoidShape a i) * (X i : Poly) ^ 2).totalDegree ≤ 2 := by
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X_pow, zero_add, le_rfl])
    have hNeg : (-C (1 / 2 : ℝ) : Poly).totalDegree = 0 := by
      rw [← map_neg, totalDegree_C]
    unfold P
    rw [sub_eq_add_neg, ← neg_mul]
    refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_mul _ _).trans ?_))
    rwa [hNeg, zero_add]
  · intro x hx
    have hCut : eshelbyExteriorConfocalParameter a x = 0 :=
      (eshelby_confocal_parameter_continuousAt_of_level_le_one a x ha hx.le).1
    have hVol := eshelby_ellipsoid_confocal_eq_newtonian_volume a ha (toLp 2 x)
    change eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 x) = _
    rw [show eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 x) =
        eshelbyEllipsoidConfocalPotential a x by
      rw [hVol]
      simp only [eshelbyEllipsoidDensityPotential, one_mul]]
    unfold eshelbyEllipsoidConfocalPotential
    rw [hCut]
    have hQuadratic := (eshelby_interior_confocal_quadratic a ha x).2
    change (1 / 4 : ℝ) * (∫ s in Ioi (0 : ℝ),
      eshelbyConfocalWeight a s * (1 - eshelbyConfocalLevel a x s)) = eval x P
    calc
      _ = eshelbyInteriorConfocalPotential a x := rfl
      _ = center - (1 / 2 : ℝ) * ∑ i, eshelbyEllipsoidShape a i * x i ^ 2 := hQuadratic
      _ = _ := by simp only [P, map_sub, map_mul, map_sum, map_pow, eval_C, eval_X]

set_option maxHeartbeats 750000 in
/-- The strain of the scalar-potential Kelvin field is one constant symmetric tensor throughout the open ellipsoid. -/
theorem eshelby_ellipsoid_kelvin_potential_uniform_strain (a : Fin 3 → ℝ) (ha : ∀ i, 0 < a i)
    (lam μ : ℝ) (E : Fin 3 → Fin 3 → ℝ) :
    ∃ S : Fin 3 → Fin 3 → ℝ, (∀ i j, S i j = S j i) ∧
      ∀ (x : Fin 3 → ℝ), eshelbyConfocalLevel a x 0 < 1 → ∀ i j,
        (kelvinPartial (fun y => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E y i) j x +
          kelvinPartial (fun y => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E y j) i x) / 2 =
          S i j := by
  let Ω : Set Cartesian := {x | eshelbyConfocalLevel a x 0 < 1}
  let Φ := fun y : Cartesian => eshelbyEllipsoidDensityPotential a (fun _ => 1) (toLp 2 y)
  let Ψ := fun y : Cartesian => eshelbyEllipsoidBiPotential a (toLp 2 y)
  let K (i j : Fin 3) (y : Cartesian) :=
    μ⁻¹ * ((Pi.single j (1 : ℝ) : Cartesian) i) * Φ y +
      ((lam + μ) / (μ * (lam + 2 * μ))) * kelvinPartial (kelvinPartial Ψ i) j y
  let W := fun j k : Fin 3 => eshelbyIsotropicEigenstress lam μ E j k
  have hΩ : IsOpen Ω := by
    unfold Ω
    apply isOpen_lt _ continuous_const
    unfold eshelbyConfocalLevel
    simp only [Fin.sum_univ_three]
    fun_prop
  obtain ⟨P, hP, hΦ⟩ := ellipsoid_newtonian_interior_polynomial a ha
  obtain ⟨Q, hQ, hQEq⟩ := eshelby_ellipsoid_bipotential_interior_quartic a ha
  have hΨ : EqOn Ψ (fun x => eval x Q) Ω := by
    intro x hx
    change eshelbyConfocalLevel a x 0 < 1 at hx
    exact hQEq (toLp 2 x) hx
  let V (i j : Fin 3) : Poly :=
    C (μ⁻¹ * ((Pi.single j (1 : ℝ) : Cartesian) i)) * P +
      C ((lam + μ) / (μ * (lam + 2 * μ))) * pderiv j (pderiv i Q)
  have hVdeg (i j : Fin 3) : (V i j).totalDegree ≤ 2 := by
    have h2 := kelvin_polynomial_derivative_degree (pderiv i Q) j 2
      (kelvin_polynomial_derivative_degree Q i 3 hQ)
    unfold V
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_mul _ _).trans ?_)
      ((totalDegree_mul _ _).trans ?_))
    · simpa only [totalDegree_C, zero_add] using hP
    · simpa only [totalDegree_C, zero_add] using h2
  have hVEq (i j : Fin 3) : EqOn (K i j) (fun y => eval y (V i j)) Ω := by
    intro x hx
    have hDD := kelvin_polynomial_partial_eqOn hΩ (kelvin_polynomial_partial_eqOn hΩ hΨ i) j hx
    unfold K V
    simp only [map_add, map_mul, eval_C]
    rw [hDD, show Φ x = eval x P from hΦ hx]
  let D (i : Fin 3) : Poly := 0 - ∑ j : Fin 3, ∑ k : Fin 3, C (W j k) * pderiv k (V i j)
  have hDdeg (i : Fin 3) : (D i).totalDegree ≤ 1 := by
    have hSum : (∑ j : Fin 3, ∑ k : Fin 3, C (W j k) * pderiv k (V i j)).totalDegree ≤ 1 := by
      apply totalDegree_finsetSum_le
      intro j _
      apply totalDegree_finsetSum_le
      intro k _
      refine (totalDegree_mul _ _).trans ?_
      simpa only [totalDegree_C, zero_add] using kelvin_polynomial_derivative_degree (V i j) k 1 (hVdeg i j)
    simpa only [D, zero_sub, totalDegree_neg] using hSum
  have hDEq (i : Fin 3) : EqOn (fun x => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E x i)
      (fun x => eval x (D i)) Ω := by
    intro x hx
    change 0 - (∑ j : Fin 3, ∑ k : Fin 3, W j k * kelvinPartial (K i j) k x) = _
    unfold D
    simp only [map_sub, map_zero, map_sum, map_mul, eval_C]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    exact congrArg (W j k * ·) (kelvin_polynomial_partial_eqOn hΩ (hVEq i j) k hx)
  let G (i j : Fin 3) := (pderiv j (D i)).coeff 0
  have hGrad (i j : Fin 3) : EqOn
      (kelvinPartial (fun x => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E x i) j)
      (fun _ => G i j) Ω := by
    intro x hx
    have hZero : (pderiv j (D i)).totalDegree = 0 :=
      Nat.eq_zero_of_le_zero (kelvin_polynomial_derivative_degree (D i) j 0 (hDdeg i))
    have hConst := totalDegree_eq_zero_iff_eq_C.mp hZero
    rw [kelvin_polynomial_partial_eqOn hΩ (hDEq i) j hx]
    change eval x (pderiv j (D i)) = G i j
    rw [hConst, eval_C]
  refine ⟨fun i j => (G i j + G j i) / 2, ?_, ?_⟩
  · intro i j
    change (G i j + G j i) / 2 = (G j i + G i j) / 2
    rw [add_comm]
  intro x hx i j
  have h₁ : kelvinPartial (fun y => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E y i) j x =
      G i j := hGrad i j hx
  have h₂ : kelvinPartial (fun y => eshelbyEllipsoidKelvinPotentialDisplacement a lam μ E y j) i x =
      G j i := hGrad j i hx
  rw [h₁, h₂]

end Coelestis.Elasticity
