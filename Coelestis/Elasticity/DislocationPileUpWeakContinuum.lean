import Coelestis.Elasticity.DislocationPileUpContinuumMoments
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# EA-13 · Bounded continuous tests of the continuum pile-up limit

For the actual strictly ordered reciprocal-force equilibria with n+1
mobile sites, positive A and τ, and normalized positions
2τ(xᵢ−x₀)/(A(n+1)), the empirical average of every bounded continuous
real scalar test tends to its integral against √((4−u)/u)/(2π) on (0,4).

Choose a polynomial approximating the test uniformly on [0,5].
Polynomial-test convergence is already established. The high Catalan
moment bounds control the contribution beyond 5 without assuming a
uniform support bound on the finite dislocation positions.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Polynomial
open scoped Topology

namespace Coelestis.Elasticity

/-- The empirical average of a test over the normalized mobile sites. -/
noncomputable def pileUpEmpiricalTest {n : ℕ} (x : Fin (n + 2) → ℝ)
    (A τ : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∑ i : Fin (n + 1), f (pileUpNormalizedPosition x A τ i)) / ((n : ℝ) + 1)

/-- The test integral against the unit-mass continuum pile-up profile. -/
noncomputable def pileUpContinuumTest (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ u in Ioo (0 : ℝ) 4, f u * pileUpDensity 4 u

private lemma polynomial_approximation_on_five (f : ℝ → ℝ) (hf : Continuous f)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : ℝ[X], ∀ u ∈ Icc (0 : ℝ) 5, |f u - P.eval u| < δ := by
  let K := Icc (0 : ℝ) 5
  let : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let F : C(K, ℝ) := ⟨fun u => f u, hf.comp continuous_subtypeVal⟩
  have hmem : F ∈ closure (polynomialFunctions K : Set C(K, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions_closure_eq_top]
    trivial
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  rw [polynomialFunctions_coe] at hg
  obtain ⟨P, rfl⟩ := hg
  refine ⟨P, fun u hu => ?_⟩
  have hnorm : ‖F - Polynomial.toContinuousMapOnAlgHom K P‖ < δ := by
    simpa only [dist_eq_norm, dist_comm] using hd
  exact ((F - Polynomial.toContinuousMapOnAlgHom K P).norm_coe_le_norm ⟨u, hu⟩).trans_lt hnorm

private noncomputable def polynomialSize (P : ℝ[X]) : ℝ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), |P.coeff k|

private lemma polynomialSize_nonneg (P : ℝ[X]) : 0 ≤ polynomialSize P :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

private lemma polynomial_growth (P : ℝ[X]) (u : ℝ) (hu : 1 ≤ u) :
    |P.eval u| ≤ polynomialSize P * u ^ P.natDegree := by
  rw [eval_eq_sum_range, polynomialSize, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  have hk' : k ≤ P.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (zero_le_one.trans hu) _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hu hk') (abs_nonneg _)

private lemma catalan_four_pow (k : ℕ) : (catalan k : ℝ) ≤ (4 : ℝ) ^ k := by
  have h := succ_mul_catalan_eq_centralBinom k
  rw [Nat.add_mul, one_mul] at h
  have h' : catalan k ≤ k.centralBinom := by omega
  exact_mod_cast h'.trans (Nat.centralBinom_le_four_pow k)

private lemma tail_multiplier (P : ℝ[X]) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 < δ) :
    ∃ r : ℕ, 0 ≤ (M + polynomialSize P) / (5 : ℝ) ^ r ∧
      (M + polynomialSize P) / (5 : ℝ) ^ r * (catalan (P.natDegree + r) : ℝ) < δ := by
  let C := M + polynomialSize P
  have hC : 0 ≤ C := add_nonneg hM (polynomialSize_nonneg P)
  have hgeom : Tendsto (fun r : ℕ => (C * 4 ^ P.natDegree) * ((4 : ℝ) / 5) ^ r)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (4 : ℝ) / 5)
        (by norm_num : (4 : ℝ) / 5 < 1)).const_mul (C * 4 ^ P.natDegree)
  obtain ⟨r, hr⟩ := (hgeom.eventually (Iio_mem_nhds hδ)).exists
  refine ⟨r, by positivity, ?_⟩
  change C / (5 : ℝ) ^ r * (catalan (P.natDegree + r) : ℝ) < δ
  calc
    _ ≤ C / (5 : ℝ) ^ r * 4 ^ (P.natDegree + r) :=
      mul_le_mul_of_nonneg_left (catalan_four_pow _) (by positivity)
    _ = (C * 4 ^ P.natDegree) * ((4 : ℝ) / 5) ^ r := by rw [pow_add, div_pow]; ring
    _ < _ := hr

private lemma test_error_bound (f : ℝ → ℝ) (M δ : ℝ) (hM : 0 ≤ M) (hδ : 0 ≤ δ)
    (hbounded : ∀ u, |f u| ≤ M) (P : ℝ[X])
    (hlocal : ∀ u ∈ Icc (0 : ℝ) 5, |f u - P.eval u| < δ) (r : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    |f u - P.eval u| ≤ δ + (M + polynomialSize P) / (5 : ℝ) ^ r * u ^ (P.natDegree + r) := by
  let C := M + polynomialSize P
  have hC : 0 ≤ C := add_nonneg hM (polynomialSize_nonneg P)
  rcases le_or_gt u 5 with hu₅ | hu₅
  · exact (hlocal u ⟨hu, hu₅⟩).le.trans (le_add_of_nonneg_right (by positivity))
  · have hu₁ : 1 ≤ u := by linarith only [hu₅]
    have hd : 1 ≤ u ^ P.natDegree := one_le_pow₀ hu₁
    have hfar : |f u - P.eval u| ≤ C * u ^ P.natDegree := by
      calc
        _ ≤ |f u| + |P.eval u| := by simpa only [Real.norm_eq_abs] using norm_sub_le (f u) (P.eval u)
        _ ≤ M + polynomialSize P * u ^ P.natDegree :=
          add_le_add (hbounded u) (polynomial_growth P u hu₁)
        _ ≤ _ := by
          change M + polynomialSize P * u ^ P.natDegree ≤ (M + polynomialSize P) * u ^ P.natDegree
          rw [add_mul]
          exact add_le_add (le_mul_of_one_le_right hM hd) le_rfl
    calc
      _ ≤ C * u ^ P.natDegree := hfar
      _ = (C / (5 : ℝ) ^ r * u ^ P.natDegree) * (5 : ℝ) ^ r := by
        field_simp
      _ ≤ (C / (5 : ℝ) ^ r * u ^ P.natDegree) * u ^ r := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hu₅.le r)
        positivity
      _ = C / (5 : ℝ) ^ r * u ^ (P.natDegree + r) := by rw [pow_add, mul_assoc]
      _ ≤ _ := le_add_of_nonneg_left hδ

private lemma normalized_sites_pos {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x) (i : Fin (n + 1)) :
    0 < pileUpNormalizedPosition x A τ i := by
  unfold pileUpNormalizedPosition pileUpScaledPosition
  exact div_pos (mul_pos (by positivity) (sub_pos.mpr (hx (Fin.succ_pos i)))) (by positivity)

private lemma empirical_test_error {n : ℕ} (x : Fin (n + 2) → ℝ) (A τ : ℝ)
    (hA : 0 < A) (hτ : 0 < τ) (hx : StrictMono x)
    (f : ℝ → ℝ) (P : ℝ[X]) (δ H : ℝ) (r : ℕ)
    (hpoint : ∀ u, 0 ≤ u → |f u - P.eval u| ≤ δ + H * u ^ (P.natDegree + r)) :
    |pileUpEmpiricalTest x A τ f - pileUpEmpiricalTest x A τ (fun u => P.eval u)| ≤
      δ + H * pileUpEmpiricalMoment x A τ (P.natDegree + r) := by
  let N := (n : ℝ) + 1
  let z := pileUpNormalizedPosition x A τ
  have hN : 0 < N := by positivity
  change |(∑ i, f (z i)) / N - (∑ i, P.eval (z i)) / N| ≤
      δ + H * ((∑ i, (z i) ^ (P.natDegree + r)) / N)
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hN]
  apply (div_le_iff₀ hN).2
  calc
    _ ≤ ∑ i, |f (z i) - P.eval (z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (δ + H * (z i) ^ (P.natDegree + r)) :=
      Finset.sum_le_sum fun i _ => hpoint _ (normalized_sites_pos x A τ hA hτ hx i).le
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp only [nsmul_eq_mul, Nat.cast_succ]
      change N * δ + H * (∑ i, z i ^ (P.natDegree + r)) = _
      field_simp [hN.ne']

private lemma continuum_mass_integral :
    (∫ u in Ioo (0 : ℝ) 4, pileUpDensity 4 u) = 2 * Real.pi := by
  rw [pileUpDensity_integral 4 (by norm_num)]
  ring

private lemma continuum_weight_integrable :
    IntegrableOn (pileUpDensity 4) (Ioo (0 : ℝ) 4) := by
  by_contra h
  have hz : (∫ u in Ioo (0 : ℝ) 4, pileUpDensity 4 u) = 0 := integral_undef h
  rw [continuum_mass_integral] at hz
  exact (show 0 < 2 * Real.pi by positivity).ne' hz

private lemma cont_weighted_integrable (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ)
    (hm : ∀ u ∈ Ioo (0 : ℝ) 4, |f u| ≤ M) :
    IntegrableOn (fun u => f u * pileUpDensity 4 u) (Ioo (0 : ℝ) 4) := by
  have hr : Measurable (pileUpDensity 4) := by
    unfold pileUpDensity
    fun_prop
  refine (continuum_weight_integrable.const_mul M).mono' (hf.measurable.mul hr).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 4))] with u hu
  have hp : 0 ≤ pileUpDensity 4 u := Real.sqrt_nonneg _
  rw [norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hm u hu) hp

private lemma continuum_test_error (f : ℝ → ℝ) (hf : Continuous f)
    (M : ℝ) (hbounded : ∀ u, |f u| ≤ M) (P : ℝ[X]) (δ : ℝ)
    (hlocal : ∀ u ∈ Icc (0 : ℝ) 5, |f u - P.eval u| < δ) :
    |pileUpContinuumTest f - pileUpContinuumTest (fun u => P.eval u)| ≤ δ := by
  have hIcc (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 4) : u ∈ Icc (0 : ℝ) 5 :=
    ⟨hu.1.le, hu.2.le.trans (by norm_num)⟩
  have hfint := cont_weighted_integrable f hf M (fun u _ => hbounded u)
  have hpcont : Continuous (fun u : ℝ => P.eval u) := P.continuous
  have hpint := cont_weighted_integrable (fun u => P.eval u) hpcont (M + δ) (fun u hu => by
    have h := (hlocal u (hIcc u hu)).le
    calc
      |P.eval u| = |f u - (f u - P.eval u)| := by congr 1; ring
      _ ≤ |f u| + |f u - P.eval u| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (f u) (f u - P.eval u)
      _ ≤ _ := add_le_add (hbounded u) h)
  have hI :
      ‖(∫ u in Ioo (0 : ℝ) 4, (f u - P.eval u) * pileUpDensity 4 u)‖ ≤ δ * (2 * Real.pi) := by
    rw [← continuum_mass_integral, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (continuum_weight_integrable.const_mul δ)
    filter_upwards [ae_restrict_mem (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 4))] with u hu
    have hp : 0 ≤ pileUpDensity 4 u := Real.sqrt_nonneg _
    rw [norm_mul, Real.norm_of_nonneg hp, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hlocal u (hIcc u hu)).le hp
  unfold pileUpContinuumTest
  rw [← mul_sub, ← integral_sub hfint hpint, abs_mul, abs_of_nonneg (by positivity)]
  simp_rw [← sub_mul, ← Real.norm_eq_abs]
  calc
    _ ≤ (1 / (2 * Real.pi)) * (δ * (2 * Real.pi)) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by field_simp [Real.pi_ne_zero]

/-- Every bounded continuous scalar test has the continuum pile-up limit. -/
theorem discretePileUp_bounded_continuous_test_tendsto (x : (n : ℕ) → Fin (n + 2) → ℝ)
    (A τ : ℝ) (hA : 0 < A) (hτ : 0 < τ)
    (hx : ∀ n, StrictMono (x n))
    (hbal : ∀ n (i : Fin (n + 2)), i ≠ 0 → discretePileUpDrive (x n) A τ i = 0)
    (f : ℝ → ℝ) (hf : Continuous f) (M : ℝ) (hbounded : ∀ u : ℝ, |f u| ≤ M) :
    Tendsto (fun n => pileUpEmpiricalTest (x n) A τ f) atTop (𝓝 (pileUpContinuumTest f)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / 5
  have hδ : 0 < δ := by positivity
  have hM : 0 ≤ M := (abs_nonneg (f 0)).trans (hbounded 0)
  obtain ⟨P, hP⟩ := polynomial_approximation_on_five f hf δ hδ
  obtain ⟨r, hH, hr⟩ := tail_multiplier P M δ hM hδ
  let H := (M + polynomialSize P) / (5 : ℝ) ^ r
  have hpoly : Tendsto (fun n => pileUpEmpiricalTest (x n) A τ (fun u => P.eval u)) atTop
      (𝓝 (pileUpContinuumTest (fun u => P.eval u))) :=
    discretePileUp_polynomial_test_tendsto x A τ hA hτ hx hbal P
  have htail :
      Tendsto (fun n => H * pileUpEmpiricalMoment (x n) A τ (P.natDegree + r)) atTop
        (𝓝 (H * (catalan (P.natDegree + r) : ℝ))) :=
    (discretePileUp_moments_tendsto_catalan x A τ hA hτ hx hbal _).const_mul H
  have htail' : ∀ᶠ n in atTop, H * pileUpEmpiricalMoment (x n) A τ (P.natDegree + r) < δ :=
    htail.eventually (Iio_mem_nhds hr)
  have hcont := continuum_test_error f hf M hbounded P δ hP
  filter_upwards [htail', Metric.tendsto_nhds.mp hpoly δ hδ] with n hn hp
  rw [Real.dist_eq] at hp ⊢
  have hfin : |pileUpEmpiricalTest (x n) A τ f -
      pileUpEmpiricalTest (x n) A τ (fun u => P.eval u)| ≤ δ + δ :=
    (empirical_test_error (x n) A τ hA hτ (hx n) f P δ H r
      (test_error_bound f M δ hM hδ.le hbounded P hP r)).trans (add_le_add le_rfl hn.le)
  let u := pileUpEmpiricalTest (x n) A τ f
  let v := pileUpEmpiricalTest (x n) A τ (fun u => P.eval u)
  let a := pileUpContinuumTest f
  let b := pileUpContinuumTest (fun u => P.eval u)
  change |u - a| < ε
  have hsum : |u - a| ≤ |u - v| + |v - b| + |b - a| := by
    rw [show u - a = ((u - v) + (v - b)) + (b - a) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hcont' : |b - a| ≤ δ := by rw [abs_sub_comm]; exact hcont
  have hp' : |v - b| < δ := hp
  have hfin' : |u - v| ≤ δ + δ := hfin
  exact hsum.trans_lt (by dsimp [δ] at *; linarith only [hfin', hp', hcont', hε])

end Coelestis.Elasticity
