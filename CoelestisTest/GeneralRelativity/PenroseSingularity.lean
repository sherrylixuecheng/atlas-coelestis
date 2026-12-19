import Coelestis.GeneralRelativity.PenroseSingularity

/-!
# GR-13 · Interface checks

The two test normals, parameterized by `Bool`, have finite affine endpoint `1`.
Their endpoint paths run along the positive and negative halves of the future boundary
in an abstract product model, with spatial coordinate `±t/(1-t)`. The model witnesses
all hypotheses of the causal-geometric interface.
-/

namespace Coelestis.GeneralRelativity

open Set

private noncomputable def testExpansion (t : ℝ) := -(1 - t)⁻¹

private noncomputable def testExpansionDeriv (t : ℝ) := -((1 - t)^2)⁻¹

private theorem test_expansion_deriv {t : ℝ} (ht : t < 1) :
    HasDerivAt testExpansion (testExpansionDeriv t) t := by
  have hSub : HasDerivAt (fun u : ℝ => 1 - u) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  unfold testExpansion testExpansionDeriv
  simpa only [neg_neg, one_div] using
    (hSub.fun_inv (sub_ne_zero.mpr ht.ne.symm)).fun_neg

private theorem test_expansion_inequality (t : ℝ) :
    testExpansionDeriv t ≤ -(testExpansion t)^2 / 2 := by
  simp only [testExpansionDeriv, testExpansion, even_two.neg_pow, ← inv_pow, neg_div]
  have hNonneg : 0 ≤ ((1 - t)^2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
  simp only [← inv_pow] at hNonneg
  linarith

/-- With screen dimension one and initial expansion `-1`, the equality profile is
regular before affine parameter one, and the formal estimate attains that endpoint. -/
example : (1 : ℝ) ≤ 1 / 1 := by
  apply penrose_affine_bound (θ := testExpansion) (dθ := testExpansionDeriv)
    (by norm_num) (by norm_num) (by norm_num [testExpansion])
  · intro t ht
    exact test_expansion_deriv ht.2
  · intro t _
    simp [testExpansionDeriv, testExpansion, even_two.neg_pow, ← inv_pow]

private noncomputable def testSign (v : Bool) : ℝ := if v then 1 else -1

private noncomputable def testEndpoint (p : Bool × ℝ) : ℝ × ℝ :=
  (testSign p.1 * p.2 / (1 - p.2), 0)

private theorem test_endpoint_continuous :
    ContinuousOn testEndpoint {p | 0 ≤ p.2 ∧ (p.2 : WithTop ℝ) < 1} := by
  have hSign : Continuous testSign := continuous_of_discreteTopology
  refine (((hSign.comp continuous_fst).mul continuous_snd).continuousOn.div
    (continuous_const.sub continuous_snd).continuousOn ?_).prodMk continuous_const.continuousOn
  intro p hp
  have ht : p.2 < 1 := WithTop.coe_lt_coe.mp hp.2
  exact sub_ne_zero.mpr ht.ne.symm

private theorem test_generator (x : ℝ × ℝ) (hx : x ∈ {p : ℝ × ℝ | 0 ≤ p.2} \ {p | 0 < p.2}) :
    ∃ (v : Bool) (t : ℝ), 0 ≤ t ∧ (t : WithTop ℝ) < 1 ∧ testEndpoint (v, t) = x ∧
      ∃ θ dθ : ℝ → ℝ, θ 0 = -1 ∧
        (∀ u ∈ Ico 0 t, HasDerivAt θ (dθ u) u) ∧
        (∀ u ∈ Ico 0 t, dθ u ≤ -(θ u)^2 / 2) := by
  let z := |x.1|
  let t := z / (1 + z)
  have hz : 0 ≤ z := abs_nonneg _
  have hDen : 0 < 1 + z := by linarith
  have ht : t < 1 := (div_lt_iff₀ hDen).mpr (by linarith)
  have htNonneg : 0 ≤ t := div_nonneg hz hDen.le
  have hxTime : x.2 = 0 := le_antisymm (le_of_not_gt hx.2) hx.1
  let v : Bool := decide (0 ≤ x.1)
  have hSign : testSign v * z = x.1 := by
    by_cases h : 0 ≤ x.1
    · simp [v, testSign, z, abs_of_nonneg h, h]
    · simp [v, testSign, z, abs_of_neg (lt_of_not_ge h), h]
  have hQuot : t / (1 - t) = z := by
    apply (div_eq_iff (sub_ne_zero.mpr ht.ne.symm)).mpr
    dsimp [t]
    field_simp
    ring
  have hEndpoint : testEndpoint (v, t) = x := by
    ext
    · change testSign v * t / (1 - t) = x.1
      rw [mul_div_assoc, hQuot, hSign]
    · exact hxTime.symm
  refine ⟨v, t, htNonneg, WithTop.coe_lt_coe.mpr ht, hEndpoint,
    testExpansion, testExpansionDeriv, by norm_num [testExpansion], ?_, ?_⟩
  · intro u hu
    exact test_expansion_deriv (hu.2.trans ht)
  · intro u _
    exact test_expansion_inequality u

/-- All hypotheses of the conditional incompleteness theorem hold in the product model. -/
example : ∃ v : Bool, 0 < ((fun _ : Bool => 1) v : WithTop ℝ) ∧
    ((fun _ : Bool => 1) v : WithTop ℝ) < ⊤ := by
  refine penrose_null_incomplete (N := Bool) (J := {p : ℝ × ℝ | 0 ≤ p.2})
    (I := {p : ℝ × ℝ | 0 < p.2}) (Homeomorph.refl (ℝ × ℝ))
    NoncompactSpace.noncompact_univ
    (isClosed_le continuous_const continuous_snd) (isOpen_lt continuous_const continuous_snd)
    (fun x hx => show 0 ≤ x.2 from le_of_lt hx) ⟨(0, 0), by simp⟩ ?_ ?_ testEndpoint (fun _ => 1)
    (fun _ => by norm_num) test_endpoint_continuous (m := 2) (by norm_num)
    (fun _ => -1) continuous_const (fun _ => by norm_num) test_generator
  · intro h
    have hZero : ((0, 0) : ℝ × ℝ) ∈ {p : ℝ × ℝ | 0 < p.2} := by rw [h]; trivial
    exact (lt_irrefl (0 : ℝ)) hZero
  · intro _ _ _ hab ha
    exact lt_of_le_of_lt ha hab

end Coelestis.GeneralRelativity
