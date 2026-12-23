import Coelestis.Nonequilibrium.CramerChernoffProduct

set_option autoImplicit false
namespace Coelestis.Nonequilibrium

open MeasureTheory ProbabilityTheory

/-! Two independent fair coins `X₀, X₁ ∈ {0, 1}` on `Fin 2 → Bool` with the product law.
At threshold `a = 1` and tilt `t = log 3`, `mgf = (1 + 3)/2 = 2`, so the Chernoff bound is
`exp (2 (log 2 - log 3)) = 4/9`, while the exact probability of two heads is `1/4`. -/

private noncomputable def coin : Measure Bool :=
  (2⁻¹ : ENNReal) • (Measure.dirac true + Measure.dirac false)

private instance : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, smul_apply, add_apply, measure_univ, smul_eq_mul,
    one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private def heads (b : Bool) : ℝ := if b then 1 else 0

private def headsAt (i : Fin 2) (ω : Fin 2 → Bool) : ℝ := heads (ω i)

private theorem coin_real_singleton (b : Bool) : coin.real {b} = 1 / 2 := by
  cases b <;> simp [coin, Measure.real, Measure.dirac_apply']

private theorem headsAt_map (i : Fin 2) :
    (Measure.pi fun _ : Fin 2 => coin).map (headsAt i) = coin.map heads := by
  have h := (measurePreserving_eval (fun _ : Fin 2 => coin) i).map_eq
  rw [show headsAt i = heads ∘ Function.eval i from rfl,
    ← Measure.map_map (measurable_of_countable heads) (measurable_pi_apply i), h]

private theorem headsAt_identDistrib (i : Fin 2) :
    IdentDistrib (headsAt i) (headsAt 0) (Measure.pi fun _ : Fin 2 => coin)
      (Measure.pi fun _ : Fin 2 => coin) :=
  ⟨(measurable_of_countable _).aemeasurable, (measurable_of_countable _).aemeasurable,
    by rw [headsAt_map, headsAt_map]⟩

private theorem headsAt_indep :
    iIndepFun headsAt (Measure.pi fun _ : Fin 2 => coin) :=
  iIndepFun_pi (X := fun _ => heads) (fun _ => (measurable_of_countable _).aemeasurable)

private theorem twoCoins_mgf :
    mgf (headsAt 0) (Measure.pi fun _ : Fin 2 => coin) (Real.log 3) = 2 := by
  have hmap := (measurePreserving_eval (fun _ : Fin 2 => coin) 0).map_eq
  have h := integral_map (μ := Measure.pi fun _ : Fin 2 => coin) (φ := Function.eval 0)
    (measurable_pi_apply 0).aemeasurable
    (f := fun b => Real.exp (Real.log 3 * heads b))
    (measurable_of_countable _).aestronglyMeasurable
  rw [hmap] at h
  rw [mgf, show (fun ω => Real.exp (Real.log 3 * headsAt 0 ω)) =
    fun ω => Real.exp (Real.log 3 * heads (Function.eval 0 ω)) from rfl, ← h,
    integral_fintype Integrable.of_finite]
  simp [coin_real_singleton, heads, Real.exp_log]
  norm_num

/-- The product Chernoff bound for two fair coins at `a = 1`, `t = log 3`
evaluates to `4/9`. -/
example :
    (Measure.pi fun _ : Fin 2 => coin).real
      {ω | ((Finset.univ : Finset (Fin 2)).card : ℝ) * 1 ≤
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), headsAt i) ω} ≤ 4 / 9 := by
  have h := (cramer_chernoff_product (Measure.pi fun _ : Fin 2 => coin) Finset.univ headsAt
    (fun _ => measurable_of_countable _) headsAt_indep (headsAt 0) headsAt_identDistrib
    1 (Real.log 3) Integrable.of_finite).1 (Real.log_nonneg (by norm_num))
  have hub : Real.exp (((Finset.univ : Finset (Fin 2)).card : ℝ) *
      (cgf (headsAt 0) (Measure.pi fun _ : Fin 2 => coin) (Real.log 3) - Real.log 3 * 1)) =
      4 / 9 := by
    rw [cgf, twoCoins_mgf, Finset.card_univ, Fintype.card_fin, mul_one, Nat.cast_ofNat,
      ← Real.log_div (by norm_num) (by norm_num), ← Real.log_rpow (by norm_num),
      Real.exp_log (by positivity)]
    norm_num
  exact h.trans_eq hub

/-- Known answer: the exact probability of two heads is `1/4`, below the bound `4/9`. -/
example :
    (Measure.pi fun _ : Fin 2 => coin).real
      {ω | ((Finset.univ : Finset (Fin 2)).card : ℝ) * 1 ≤
        (∑ i ∈ (Finset.univ : Finset (Fin 2)), headsAt i) ω} = 1 / 4 := by
  have hset : {ω : Fin 2 → Bool | ((Finset.univ : Finset (Fin 2)).card : ℝ) * 1 ≤
      (∑ i ∈ (Finset.univ : Finset (Fin 2)), headsAt i) ω} =
      Set.univ.pi fun _ => ({true} : Set Bool) := by
    ext ω
    simp only [Finset.card_univ, Fintype.card_fin, Finset.sum_apply, Fin.sum_univ_two,
      Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_singleton_iff, forall_const,
      headsAt, heads, Fin.forall_fin_two]
    cases ω 0 <;> cases ω 1 <;> norm_num
  rw [hset, measureReal_def, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [← measureReal_def, coin_real_singleton]
  norm_num

end Coelestis.Nonequilibrium
