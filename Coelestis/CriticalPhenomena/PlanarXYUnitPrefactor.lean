import Coelestis.CriticalPhenomena.XYFreeBoxDecay

/-!
# A unit prefactor for exponential XY correlations (CP-22)

Removing the at most four bonds incident to one probed spin makes that spin
uniform and independent of its partner. Comparing the two Gibbs densities
bounds the free-box and infinite-volume off-diagonal correlations by
`1 - exp (-8 * β)`. This uniform gap absorbs a finite exponential prefactor
by reducing the decay rate. The exponential bound with a prefactor remains
an explicit input, and no low-temperature claim is made.
-/

set_option autoImplicit false
open Filter
open scoped Topology

namespace Coelestis.CriticalPhenomena

open MeasureTheory XYFourier

set_option maxHeartbeats 600000 in
/-- Removing one spin's bonds gives a uniform off-diagonal correlation gap. -/
theorem planarXY_box_correlation_gap {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    {x y : ℤ × ℤ} (hx : x ∈ planarXYBox n) (hy : y ∈ planarXYBox n) (hxy : x ≠ y) :
    planarXYCorrelation n β x y ≤ 1 - Real.exp (-8 * β) := by
  let V := ↥(planarXYBox n)
  let i : V := ⟨x, hx⟩
  let q := charge n x y
  let D := bondCharge n
  let retained := (edges n).filter fun e => D e i = 0
  let incident := (edges n).filter fun e => ¬ D e i = 0
  let W := weight (edges n) D β
  let W₀ := weight retained D β
  let a := fun θ : V → ℝ => Real.cos (phase q θ)
  have hq : q i = 1 := by simp [q, i, charge, Ne.symm hxy]
  have ha : Continuous a := by dsimp [a, phase]; fun_prop
  have weightContinuous (s : Finset ((ℤ × ℤ) × Bool)) : Continuous (weight s D β) := by
    unfold weight
    apply Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum s fun e _ => ?_))
    exact Real.continuous_cos.comp (by unfold phase; fun_prop)
  have hW : Continuous W := weightContinuous _
  have hW₀ : Continuous W₀ := weightContinuous _
  have hUpdate (θ : V → ℝ) (t : ℝ) :
      W₀ (Function.update θ i t) = W₀ (Function.update θ i 0) := by
    unfold W₀ weight
    apply congrArg (fun E : ℝ => Real.exp (β * E))
    apply Finset.sum_congr rfl
    intro e he
    rw [phase_update, (Finset.mem_filter.mp he).2]
    simp
  have hzero : (∫ θ, a θ * W₀ θ ∂turns V) = 0 := by
    let primitive := fun θ : V → ℝ => Real.sin (phase q θ) / (2 * Real.pi) * W₀ θ
    apply periodic_derivative_zero i primitive (fun θ => a θ * W₀ θ) (ha.mul hW₀)
    · intro θ t
      have hderiv := (phase_deriv q θ i t).sin
      rw [hq, Int.cast_one, one_mul] at hderiv
      have hdivide := hderiv.div_const (2 * Real.pi)
      rw [mul_div_cancel_right₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at hdivide
      simpa only [primitive, a, hUpdate θ] using
        hdivide.mul_const (W₀ (Function.update θ i 0))
    · intro θ
      simp only [primitive, hUpdate θ, phase_update q θ i 1, hq, Int.cast_one, one_mul,
        mul_one, Real.sin_add_two_pi]
  let interaction := fun (θ : V → ℝ) => ∑ e ∈ incident, Real.cos (phase (D e) θ)
  have hInteraction (θ : V → ℝ) : |interaction θ| ≤ 4 := by
    calc
      _ ≤ ∑ e ∈ incident, |Real.cos (phase (D e) θ)| := Finset.abs_sum_le_sum_abs ..
      _ ≤ ∑ e ∈ incident, |(D e i : ℝ)| := by
        refine Finset.sum_le_sum fun e he => (Real.abs_cos_le_one _).trans ?_
        have hne : D e i ≠ 0 := (Finset.mem_filter.mp he).2
        have hone : (1 : ℤ) ≤ |D e i| := Int.one_le_abs hne
        exact_mod_cast hone
      _ ≤ ∑ e ∈ edges n, |(D e i : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => abs_nonneg _
      _ ≤ 4 := box_degree n i
  have hFactor (θ : V → ℝ) : W θ = W₀ θ * Real.exp (β * interaction θ) := by
    unfold W W₀ weight interaction
    rw [← Finset.sum_filter_add_sum_filter_not (edges n) (fun e => D e i = 0),
      mul_add, Real.exp_add]
  have hUpper (θ : V → ℝ) : W θ ≤ Real.exp (4 * β) * W₀ θ := by
    rw [hFactor, mul_comm (Real.exp (4 * β))]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.exp_nonneg _)
    rw [mul_comm 4 β]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hInteraction θ)).2 hβ
  have hLower (θ : V → ℝ) : Real.exp (-4 * β) * W₀ θ ≤ W θ := by
    rw [hFactor, mul_comm (Real.exp (-4 * β))]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (Real.exp_nonneg _)
    rw [mul_comm (-4) β]
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hInteraction θ)).1 hβ
  let Z := ∫ θ, W θ ∂turns V
  let Z₀ := ∫ θ, W₀ θ ∂turns V
  let N := ∫ θ, a θ * W θ ∂turns V
  have hZ : 0 < Z := by
    simpa only [Z, W, D, box_weight, turns, planarXYReference] using planarXYPartition_pos n β
  have hZUpper : Z ≤ Real.exp (4 * β) * Z₀ := by
    rw [← integral_const_mul]
    exact integral_mono (turns_integrable hW) (turns_integrable (continuous_const.mul hW₀)) hUpper
  have hDiff : Real.exp (-4 * β) * Z₀ ≤ Z - N := by
    have key : (∫ θ, Real.exp (-4 * β) * (1 - a θ) * W₀ θ ∂turns V) ≤
        ∫ θ, (1 - a θ) * W θ ∂turns V := by
      refine integral_mono (turns_integrable ((continuous_const.mul
        (continuous_const.sub ha)).mul hW₀))
        (turns_integrable ((continuous_const.sub ha).mul hW)) fun θ => ?_
      rw [mul_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hLower θ) (sub_nonneg.mpr (Real.cos_le_one _))
    simp only [mul_assoc, sub_mul, one_mul] at key
    have splitIntegral (g : (V → ℝ) → ℝ) (hg : Continuous g) :
        (∫ θ, g θ - a θ * g θ ∂turns V) =
          (∫ θ, g θ ∂turns V) - ∫ θ, a θ * g θ ∂turns V := by
      simpa only [Pi.mul_apply] using
        integral_sub (turns_integrable hg) (turns_integrable (ha.mul hg))
    rwa [integral_const_mul, splitIntegral W₀ hW₀, hzero, sub_zero, splitIntegral W hW] at key
  have hCompare : Real.exp (-8 * β) * Z ≤ Z - N := calc
    _ ≤ Real.exp (-8 * β) * (Real.exp (4 * β) * Z₀) :=
      mul_le_mul_of_nonneg_left hZUpper (Real.exp_nonneg _)
    _ = Real.exp (-4 * β) * Z₀ := by rw [← mul_assoc, ← Real.exp_add]; ring_nf
    _ ≤ _ := hDiff
  have hCorr : planarXYCorrelation n β x y = N / Z := by
    unfold planarXYCorrelation N Z W a
    rw [show D = bondCharge n from rfl, box_weight]
    simp only [q, charge_phase hx hy, turns, planarXYReference]
    rfl
  rw [hCorr, div_le_iff₀ hZ]
  linarith

/-- The gap is uniform in the free volume and survives its thermodynamic limit. -/
theorem planarXY_free_correlation_gap {β : ℝ} (hβ : 0 ≤ β)
    {x y : ℤ × ℤ} (hxy : x ≠ y) :
    FreeXY.freeCorrelation β x y ≤ 1 - Real.exp (-8 * β) := by
  apply le_of_tendsto (FreeXY.freeCorrelation_tendsto hβ x y)
  filter_upwards [eventually_ge_atTop (max (planarXYRadius x 0) (planarXYRadius y 0))] with n hn
  have inBox (z : ℤ × ℤ) (hz : planarXYRadius z 0 ≤ n) : z ∈ planarXYBox n := by
    simp only [planarXYRadius, Prod.fst_zero, Prod.snd_zero, sub_zero, max_le_iff] at hz
    simp only [planarXYBox, Finset.product_eq_sprod, Finset.mem_product, Finset.mem_Icc]
    omega
  exact planarXY_box_correlation_gap hβ (inBox x ((le_max_left _ _).trans hn))
    (inBox y ((le_max_right _ _).trans hn)) hxy

/-- A nonzero exponential rate with finite prefactor gives a possibly smaller
positive exponential rate with unit prefactor for the free planar XY model. -/
theorem planarXY_exponential_unit_prefactor {β : ℝ} (hβ : 0 ≤ β)
    {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hDecay : ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ A * Real.exp (-c * planarXYRadius x y)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x y : ℤ × ℤ,
      FreeXY.freeCorrelation β x y ≤ Real.exp (-d * planarXYRadius x y) := by
  let R := (max 0 (Real.log A) + 1) / (c / 2)
  have hR : 0 < R := by
    have h := le_max_left 0 (Real.log A)
    dsimp [R]
    positivity
  let d := min (c / 2) (Real.exp (-8 * β) / R)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  refine ⟨d, hd, fun x y => ?_⟩
  let r : ℝ := planarXYRadius x y
  change FreeXY.freeCorrelation β x y ≤ Real.exp (-d * r)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  by_cases hFar : R ≤ r
  · have hlog : Real.log A ≤ c / 2 * r := by
      have hsplit : R * (c / 2) = max 0 (Real.log A) + 1 :=
        div_mul_cancel₀ _ (by positivity)
      have hscaled := mul_le_mul_of_nonneg_right hFar (by positivity : 0 ≤ c / 2)
      have hmax := le_max_right 0 (Real.log A)
      linarith
    have hdr := mul_le_mul_of_nonneg_right (min_le_left (c / 2) (Real.exp (-8 * β) / R)) hr
    calc
      _ ≤ A * Real.exp (-c * r) := hDecay x y
      _ = Real.exp (Real.log A - c * r) := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hA, neg_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)
  · by_cases hxy : x = y
    · subst y
      have hrzero : r = 0 := by simp [r, planarXYRadius]
      simpa [hrzero] using (FreeXY.freeCorrelation_bounds hβ le_rfl x x).2.2
    have hsmall : d * r ≤ Real.exp (-8 * β) := calc
      _ ≤ d * R := mul_le_mul_of_nonneg_left (le_of_not_ge hFar) hd.le
      _ ≤ Real.exp (-8 * β) := (le_div_iff₀ hR).mp (min_le_right _ _)
    exact (planarXY_free_correlation_gap hβ hxy).trans
      (le_trans (by linarith) (Real.add_one_le_exp _))

end Coelestis.CriticalPhenomena
