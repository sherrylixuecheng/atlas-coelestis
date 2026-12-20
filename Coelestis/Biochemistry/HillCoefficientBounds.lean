import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hill coefficient of a general binding polynomial: variance formula and `0 < n_H ≤ n` (BC-04)

Setting: a macromolecule with `n ≥ 1` sites in equilibrium with free ligand of activity `x > 0`.
The binding polynomial is `P(x) = ∑_{k=0}^{n} a_k x^k` with `a_k ≥ 0`, `a_0 > 0` (the empty
macromolecule exists) and `a_n > 0` (full occupancy is reachable). Intermediate coefficients may
vanish, so the all-or-none Hill limit is included. With weights `w_k = a_k x^k / P(x)` the bound
ligand number `k` has mean `⟨k⟩` and variance `Var k`. The fractional saturation is
`θ = x P'(x) / (n P(x)) = ⟨k⟩ / n`, and the Hill coefficient is defined as
`n_H = x θ'(x) / (θ (1 - θ))`, the slope of the Hill plot `log (θ / (1 - θ))` against `log x`.

Proved: `θ = x P'(x) / (n P(x))`; moment ratios are `w_k`-averages;
`n_H = n Var k / (⟨k⟩ (n - ⟨k⟩))`; `0 < n_H ≤ n` (the upper bound is `Var k ≤ ⟨k⟩ (n - ⟨k⟩)`
for `k ∈ [0, n]`, the lower bound is `Var k > 0` because `a_0, a_n > 0`); and `n_H = 1` for `n`
independent identical sites, `a_k = C(n, k) K^k` with `K > 0`.

Proof sketch: `x d/dx` maps the moment `∑ k^j a_k x^k` to the next moment; the quotient rule and
field arithmetic give the variance formula. The variance is a positive sum of squares, and
`k² ≤ n k` on `[0, n]` gives the upper bound. Independent sites give `θ = Kx/(1 + Kx)` near `x`.

Not covered: specific mechanistic models (MWC is BC-05, Adair/KNF with strictly positive
coefficients is BC-09), negative cooperativity criteria, `n_H` at half saturation, and the
relation between `n_H` and binding free energies.
Catalogue id: BC-04 (parent). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.Biochemistry

open Finset Filter Topology

/-- Unnormalized moment `∑_{k=0}^{n} k^j a_k x^k`; moment zero is the binding polynomial `P(x)`. -/
noncomputable def bindingMoment (n : ℕ) (a : ℕ → ℝ) (x : ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), (k : ℝ) ^ j * (a k * x ^ k)

/-- Fractional saturation `θ = ⟨k⟩ / n`, the first moment over `n P(x)`. -/
noncomputable def bindingSaturation (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  bindingMoment n a x 1 / ((n : ℝ) * bindingMoment n a x 0)

/-- Mean number of bound ligands `⟨k⟩` under the weights `a_k x^k / P(x)`. -/
noncomputable def bindingMean (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  bindingMoment n a x 1 / bindingMoment n a x 0

/-- Variance of the number of bound ligands under the weights `a_k x^k / P(x)`. -/
noncomputable def bindingVariance (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  bindingMoment n a x 2 / bindingMoment n a x 0 - bindingMean n a x ^ 2

/-- Hill coefficient `n_H = x θ'(x) / (θ (1 - θ))`. -/
noncomputable def hillCoefficient (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  x * deriv (bindingSaturation n a) x /
    (bindingSaturation n a x * (1 - bindingSaturation n a x))

private lemma binding_moment_hasDerivAt (n j : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    ∃ D : ℝ, HasDerivAt (fun y => bindingMoment n a y j) D x ∧
      x * D = bindingMoment n a x (j + 1) := by
  refine ⟨∑ k ∈ range (n + 1), (k : ℝ) ^ j * (a k * ((k : ℝ) * x ^ (k - 1))), ?_, ?_⟩
  · unfold bindingMoment
    exact HasDerivAt.fun_sum fun k _ =>
      ((hasDerivAt_pow k x).const_mul (a k)).const_mul ((k : ℝ) ^ j)
  · unfold bindingMoment
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel]
      ring

private lemma binding_term_nonneg (n j : ℕ) (a : ℕ → ℝ) (ha : ∀ k ≤ n, 0 ≤ a k)
    (x : ℝ) (hx : 0 < x) :
    ∀ k ∈ range (n + 1), 0 ≤ (k : ℝ) ^ j * (a k * x ^ k) := fun k hk =>
  mul_nonneg (pow_nonneg (Nat.cast_nonneg k) j)
    (mul_nonneg (ha k (Nat.lt_succ_iff.mp (mem_range.mp hk))) (pow_nonneg hx.le k))

private lemma binding_partition_pos (n : ℕ) (a : ℕ → ℝ) (ha : ∀ k ≤ n, 0 ≤ a k)
    (ha0 : 0 < a 0) (x : ℝ) (hx : 0 < x) : 0 < bindingMoment n a x 0 := by
  refine sum_pos' (binding_term_nonneg n 0 a ha x hx) ⟨0, by simp, ?_⟩
  simpa using ha0

private lemma binding_first_pos (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ) (ha : ∀ k ≤ n, 0 ≤ a k)
    (han : 0 < a n) (x : ℝ) (hx : 0 < x) : 0 < bindingMoment n a x 1 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine sum_pos' (binding_term_nonneg n 1 a ha x hx)
    ⟨n, mem_range.mpr (Nat.lt_succ_self n), ?_⟩
  exact mul_pos (pow_pos hn' 1) (mul_pos han (pow_pos hx n))

private lemma binding_complement_pos (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ k ≤ n, 0 ≤ a k) (ha0 : 0 < a 0) (x : ℝ) (hx : 0 < x) :
    0 < (n : ℝ) * bindingMoment n a x 0 - bindingMoment n a x 1 := by
  unfold bindingMoment
  simp only [pow_zero, one_mul, pow_one, mul_sum, ← sum_sub_distrib, ← sub_mul]
  refine sum_pos' (fun i hi => ?_) ⟨0, by simp, ?_⟩
  · have hle : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by simpa using hi)
    exact mul_nonneg (sub_nonneg.mpr hle)
      (mul_nonneg (ha i (by simpa using hi)) (by positivity))
  · simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) ha0

private lemma binding_variance_pos (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ k ≤ n, 0 ≤ a k) (ha0 : 0 < a 0) (han : 0 < a n) (x : ℝ) (hx : 0 < x) :
    0 < bindingMoment n a x 2 * bindingMoment n a x 0 - bindingMoment n a x 1 ^ 2 := by
  let Z := bindingMoment n a x 0
  let M := bindingMoment n a x 1
  have hZ : 0 < Z := binding_partition_pos n a ha ha0 x hx
  have hM : 0 < M := binding_first_pos n hn a ha han x hx
  have hv : 0 < ∑ i ∈ range (n + 1), ((i : ℝ) * Z - M) ^ 2 * (a i * x ^ i) := by
    refine sum_pos' (fun i hi => ?_) ⟨0, by simp, ?_⟩
    · exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (ha i (by simpa using hi)) (by positivity))
    · simp only [Nat.cast_zero, zero_mul, zero_sub, pow_zero, mul_one, neg_sq]
      exact mul_pos (pow_pos hM 2) ha0
  have heq : (∑ i ∈ range (n + 1), ((i : ℝ) * Z - M) ^ 2 * (a i * x ^ i)) =
      Z ^ 2 * bindingMoment n a x 2 - (2 * Z * M) * M + M ^ 2 * Z := by
    have h (k : ℕ) (c : ℝ) : c * bindingMoment n a x k =
        ∑ i ∈ range (n + 1), c * ((i : ℝ) ^ k * (a i * x ^ i)) := by
      simp [bindingMoment, mul_sum]
    change _ = Z ^ 2 * bindingMoment n a x 2 - (2 * Z * M) *
      bindingMoment n a x 1 + M ^ 2 * bindingMoment n a x 0
    rw [h 2 (Z ^ 2), h 1 (2 * Z * M), h 0 (M ^ 2), ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hfact : Z ^ 2 * bindingMoment n a x 2 - (2 * Z * M) * M + M ^ 2 * Z =
      Z * (bindingMoment n a x 2 * Z - M ^ 2) := by ring
  rw [heq, hfact] at hv
  exact pos_of_mul_pos_right hv hZ.le

/-- Saturation is the logarithmic derivative of the binding polynomial per site:
`θ = x P'(x) / (n P(x))`. -/
theorem binding_saturation_eq_log_deriv (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    bindingSaturation n a x =
      x * deriv (fun y => bindingMoment n a y 0) x / ((n : ℝ) * bindingMoment n a x 0) := by
  obtain ⟨D, hD, hxD⟩ := binding_moment_hasDerivAt n 0 a x
  have hxD' : x * D = bindingMoment n a x 1 := hxD
  unfold bindingSaturation
  rw [hD.deriv, hxD']

/-- Moment ratios are averages of `k^j` under the weights `w_k = a_k x^k / P(x)`. -/
theorem binding_moment_ratio_eq_average (n : ℕ) (a : ℕ → ℝ) (x : ℝ) (j : ℕ) :
    bindingMoment n a x j / bindingMoment n a x 0 =
      ∑ k ∈ range (n + 1), (k : ℝ) ^ j * (a k * x ^ k / bindingMoment n a x 0) := by
  rw [show bindingMoment n a x j = ∑ k ∈ range (n + 1), (k : ℝ) ^ j * (a k * x ^ k) from rfl,
    Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- The Hill coefficient in moments: `n (M₂ M₀ - M₁²) / (M₁ (n M₀ - M₁))`. -/
theorem hill_coefficient_eq_moments (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ k ≤ n, 0 ≤ a k) (ha0 : 0 < a 0) (han : 0 < a n) (x : ℝ) (hx : 0 < x) :
    hillCoefficient n a x =
      (n : ℝ) * (bindingMoment n a x 2 * bindingMoment n a x 0 - bindingMoment n a x 1 ^ 2) /
        (bindingMoment n a x 1 * ((n : ℝ) * bindingMoment n a x 0 - bindingMoment n a x 1)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hZ := binding_partition_pos n a ha ha0 x hx
  have hM := binding_first_pos n hn a ha han x hx
  have hC := binding_complement_pos n hn a ha ha0 x hx
  have hC' : bindingMoment n a x 0 * (n : ℝ) - bindingMoment n a x 1 ≠ 0 := by
    rw [mul_comm]
    exact hC.ne'
  have hden : (n : ℝ) * bindingMoment n a x 0 ≠ 0 := (mul_pos hn' hZ).ne'
  obtain ⟨D0, hD0, hxD0⟩ := binding_moment_hasDerivAt n 0 a x
  obtain ⟨D1, hD1, hxD1⟩ := binding_moment_hasDerivAt n 1 a x
  have e0 : x * D0 = bindingMoment n a x 1 := hxD0
  have e1 : x * D1 = bindingMoment n a x 2 := hxD1
  have eD0 : D0 = bindingMoment n a x 1 / x := by
    rw [eq_div_iff hx.ne', mul_comm]
    exact e0
  have eD1 : D1 = bindingMoment n a x 2 / x := by
    rw [eq_div_iff hx.ne', mul_comm]
    exact e1
  have hθ : HasDerivAt (bindingSaturation n a)
      ((D1 * ((n : ℝ) * bindingMoment n a x 0) -
          bindingMoment n a x 1 * ((n : ℝ) * D0)) / ((n : ℝ) * bindingMoment n a x 0) ^ 2) x :=
    hD1.fun_div (hD0.const_mul (n : ℝ)) hden
  have h1s : 1 - bindingSaturation n a x =
      ((n : ℝ) * bindingMoment n a x 0 - bindingMoment n a x 1) /
        ((n : ℝ) * bindingMoment n a x 0) := by
    unfold bindingSaturation
    rw [eq_div_iff hden, sub_mul, one_mul, div_mul_cancel₀ _ hden]
  unfold hillCoefficient
  rw [hθ.deriv, h1s, eD0, eD1]
  unfold bindingSaturation
  field_simp [hx.ne', hn'.ne', hZ.ne', hM.ne', hC.ne', hC']

/-- The Hill coefficient is `n Var k / (⟨k⟩ (n - ⟨k⟩))` for the weights `a_k x^k / P(x)`. -/
theorem hill_coefficient_eq_variance (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ k ≤ n, 0 ≤ a k) (ha0 : 0 < a 0) (han : 0 < a n) (x : ℝ) (hx : 0 < x) :
    hillCoefficient n a x =
      (n : ℝ) * bindingVariance n a x / (bindingMean n a x * ((n : ℝ) - bindingMean n a x)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hZ := binding_partition_pos n a ha ha0 x hx
  have hM := binding_first_pos n hn a ha han x hx
  have hC := binding_complement_pos n hn a ha ha0 x hx
  have hC' : bindingMoment n a x 0 * (n : ℝ) - bindingMoment n a x 1 ≠ 0 := by
    rw [mul_comm]
    exact hC.ne'
  have hMean : (n : ℝ) - bindingMean n a x =
      ((n : ℝ) * bindingMoment n a x 0 - bindingMoment n a x 1) / bindingMoment n a x 0 := by
    unfold bindingMean
    rw [eq_div_iff hZ.ne', sub_mul, div_mul_cancel₀ _ hZ.ne']
  rw [hill_coefficient_eq_moments n hn a ha ha0 han x hx, hMean]
  unfold bindingVariance bindingMean
  field_simp [hn'.ne', hZ.ne', hM.ne', hC.ne', hC']

/-- For every binding polynomial with `a_0, a_n > 0` and `a_k ≥ 0` the Hill coefficient lies in
`(0, n]`. -/
theorem hill_coefficient_pos_le (n : ℕ) (hn : 1 ≤ n) (a : ℕ → ℝ)
    (ha : ∀ k ≤ n, 0 ≤ a k) (ha0 : 0 < a 0) (han : 0 < a n) (x : ℝ) (hx : 0 < x) :
    0 < hillCoefficient n a x ∧ hillCoefficient n a x ≤ n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hZ := binding_partition_pos n a ha ha0 x hx
  have hM := binding_first_pos n hn a ha han x hx
  have hC := binding_complement_pos n hn a ha ha0 x hx
  have hV := binding_variance_pos n hn a ha ha0 han x hx
  rw [hill_coefficient_eq_moments n hn a ha ha0 han x hx]
  refine ⟨div_pos (mul_pos hn' hV) (mul_pos hM hC), ?_⟩
  have hsecond : bindingMoment n a x 2 ≤ (n : ℝ) * bindingMoment n a x 1 := by
    unfold bindingMoment
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hle : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by simpa using hi)
    rw [pow_one, sq, ← mul_assoc (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
      (mul_nonneg (ha i (by simpa using hi)) (by positivity))
  rw [div_le_iff₀ (mul_pos hM hC)]
  have hprod := mul_le_mul_of_nonneg_right hsecond hZ.le
  have hscaled := mul_le_mul_of_nonneg_left hprod hn'.le
  linarith only [show (n : ℝ) * (bindingMoment n a x 2 * bindingMoment n a x 0) ≤
    n * (n * bindingMoment n a x 1 * bindingMoment n a x 0) from hscaled]

private lemma binding_saturation_binomial (n : ℕ) (hn : 0 < n) (K x : ℝ)
    (hK : 0 ≤ K) (hx : 0 ≤ x) :
    bindingSaturation n (fun i => (n.choose i : ℝ) * K ^ i) x = K * x / (1 + K * x) := by
  let t := K * x
  have hP (m : ℕ) : (∑ i ∈ range (m + 1), (m.choose i : ℝ) * t ^ i) = (1 + t) ^ m := by
    rw [add_comm 1 t, add_pow]
    refine sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hB : (∑ i ∈ range (n + 1), (i : ℝ) * (n.choose i : ℝ) * t ^ i) =
      n * t * (1 + t) ^ (n - 1) := by
    cases n with
    | zero => simp
    | succ m =>
      rw [sum_range_succ', Nat.add_sub_cancel, ← hP m, mul_sum]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine sum_congr rfl fun i _ => ?_
      have h : (i + 1) * (m + 1).choose (i + 1) = (m + 1) * m.choose i := by
        rw [mul_comm]
        exact (Nat.add_one_mul_choose_eq m i).symm
      have h' : ((i : ℝ) + 1) * ((m + 1).choose (i + 1) : ℝ) =
          ((m : ℝ) + 1) * (m.choose i : ℝ) := by exact_mod_cast h
      push_cast
      linear_combination (t ^ i * t) * h'
  have hmatch (k : ℕ) : bindingMoment n (fun i => (n.choose i : ℝ) * K ^ i) x k =
      ∑ i ∈ range (n + 1), (i : ℝ) ^ k * (n.choose i : ℝ) * t ^ i := by
    unfold bindingMoment
    refine sum_congr rfl fun i _ => ?_
    simp [t, mul_pow]
    ring
  unfold bindingSaturation
  rw [hmatch, hmatch]
  simp only [pow_one, pow_zero, one_mul]
  rw [hB, hP]
  change _ = t / (1 + t)
  have hbase : 0 < 1 + t := by dsimp [t]; positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (1 + t) ^ n = (1 + t) ^ (n - 1) * (1 + t) by
    rw [← pow_succ, show n - 1 + 1 = n by omega]]
  field_simp

/-- Independent identical sites, `P(x) = (1 + K x)^n`, give Hill coefficient one. -/
theorem hill_coefficient_independent_sites (n : ℕ) (hn : 1 ≤ n) (K x : ℝ)
    (hK : 0 < K) (hx : 0 < x) :
    hillCoefficient n (fun k => (n.choose k : ℝ) * K ^ k) x = 1 := by
  have hsat (y : ℝ) (hy : 0 < y) :
      bindingSaturation n (fun k => (n.choose k : ℝ) * K ^ k) y = K * y / (1 + K * y) :=
    binding_saturation_binomial n (by omega) K y hK.le hy.le
  have hEv : bindingSaturation n (fun k => (n.choose k : ℝ) * K ^ k) =ᶠ[𝓝 x]
      fun y => K * y / (1 + K * y) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun y hy => hsat y hy
  have hpos : 0 < 1 + K * x := by linarith [mul_pos hK hx]
  have hg : HasDerivAt (fun y => K * y / (1 + K * y))
      ((K * 1 * (1 + K * x) - K * x * (K * 1)) / (1 + K * x) ^ 2) x :=
    ((hasDerivAt_id' x).const_mul K).fun_div
      (((hasDerivAt_id' x).const_mul K).const_add 1) hpos.ne'
  unfold hillCoefficient
  rw [hEv.deriv_eq, hg.deriv, hsat x hx]
  field_simp [hK.ne', hx.ne', hpos.ne']

end Coelestis.Biochemistry
