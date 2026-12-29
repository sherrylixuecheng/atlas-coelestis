import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Curvature of the regular solution with any number of components (TH-12)

Theory: on the composition simplex the mixing energy
`Σ x_i log x_i + (1/2) Σ_ij ω_ij x_i x_j` (units `kT = 1`, `ω` symmetric with zero diagonal)
has second derivative `Σ v_i² / x_i + Σ_ij ω_ij v_i v_j` along a direction `v` with zero sum.
Assumptions: finite component set, positive mole fractions summing to one, `Σ v_i = 0`.
Results: a lower bound from entrywise bounds `-m ≤ ω_ij ≤ M`; for nonnegative pair parameters,
nonnegative curvature on the whole open simplex exactly when every `ω_ij ≤ 2`.
Proof sketch: Cauchy–Schwarz gives `(Σ |v_i|)² ≤ Σ v_i² / x_i`, and `Σ v_i = 0` balances products
of equal and opposite sign. For necessity move two components against each other near their
equimolar binary edge.
Not covered: the passage from curvature to convexity of the free energy, and phase counts.
Catalogue id: TH-12. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
namespace Coelestis.Thermodynamics

open scoped BigOperators

/-- Second directional derivative of the regular-solution mixing energy, `kT = 1`. -/
noncomputable def multiRegularCurvature {ι : Type*} [Fintype ι] (ω : ι → ι → ℝ)
    (x v : ι → ℝ) : ℝ :=
  ∑ i, v i ^ 2 / x i + ∑ i, ∑ j, ω i j * (v i * v j)

/-- Lower bound on the curvature from entrywise bounds on the interaction matrix. -/
theorem multiRegularCurvature_lower_bound {ι : Type*} [Fintype ι] {ω : ι → ι → ℝ}
    {M m : ℝ} (hUpper : ∀ i j, ω i j ≤ M) (hLower : ∀ i j, -m ≤ ω i j) {x v : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hxSum : ∑ i, x i = 1) (hvSum : ∑ i, v i = 0) :
    (1 - (M + m) / 2) * (∑ i, |v i|) ^ 2 ≤ multiRegularCurvature ω x v := by
  let P (i : ι) := max (v i) 0
  let N (i : ι) := max (-v i) 0
  let S := ∑ i, |v i|
  have hP (i : ι) : 0 ≤ P i := le_max_right _ _
  have hN (i : ι) : 0 ≤ N i := le_max_right _ _
  have hSplit (i : ι) : P i - N i = v i ∧ P i + N i = |v i| := by
    rcases le_or_gt 0 (v i) with h | h
    · simp [P, N, max_eq_left h, max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
    · simp [P, N, max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), abs_of_neg h]
  have hSumDiff : (∑ i, P i) - ∑ i, N i = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [(hSplit _).1] using hvSum
  have hSumAdd : (∑ i, P i) + ∑ i, N i = S := by
    rw [← Finset.sum_add_distrib]
    simp [S, (hSplit _).2]
  have hPS : (∑ i, P i) = S / 2 := by linarith
  have hNS : (∑ i, N i) = S / 2 := by linarith
  have hK (i : ι) : 0 ≤ (|v i| - S * x i) ^ 2 / x i := div_nonneg (sq_nonneg _) (hx i).le
  have hKExpand (i : ι) :
      (|v i| - S * x i) ^ 2 / x i =
        v i ^ 2 / x i - 2 * S * |v i| + S ^ 2 * x i := by
    field_simp [(hx i).ne']
    rw [← sq_abs (v i)]
    ring
  have hCurv : S ^ 2 ≤ ∑ i, v i ^ 2 / x i := by
    have h : 0 ≤ ∑ i, (|v i| - S * x i) ^ 2 / x i := Finset.sum_nonneg (fun i _ => hK i)
    simp_rw [hKExpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hxSum] at h
    change 0 ≤ (∑ i, v i ^ 2 / x i) - 2 * S * S + S ^ 2 * 1 at h
    linarith only [h]
  have hPoint (i j : ι) :
      -m * (P i * P j + N i * N j) - M * (P i * N j + N i * P j) ≤ ω i j * (v i * v j) := by
    have hPos := mul_le_mul_of_nonneg_right (hLower i j)
      (add_nonneg (mul_nonneg (hP i) (hP j)) (mul_nonneg (hN i) (hN j)))
    have hNeg := mul_le_mul_of_nonneg_right (hUpper i j)
      (add_nonneg (mul_nonneg (hP i) (hN j)) (mul_nonneg (hN i) (hP j)))
    rw [← (hSplit i).1, ← (hSplit j).1]
    nlinarith only [hPos, hNeg]
  have hSum : (∑ i, ∑ j, (-m * (P i * P j + N i * N j) - M * (P i * N j + N i * P j))) ≤
      ∑ i, ∑ j, ω i j * (v i * v j) :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum fun j _ => hPoint i j)
  have hEval :
      (∑ i, ∑ j, (-m * (P i * P j + N i * N j) - M * (P i * N j + N i * P j))) =
        -(M + m) / 2 * S ^ 2 := by
    have hFactor (c : ℝ) (u w : ι → ℝ) :
        (∑ i, ∑ j, c * (u i * w j)) = c * (∑ i, u i) * (∑ i, w i) := by
      calc
        _ = ∑ i, (c * u i) * ∑ j, w j := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [Finset.mul_sum, mul_assoc]
        _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]
    simp only [mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hFactor, hPS, hNS]
    ring
  rw [hEval] at hSum
  unfold multiRegularCurvature
  linarith only [hCurv, hSum]

/-- A pair parameter above `2` gives negative curvature somewhere in the open simplex, for any
values of the other parameters. -/
theorem multiRegularCurvature_neg_of_large_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : ι → ι → ℝ} (hSymm : ∀ i j, ω i j = ω j i) (hDiag : ∀ i, ω i i = 0) {i j : ι}
    (hij : i ≠ j) (hLarge : 2 < ω i j) :
    ∃ x v : ι → ℝ, (∀ k, 0 < x k) ∧ ∑ k, x k = 1 ∧ ∑ k, v k = 0 ∧
      multiRegularCurvature ω x v < 0 := by
  classical
  let a := ω i j
  have ha : 2 < a := hLarge
  have ha0 : 0 < a := by linarith
  let ε := (1 - 2 / a) / 2
  have hFrac : (2 : ℝ) / a < 1 := (div_lt_one ha0).mpr ha
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < 1 := by dsimp [ε]; linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha0.le]
  let half := (1 - ε) / 2
  have hHalf : 0 < half := by dsimp [half]; linarith
  have hHalfA : 1 / a < half := by
    have hRel : (2 : ℝ) / a = 2 * (1 / a) := by ring
    dsimp [half, ε]
    rw [hRel]
    linarith only [hFrac, hRel]
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    have : Nonempty ι := ⟨i⟩
    change (0 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast (Fintype.card_pos (α := ι))
  let e (j k : ι) : ℝ := if k = j then 1 else 0
  let x (k : ι) := half * (e i k + e j k) + ε / n
  let v (k : ι) := e i k - e j k
  have he (r : ι) : (∑ k, e r k) = 1 := by simp [e]
  have hx (k : ι) : 0 < x k := by
    unfold x
    apply add_pos_of_nonneg_of_pos _ (div_pos hε hn)
    apply mul_nonneg hHalf.le
    exact add_nonneg (by unfold e; split_ifs <;> norm_num) (by unfold e; split_ifs <;> norm_num)
  have hXi : x i = half + ε / n := by simp [x, e, hij]
  have hXj : x j = half + ε / n := by simp [x, e, Ne.symm hij]
  refine ⟨x, v, hx, ?_, ?_, ?_⟩
  · simp only [x, Finset.sum_add_distrib, ← Finset.mul_sum, he, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    change half * (1 + 1) + n * (ε / n) = 1
    rw [mul_div_cancel₀ _ hn.ne']
    dsimp [half]
    ring
  · simp [v, Finset.sum_sub_distrib, he]
  · have hV (k : ι) : v k = (if k = i then 1 else if k = j then -1 else 0) := by
      unfold v e
      by_cases hi : k = i
      · subst k; simp [hij]
      · by_cases hj : k = j <;> simp [hi, hj, hij.symm]
    have hTerm (k : ι) : v k ^ 2 / x k =
        (if k = i then 1 / x i else 0) + (if k = j then 1 / x j else 0) := by
      rw [hV k]
      by_cases hi : k = i
      · subst k; simp [hij]
      · by_cases hj : k = j
        · subst k; simp [Ne.symm hij]
        · simp [hi, hj]
    have hMix (k : ι) : (∑ l, ω k l * (v k * v l)) =
        ω k i * v k - ω k j * v k := by
      have hp (l : ι) : ω k l * (v k * v l) =
          (if l = i then ω k i * v k else 0) - (if l = j then ω k j * v k else 0) := by
        rw [hV l]
        by_cases hi : l = i
        · subst l; simp [hij]
        · by_cases hj : l = j
          · subst l; simp [Ne.symm hij]
          · simp [hi, hj]
      simp [hp, Finset.sum_sub_distrib]
    have hInt : (∑ k, ∑ l, ω k l * (v k * v l)) = -2 * a := by
      have hp (k : ι) : ω k i * v k - ω k j * v k =
          (if k = i then -a else 0) + (if k = j then -a else 0) := by
        rw [hV k]
        by_cases hi : k = i
        · subst k; simp [hij, hDiag, a]
        · by_cases hj : k = j
          · subst k; simp [Ne.symm hij, hDiag, hSymm j i, a]
          · simp [hi, hj]
      simp [hMix, hp, Finset.sum_add_distrib]
      ring
    have hRecip (k : ι) (hk : x k = half + ε / n) : 1 / x k < a := by
      apply (div_lt_iff₀ (hx k)).mpr
      have h := (div_lt_iff₀ ha0).mp hHalfA
      rw [hk]
      nlinarith only [h, mul_nonneg ha0.le (div_nonneg hε.le hn.le)]
    unfold multiRegularCurvature
    simp only [hTerm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true, hInt]
    linarith [hRecip i hXi, hRecip j hXj]

/-- For nonnegative pair parameters the curvature is nonnegative on the whole open simplex iff
no pair parameter exceeds the binary critical value `2`. -/
theorem multiRegularCurvature_nonneg_iff {ι : Type*} [Fintype ι] {ω : ι → ι → ℝ}
    (hSymm : ∀ i j, ω i j = ω j i) (hDiag : ∀ i, ω i i = 0) (hNonneg : ∀ i j, 0 ≤ ω i j) :
    (∀ x v : ι → ℝ, (∀ k, 0 < x k) → ∑ k, x k = 1 → ∑ k, v k = 0 →
      0 ≤ multiRegularCurvature ω x v) ↔ ∀ i j, ω i j ≤ 2 := by
  classical
  constructor
  · intro h i j
    by_contra! hLarge
    have hij : i ≠ j := by intro he; subst j; norm_num [hDiag] at hLarge
    obtain ⟨x, v, hx, hSum, hV, hNeg⟩ :=
      multiRegularCurvature_neg_of_large_pair hSymm hDiag hij hLarge
    exact (not_lt_of_ge (h x v hx hSum hV)) hNeg
  · intro h x v hx hxSum hvSum
    have hLower := multiRegularCurvature_lower_bound h (m := 0)
      (by simpa using hNonneg) hx hxSum hvSum
    norm_num at hLower ⊢
    exact hLower

end Coelestis.Thermodynamics
