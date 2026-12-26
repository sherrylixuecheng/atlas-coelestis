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
Catalogue id: TH-12. Draft author: Claude Opus 5.6. Unbuilt.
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
  have hCauchy : (∑ i, |v i|) ^ 2 ≤ ∑ i, v i ^ 2 / x i := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
      (r := fun i => |v i|) (f := fun i => v i ^ 2 / x i) (g := x)
      (fun i _ => div_nonneg (sq_nonneg _) (hx i).le) (fun i _ => (hx i).le)
      (fun i _ => by
        show |v i| ^ 2 = v i ^ 2 / x i * x i
        rw [sq_abs, div_mul_cancel₀ _ (hx i).ne'])
    rwa [hxSum, mul_one] at h
  have hPair (i j : ι) : -((M + m) / 2) * (|v i| * |v j|) + (M - m) / 2 * (v i * v j) ≤
      ω i j * (v i * v j) := by
    rw [← abs_mul]
    rcases le_total 0 (v i * v j) with hSign | hSign
    · rw [abs_of_nonneg hSign]
      nlinarith [mul_le_mul_of_nonneg_right (hLower i j) hSign]
    · rw [abs_of_nonpos hSign]
      nlinarith [mul_le_mul_of_nonpos_right (hUpper i j) hSign]
  have hSum : -((M + m) / 2) * (∑ i, |v i|) ^ 2 ≤ ∑ i, ∑ j, ω i j * (v i * v j) := by
    calc
      _ = -((M + m) / 2) * ((∑ i, |v i|) * ∑ j, |v j|) +
          (M - m) / 2 * ((∑ i, v i) * ∑ j, v j) := by
        rw [hvSum]
        ring
      _ = ∑ i, ∑ j, (-((M + m) / 2) * (|v i| * |v j|) + (M - m) / 2 * (v i * v j)) := by
        rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hPair i j
  unfold multiRegularCurvature
  linarith

/-- A pair parameter above `2` gives negative curvature somewhere in the open simplex, for any
values of the other parameters. -/
theorem multiRegularCurvature_neg_of_large_pair {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : ι → ι → ℝ} (hSymm : ∀ i j, ω i j = ω j i) (hDiag : ∀ i, ω i i = 0) {i j : ι}
    (hij : i ≠ j) (hLarge : 2 < ω i j) :
    ∃ x v : ι → ℝ, (∀ k, 0 < x k) ∧ ∑ k, x k = 1 ∧ ∑ k, v k = 0 ∧
      multiRegularCurvature ω x v < 0 := by
  obtain ⟨W, hWDef⟩ : ∃ W : ℝ, W = ω i j := ⟨ω i j, rfl⟩
  have hW : 2 < W := by
    rw [hWDef]
    exact hLarge
  let t : ℝ := (W - 2) / (2 * W)
  have ht : 0 < t := div_pos (by linarith) (by linarith)
  have ht₁ : 1 - t = (W + 2) / (2 * W) := by
    have hW0 : W ≠ 0 := by linarith
    simp only [t]
    field_simp <;> ring
  have ht₂ : 0 < 1 - t := by
    rw [ht₁]
    exact div_pos (by linarith) (by linarith)
  have hCard : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  let u : ℝ := t / Fintype.card ι
  have hu : 0 < u := div_pos ht hCard
  let y : ι → ℝ := Pi.single i ((1 - t) / 2) + Pi.single j ((1 - t) / 2)
  let x : ι → ℝ := fun k => y k + u
  let v : ι → ℝ := Pi.single i 1 - Pi.single j 1
  have hyNonneg (k : ι) : 0 ≤ y k := by
    simp only [y, Pi.add_apply, Pi.single_apply]
    split_ifs <;> linarith
  have hx (k : ι) : 0 < x k := add_pos_of_nonneg_of_pos (hyNonneg k) hu
  have hxi : (1 - t) / 2 ≤ x i := by
    simp only [x, y, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij]
    linarith
  have hxj : (1 - t) / 2 ≤ x j := by
    simp only [x, y, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm]
    linarith
  have hxSum : ∑ k, x k = 1 := by
    have hConst : ∑ _k : ι, u = t := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ t hCard.ne'
    simp only [x, y, Pi.add_apply, Finset.sum_add_distrib, hConst]
    simp only [Pi.single_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  have hvi : v i = 1 := by
    simp only [v, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero]
  have hvj : v j = -1 := by
    simp only [v, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_sub]
  have hvk (k : ι) (hki : k ≠ i) (hkj : k ≠ j) : v k = 0 := by
    simp only [v, Pi.sub_apply, Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, sub_zero]
  have hvSum : ∑ k, v k = 0 := by
    rw [Fintype.sum_eq_add i j hij (fun k hk => hvk k hk.1 hk.2), hvi, hvj]
    norm_num
  refine ⟨x, v, hx, hxSum, hvSum, ?_⟩
  have hEntropy : ∑ k, v k ^ 2 / x k = 1 / x i + 1 / x j := by
    rw [Fintype.sum_eq_add i j hij (fun k hk => by rw [hvk k hk.1 hk.2]; simp), hvi, hvj]
    norm_num
  have hRow (k : ι) : ∑ l, ω k l * (v k * v l) = v k * (ω k i - ω k j) := by
    rw [Fintype.sum_eq_add i j hij (fun l hl => by rw [hvk l hl.1 hl.2]; ring), hvi, hvj]
    ring
  have hQuadratic : ∑ k, ∑ l, ω k l * (v k * v l) = -2 * W := by
    simp only [hRow]
    rw [Fintype.sum_eq_add i j hij (fun k hk => by rw [hvk k hk.1 hk.2, zero_mul]), hvi, hvj,
      hDiag i, hDiag j, hSymm j i, ← hWDef]
    ring
  have hHalf : 0 < (1 - t) / 2 := by linarith
  have hInv : 1 / ((1 - t) / 2) < W := by
    rw [div_lt_iff₀ hHalf, ht₁]
    have hEq : W * ((W + 2) / (2 * W) / 2) = (W + 2) / 4 := by
      have hW0 : W ≠ 0 := by linarith
      field_simp <;> ring
    rw [hEq]
    linarith
  have hi := one_div_le_one_div_of_le hHalf hxi
  have hj := one_div_le_one_div_of_le hHalf hxj
  unfold multiRegularCurvature
  rw [hEntropy, hQuadratic]
  linarith

/-- For nonnegative pair parameters the curvature is nonnegative on the whole open simplex iff
no pair parameter exceeds the binary critical value `2`. -/
theorem multiRegularCurvature_nonneg_iff {ι : Type*} [Fintype ι] {ω : ι → ι → ℝ}
    (hSymm : ∀ i j, ω i j = ω j i) (hDiag : ∀ i, ω i i = 0) (hNonneg : ∀ i j, 0 ≤ ω i j) :
    (∀ x v : ι → ℝ, (∀ k, 0 < x k) → ∑ k, x k = 1 → ∑ k, v k = 0 →
      0 ≤ multiRegularCurvature ω x v) ↔ ∀ i j, ω i j ≤ 2 := by
  classical
  constructor
  · intro hCurvature i j
    by_contra! hLarge
    have hij : i ≠ j := by
      rintro rfl
      rw [hDiag] at hLarge
      linarith
    obtain ⟨x, v, hx, hxSum, hvSum, hNeg⟩ :=
      multiRegularCurvature_neg_of_large_pair hSymm hDiag hij hLarge
    exact (not_lt_of_ge (hCurvature x v hx hxSum hvSum)) hNeg
  · intro hUpper x v hx hxSum hvSum
    have h := multiRegularCurvature_lower_bound (M := 2) (m := 0) hUpper
      (fun i j => by rw [neg_zero]; exact hNonneg i j) hx hxSum hvSum
    norm_num at h
    exact h

end Coelestis.Thermodynamics
