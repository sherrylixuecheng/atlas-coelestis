import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# QD-29 supplement · Strang splitting is third-order locally and second-order globally

**Theory.** For bounded generators `A`, `B`, the symmetric (Strang) split step
`S = e^{A/2} e^{B} e^{A/2}` approximates `e^{A+B}` to third order: with `r = ‖A‖ + ‖B‖`,
`‖S − e^{A+B}‖ ≤ 2 (e^r − 1 − r − r²/2) ≤ r³ e^r / 3`. Taking `n` steps of size `1/n`,
`‖(e^{A/2n} e^{B/n} e^{A/2n})ⁿ − e^{A+B}‖ ≤ r³ e^r / (3 n²)`, and for evolution time `t`,
`‖(e^{tA/2n} e^{tB/n} e^{tA/2n})ⁿ − e^{t(A+B)}‖ ≤ (|t| r)³ e^{|t| r} / (3 n²)`: the global error is
`O(t³/n²)`.

**Setting.** As in QD-29: a complete normed real algebra `R` with `‖1‖ = 1` (for instance
complex matrices with an operator norm), `NormedSpace.exp` its exponential. The generators are
arbitrary elements: for Schrödinger evolution take `A = −iH₁/ħ`, `B = −iH₂/ħ`.

**Assumptions.** None beyond the setting; the bounds hold for every `A`, `B`, every `t` and every
`n ≥ 1` (no smallness of the step and no contractivity of the steps are assumed, unlike QD-29.2).

**Version.** Explicit constant in terms of `‖A‖ + ‖B‖`. The sharper commutator form of the
constant (`‖[A,[A,B]]‖/24 + ‖[B,[B,A]]‖/12`) is **not** proved here.

**Proof sketch.** Write `e^y = T(y) + R(y)` with `T(y) = 1 + y + y²/2`. The degree `≤ 2` parts of
`e^{a} e^{b} e^{a}` and `e^{2a+b}` agree, so the difference is a sum of terms of degree `≥ 3` and
of remainder terms, each bounded by its commutative majorant; the majorants add up exactly to
`2 (e^{2α+β} − T(2α+β))`. Series tails give `‖R(y)‖ ≤ e^{‖y‖} − T(‖y‖) ≤ ‖y‖³ e^{‖y‖}/6`.
Telescoping `Xⁿ − Yⁿ` with `‖X‖, ‖Y‖ ≤ e^{r/n}` gives the `n`-step bound.

**Not covered.** The commutator-form constant, higher-order (Suzuki–Yoshida) formulas, unbounded
generators, and lower bounds showing that the order is sharp.

Catalogue parent QD-29 (the parent note lists Strang splitting as outside its result).
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumDynamics

open NormedSpace Finset

variable {R : Type*} [NormedRing R] [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R]

/-- Remainder of the exponential series after its quadratic Taylor polynomial,
`e^s − 1 − s − s²/2`, the commutative majorant of the local Strang error. -/
noncomputable def expCubicRemainder (s : ℝ) : ℝ := Real.exp s - 1 - s - s ^ 2 / 2

private lemma norm_exp_sub_sum_le (x : R) (k : ℕ) {s : ℝ} (hs : ‖x‖ ≤ s) :
    ‖exp x - ∑ m ∈ range k, ((m.factorial : ℝ)⁻¹) • x ^ m‖ ≤
      Real.exp s - ∑ m ∈ range k, s ^ m / m.factorial := by
  have hS : HasSum (fun m => ((m.factorial : ℝ)⁻¹) • x ^ m) (exp x) :=
    NormedSpace.exp_series_hasSum_exp' x
  have hR : HasSum (fun m => s ^ m / m.factorial) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp s
  have hT := (hasSum_nat_add_iff' k).mpr hS
  have hRT := (hasSum_nat_add_iff' k).mpr hR
  refine hT.norm_le_of_bounded hRT fun m => ?_
  have h0 : 0 ≤ ‖x‖ := norm_nonneg x
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_eq_inv_mul]
  gcongr
  exact (norm_pow_le x _).trans (pow_le_pow_left₀ h0 hs _)

private lemma norm_exp_le (x : R) : ‖exp x‖ ≤ Real.exp ‖x‖ := by
  simpa using norm_exp_sub_sum_le x 0 le_rfl

/-- The quadratic Taylor polynomial `T(y) = 1 + y + y²/2`. -/
private noncomputable def taylor2 (y : R) : R := 1 + y + (2⁻¹ : ℝ) • y ^ 2

private lemma norm_exp_sub_taylor2 (x : R) {s : ℝ} (hs : ‖x‖ ≤ s) :
    ‖exp x - taylor2 x‖ ≤ expCubicRemainder s := by
  have h := norm_exp_sub_sum_le x 3 hs
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.cast_one, inv_one, one_smul,
    pow_zero, pow_one, zero_add, Nat.succ_eq_add_one, mul_one, div_one] at h
  have h2 : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  simp only [h2] at h
  convert h using 2
  · simp only [taylor2]
  · simp only [expCubicRemainder]; ring

omit [CompleteSpace R] in
private lemma norm_half_sq_le (x : R) : ‖(2⁻¹ : ℝ) • x ^ 2‖ ≤ ‖x‖ ^ 2 / 2 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), inv_mul_eq_div]
  gcongr
  exact norm_pow_le x 2

omit [CompleteSpace R] in
private lemma norm_taylor2_le (x : R) : ‖taylor2 x‖ ≤ 1 + ‖x‖ + ‖x‖ ^ 2 / 2 := by
  have := norm_half_sq_le x
  calc ‖taylor2 x‖ ≤ ‖(1 : R) + x‖ + ‖(2⁻¹ : ℝ) • x ^ 2‖ := norm_add_le _ _
    _ ≤ ‖(1 : R)‖ + ‖x‖ + ‖(2⁻¹ : ℝ) • x ^ 2‖ := by gcongr; exact norm_add_le _ _
    _ ≤ 1 + ‖x‖ + ‖x‖ ^ 2 / 2 := by rw [norm_one]; linarith

omit [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R] in
private lemma norm_mul3_le {u v w : R} {p q r : ℝ} (hu : ‖u‖ ≤ p) (hv : ‖v‖ ≤ q) (hw : ‖w‖ ≤ r) :
    ‖u * v * w‖ ≤ p * q * r := by
  have hp : 0 ≤ p := (norm_nonneg u).trans hu
  have hq : 0 ≤ q := (norm_nonneg v).trans hv
  calc ‖u * v * w‖ ≤ ‖u * v‖ * ‖w‖ := norm_mul_le _ _
    _ ≤ (‖u‖ * ‖v‖) * ‖w‖ := by gcongr; exact norm_mul_le _ _
    _ ≤ p * q * r := by gcongr

omit [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R] in
private lemma norm_mul2_le {u v : R} {p q : ℝ} (hu : ‖u‖ ≤ p) (hv : ‖v‖ ≤ q) :
    ‖u * v‖ ≤ p * q := by
  have hp : 0 ≤ p := (norm_nonneg u).trans hu
  calc ‖u * v‖ ≤ ‖u‖ * ‖v‖ := norm_mul_le _ _
    _ ≤ p * q := by gcongr

omit [NormOneClass R] [NormedAlgebra ℝ R] [CompleteSpace R] in
/-- `‖(a + h)(b + k) − ab‖ ≤ α κ + η β + η κ` for `‖a‖ ≤ α`, `‖h‖ ≤ η`, `‖b‖ ≤ β`, `‖k‖ ≤ κ`. -/
private lemma norm_cross_le {a h b k : R} {α η β κ : ℝ} (ha : ‖a‖ ≤ α) (hh : ‖h‖ ≤ η)
    (hb : ‖b‖ ≤ β) (hk : ‖k‖ ≤ κ) :
    ‖(a + h) * (b + k) - a * b‖ ≤ α * κ + η * β + η * κ := by
  have e : (a + h) * (b + k) - a * b = a * k + h * b + h * k := by noncomm_ring
  rw [e]
  calc ‖a * k + h * b + h * k‖ ≤ ‖a * k‖ + ‖h * b‖ + ‖h * k‖ := norm_add₃_le
    _ ≤ α * κ + η * β + η * κ := by
      gcongr
      · exact norm_mul2_le ha hk
      · exact norm_mul2_le hh hb
      · exact norm_mul2_le hh hk

/-- **Local Strang error with the exact majorant.** For all `a`, `b`,
`‖e^{a} e^{b} e^{a} − e^{a+b+a}‖ ≤ 2 (e^{s} − 1 − s − s²/2)` with `s = 2‖a‖ + ‖b‖`. -/
theorem strang_local_error_exact (a b : R) :
    ‖exp a * exp b * exp a - exp (a + b + a)‖ ≤
      2 * expCubicRemainder (2 * ‖a‖ + ‖b‖) := by
  set α := ‖a‖
  set β := ‖b‖
  set x := a + b + a
  have hx : ‖x‖ ≤ 2 * α + β := by
    calc ‖x‖ ≤ ‖a + b‖ + ‖a‖ := norm_add_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖a‖ := by gcongr; exact norm_add_le _ _
      _ = 2 * α + β := by ring
  -- abbreviations
  set ha2 := (2⁻¹ : ℝ) • a ^ 2
  set hb2 := (2⁻¹ : ℝ) • b ^ 2
  have hTa : taylor2 a = 1 + (a + ha2) := by simp only [taylor2, ha2]; abel
  have hTb : taylor2 b = 1 + (b + hb2) := by simp only [taylor2, hb2]; abel
  -- the algebraic decomposition
  have hdecomp : exp a * exp b * exp a - exp x =
      (((a + ha2) * (b + hb2) - a * b) + ((a + ha2) * (a + ha2) - a * a) +
          ((b + hb2) * (a + ha2) - b * a) + (a + ha2) * (b + hb2) * (a + ha2)) +
        ((exp a - taylor2 a) * exp b * exp a + taylor2 a * (exp b - taylor2 b) * exp a +
          taylor2 a * taylor2 b * (exp a - taylor2 a)) -
        (exp x - taylor2 x) := by
    have hTx : taylor2 x = 1 + x + (2⁻¹ : ℝ) • x ^ 2 := rfl
    have hsq : (2⁻¹ : ℝ) • x ^ 2 = ha2 + ha2 + hb2 + (a ^ 2 + a * b + b * a) := by
      have hx2 : x ^ 2 = (a ^ 2 + a ^ 2) + (a ^ 2 + a ^ 2) + b ^ 2 +
          ((a * b + b * a) + (a * b + b * a)) := by
        simp only [x]; noncomm_ring
      rw [hx2]
      simp only [ha2, hb2]
      module
    rw [hTx, hsq, hTa, hTb]
    simp only [x]
    noncomm_ring
  -- norm bounds
  have hηa : ‖ha2‖ ≤ α ^ 2 / 2 := norm_half_sq_le a
  have hηb : ‖hb2‖ ≤ β ^ 2 / 2 := norm_half_sq_le b
  have hY1 : ‖a + ha2‖ ≤ α + α ^ 2 / 2 := (norm_add_le _ _).trans (by gcongr)
  have hY2 : ‖b + hb2‖ ≤ β + β ^ 2 / 2 := (norm_add_le _ _).trans (by gcongr)
  have h12 := norm_cross_le (le_refl α) hηa (le_refl β) hηb
  have h11 := norm_cross_le (le_refl α) hηa (le_refl α) hηa
  have h21 := norm_cross_le (le_refl β) hηb (le_refl α) hηa
  have h121 := norm_mul3_le hY1 hY2 hY1
  have hEa := norm_exp_le a
  have hEb := norm_exp_le b
  have hRa := norm_exp_sub_taylor2 a (le_refl α)
  have hRb := norm_exp_sub_taylor2 b (le_refl β)
  have hRx := norm_exp_sub_taylor2 x hx
  have hTa' := norm_taylor2_le a
  have hTb' := norm_taylor2_le b
  have r1 := norm_mul3_le hRa hEb hEa
  have r2 := norm_mul3_le hTa' hRb hEa
  have r3 := norm_mul3_le hTa' hTb' hRa
  rw [hdecomp]
  have hsum : ‖(((a + ha2) * (b + hb2) - a * b) + ((a + ha2) * (a + ha2) - a * a) +
          ((b + hb2) * (a + ha2) - b * a) + (a + ha2) * (b + hb2) * (a + ha2)) +
        ((exp a - taylor2 a) * exp b * exp a + taylor2 a * (exp b - taylor2 b) * exp a +
          taylor2 a * taylor2 b * (exp a - taylor2 a)) -
        (exp x - taylor2 x)‖ ≤ (‖(a + ha2) * (b + hb2) - a * b‖ + ‖(a + ha2) * (a + ha2) - a * a‖ +
          ‖(b + hb2) * (a + ha2) - b * a‖ + ‖(a + ha2) * (b + hb2) * (a + ha2)‖) +
        (‖(exp a - taylor2 a) * exp b * exp a‖ + ‖taylor2 a * (exp b - taylor2 b) * exp a‖ +
          ‖taylor2 a * taylor2 b * (exp a - taylor2 a)‖) + ‖exp x - taylor2 x‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        · refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
        · exact norm_add₃_le
  refine hsum.trans ?_
  -- the commutative majorants add up to `2 (e^{2α+β} − T(2α+β))`
  have hexp : Real.exp (2 * α + β) = Real.exp α * Real.exp β * Real.exp α := by
    rw [show 2 * α + β = α + β + α by ring, Real.exp_add, Real.exp_add]
  have hid : (α * (β ^ 2 / 2) + α ^ 2 / 2 * β + α ^ 2 / 2 * (β ^ 2 / 2)) +
      (α * (α ^ 2 / 2) + α ^ 2 / 2 * α + α ^ 2 / 2 * (α ^ 2 / 2)) +
      (β * (α ^ 2 / 2) + β ^ 2 / 2 * α + β ^ 2 / 2 * (α ^ 2 / 2)) +
      (α + α ^ 2 / 2) * (β + β ^ 2 / 2) * (α + α ^ 2 / 2) +
      (expCubicRemainder α * Real.exp β * Real.exp α +
        (1 + α + α ^ 2 / 2) * expCubicRemainder β * Real.exp α +
        (1 + α + α ^ 2 / 2) * (1 + β + β ^ 2 / 2) * expCubicRemainder α) +
      expCubicRemainder (2 * α + β) = 2 * expCubicRemainder (2 * α + β) := by
    simp only [expCubicRemainder]
    rw [hexp]
    ring
  rw [← hid]
  gcongr

private lemma expCubicRemainder_le {s : ℝ} (hs : 0 ≤ s) :
    expCubicRemainder s ≤ s ^ 3 * Real.exp s / 6 := by
  have hR : HasSum (fun m => s ^ m / m.factorial) (Real.exp s) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp s
  have hT := (hasSum_nat_add_iff' 3).mpr hR
  have hG := hR.mul_left (s ^ 3 / 6)
  have hle := hasSum_le (fun m => ?_) hT hG
  · have e : Real.exp s - ∑ i ∈ range 3, s ^ i / i.factorial = expCubicRemainder s := by
      simp only [expCubicRemainder, sum_range_succ, sum_range_zero, Nat.factorial]
      norm_num; ring
    rw [e] at hle
    linarith
  · have hfac : (6 : ℝ) * m.factorial ≤ (m + 3).factorial := by
      have h : 6 * m.factorial ≤ (m + 3).factorial := by
        have hf : (m + 3).factorial = (m + 3) * (m + 2) * (m + 1) * m.factorial := by
          simp only [Nat.factorial_succ]; ring
        rw [hf]
        exact Nat.mul_le_mul_right _ (le_trans (by norm_num : 6 ≤ 3 * 2 * 1)
          (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)))
      exact_mod_cast h
    have hm : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
    calc s ^ (m + 3) / ((m + 3).factorial : ℝ) ≤ s ^ (m + 3) / (6 * m.factorial) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = s ^ 3 / 6 * (s ^ m / m.factorial) := by rw [pow_add]; field_simp

omit [NormedAlgebra ℝ R] [CompleteSpace R] in
private lemma norm_pow_sub_pow_le (X Y : R) {M : ℝ} (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M) (n : ℕ) :
    ‖X ^ (n + 1) - Y ^ (n + 1)‖ ≤ (n + 1) * M ^ n * ‖X - Y‖ := by
  have hM : 0 ≤ M := (norm_nonneg X).trans hX
  induction n with
  | zero => simp
  | succ k ih =>
    have e : X ^ (k + 1 + 1) - Y ^ (k + 1 + 1) =
        X * (X ^ (k + 1) - Y ^ (k + 1)) + (X - Y) * Y ^ (k + 1) := by
      rw [pow_succ' X (k + 1), pow_succ' Y (k + 1)]; noncomm_ring
    have hYp : ‖Y ^ (k + 1)‖ ≤ M ^ (k + 1) :=
      (norm_pow_le Y _).trans (pow_le_pow_left₀ (norm_nonneg Y) hY _)
    rw [e]
    calc ‖X * (X ^ (k + 1) - Y ^ (k + 1)) + (X - Y) * Y ^ (k + 1)‖
        ≤ M * ((k + 1) * M ^ k * ‖X - Y‖) + ‖X - Y‖ * M ^ (k + 1) :=
          (norm_add_le _ _).trans (add_le_add (norm_mul2_le hX ih) (norm_mul2_le le_rfl hYp))
      _ = ((k + 1 : ℕ) + 1) * M ^ (k + 1) * ‖X - Y‖ := by push_cast; ring

omit [NormOneClass R] in
private lemma exp_natCast_smul (z : R) (m : ℕ) : exp ((m : ℝ) • z) = exp z ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hc : Commute ((k : ℝ) • z) z := (Commute.refl z).smul_left _
    rw [Nat.cast_succ, add_smul, one_smul, pow_succ, ← ih]
    exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hc
      ((NormedSpace.expSeries_radius_eq_top ℝ R).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℝ R).symm ▸ edist_lt_top _ _)

/-- **Local Strang error.** With `r = ‖A‖ + ‖B‖`,
`‖e^{A/2} e^{B} e^{A/2} − e^{A+B}‖ ≤ 2 (e^r − 1 − r − r²/2) ≤ r³ e^r / 3`. -/
theorem strang_local_error (A B : R) :
    ‖exp ((2⁻¹ : ℝ) • A) * exp B * exp ((2⁻¹ : ℝ) • A) - exp (A + B)‖ ≤
        2 * expCubicRemainder (‖A‖ + ‖B‖) ∧
      2 * expCubicRemainder (‖A‖ + ‖B‖) ≤ (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / 3 := by
  have h := strang_local_error_exact ((2⁻¹ : ℝ) • A) B
  have e1 : (2⁻¹ : ℝ) • A + B + (2⁻¹ : ℝ) • A = A + B := by module
  have e2 : 2 * ‖(2⁻¹ : ℝ) • A‖ + ‖B‖ = ‖A‖ + ‖B‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
  rw [e1, e2] at h
  refine ⟨h, ?_⟩
  have := expCubicRemainder_le (add_nonneg (norm_nonneg A) (norm_nonneg B))
  linarith

/-- **Global Strang error.** With `r = ‖A‖ + ‖B‖` and `n ≥ 1` steps,
`‖(e^{A/2n} e^{B/n} e^{A/2n})ⁿ − e^{A+B}‖ ≤ r³ e^r / (3 n²)`. -/
theorem strang_global_error (A B : R) {n : ℕ} (hn : 0 < n) :
    ‖(exp ((2 * n : ℝ)⁻¹ • A) * exp ((n : ℝ)⁻¹ • B) * exp ((2 * n : ℝ)⁻¹ • A)) ^ n -
        exp (A + B)‖ ≤ (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / (3 * n ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hnR : (0 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast hn
  set N : ℝ := ((k + 1 : ℕ) : ℝ) with hN
  set A' := N⁻¹ • A
  set B' := N⁻¹ • B
  set ρ := ‖A'‖ + ‖B'‖
  have hρ : ρ = (‖A‖ + ‖B‖) / N := by
    simp only [ρ, A', B', norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnR]; ring
  have hhalf : (2 * N)⁻¹ • A = (2⁻¹ : ℝ) • A' := by
    simp only [A', smul_smul, mul_inv]
  rw [hhalf]
  set X := exp ((2⁻¹ : ℝ) • A') * exp B' * exp ((2⁻¹ : ℝ) • A')
  set Y := exp (A' + B')
  have hYn : Y ^ (k + 1) = exp (A + B) := by
    rw [← exp_natCast_smul]
    congr 1
    simp only [A', B', ← smul_add, smul_smul, ← hN, mul_inv_cancel₀ hnR.ne', one_smul]
  have hhalfnorm : ‖(2⁻¹ : ℝ) • A'‖ = ‖A'‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; ring
  have hX : ‖X‖ ≤ Real.exp ρ := by
    have := norm_mul3_le (norm_exp_le ((2⁻¹ : ℝ) • A')) (norm_exp_le B')
      (norm_exp_le ((2⁻¹ : ℝ) • A'))
    rw [← Real.exp_add, ← Real.exp_add, hhalfnorm] at this
    convert this using 2; ring
  have hY : ‖Y‖ ≤ Real.exp ρ :=
    (norm_exp_le _).trans (Real.exp_le_exp.mpr (norm_add_le _ _))
  have hloc := strang_local_error A' B'
  have hXY : ‖X - Y‖ ≤ ρ ^ 3 * Real.exp ρ / 3 := hloc.1.trans hloc.2
  rw [← hYn]
  have hpow := norm_pow_sub_pow_le X Y hX hY k
  have hρ0 : 0 ≤ ρ := by positivity
  have hexpk : Real.exp ρ ^ k * Real.exp ρ = Real.exp (‖A‖ + ‖B‖) := by
    rw [← pow_succ, ← Real.exp_natCast_mul, hρ]
    congr 1
    rw [hN]; field_simp
  calc ‖X ^ (k + 1) - Y ^ (k + 1)‖ ≤ (k + 1) * Real.exp ρ ^ k * ‖X - Y‖ := hpow
    _ ≤ (k + 1) * Real.exp ρ ^ k * (ρ ^ 3 * Real.exp ρ / 3) := by gcongr
    _ = (k + 1) * ρ ^ 3 * (Real.exp ρ ^ k * Real.exp ρ) / 3 := by ring
    _ = (‖A‖ + ‖B‖) ^ 3 * Real.exp (‖A‖ + ‖B‖) / (3 * N ^ 2) := by
      rw [hexpk, hρ]
      have hN' : N = k + 1 := by rw [hN]; push_cast; ring
      rw [hN']
      field_simp

/-- **Strang splitting over time `t`.** With `r = ‖A‖ + ‖B‖` and `n ≥ 1` steps,
`‖(e^{tA/2n} e^{tB/n} e^{tA/2n})ⁿ − e^{t(A+B)}‖ ≤ (|t| r)³ e^{|t| r} / (3 n²)`, i.e. `O(t³/n²)`. -/
theorem strang_global_error_time (A B : R) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖(exp ((t / (2 * n)) • A) * exp ((t / n) • B) * exp ((t / (2 * n)) • A)) ^ n -
        exp (t • (A + B))‖ ≤
      (|t| * (‖A‖ + ‖B‖)) ^ 3 * Real.exp (|t| * (‖A‖ + ‖B‖)) / (3 * n ^ 2) := by
  have h := strang_global_error (t • A) (t • B) hn
  have e1 : ∀ c : ℝ, c⁻¹ • t • A = (t / c) • A := fun c => by rw [smul_smul, div_eq_inv_mul]
  have e2 : ∀ c : ℝ, c⁻¹ • t • B = (t / c) • B := fun c => by rw [smul_smul, div_eq_inv_mul]
  have e3 : ‖t • A‖ + ‖t • B‖ = |t| * (‖A‖ + ‖B‖) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs]; ring
  rw [e1, e2, e3, ← smul_add] at h
  exact h

end Coelestis.QuantumDynamics
