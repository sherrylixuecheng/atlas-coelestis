import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# PS-63 · Debye scattering function of the ideal Gaussian chain (proof)

Proofs of the statements in `CoelestisStatements/SoftMatter/DebyeFormFactor.lean`, under the same
names; see that file for the theory, the setting and what is not covered.

Proof sketch:
1. Closed forms of the discrete double sums. Peeling off the last bead gives
   `∑_{k,l≤n} f(|k − l|) = ∑_{k,l<n} f(|k − l|) + 2 ∑_{k<n} f(n − k) + f(0)`. With
   `r = e^{−y}` induction yields
   `(1 − r)² ∑_{k,l<n} r^{|k−l|} = n (1 − r²) − 2 r (1 − rⁿ)` and
   `∑_{k,l<n} |k − l| = (n − 1) n (n + 1)/3`.
2. Long-chain limit. With `r_N = e^{−x/N}` and `a_N = (N + 1)(1 − r_N)`,
   `P_N(x/N) = (1 + r_N)/a_N − 2 r_N (1 − r_N^{N+1})/a_N²`; here `r_N → 1`,
   `r_N^{N+1} = e^{−x − x/N} → e^{−x}` and `a_N → x` (slope of `e^{−u}` at `0`).
3. Discrete Guinier law: termwise derivative of the finite sum, then step 1.
4. Continuum integral: split `∫₀¹ e^{−x|s−t|} dt` at `t = s` and integrate both pieces and then
   the outer integral by the fundamental theorem of calculus.
5. Guinier law and tail: the Taylor bound `|e^{−x} − (1 − x + x²/2 − x³/6)| ≤ 5x⁴/96` for
   `0 < x ≤ 1`, and `x g_D(x) = 2 + 2 (e^{−x} − 1)/x` with `e^{−x} → 0`, `1/x → 0`.

Related catalogue entry PS-36 (radius of gyration); no catalogue id is assigned yet.
Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.SoftMatter

open Filter Topology

/-- Debye function `g_D(x) = 2 (e^{−x} − 1 + x)/x²`, with `x = q² R_g²`.
Lean's division makes the value `0` at `x = 0`; the physical value `1` there is a limit. -/
noncomputable def debyeFunction (x : ℝ) : ℝ := 2 * (Real.exp (-x) - 1 + x) / x ^ 2

/-- Form factor of a discrete ideal Gaussian chain of `N` bonds (`N + 1` beads),
`P_N(y) = (1/(N+1)²) ∑_{k,l=0}^{N} exp(−y |k − l|)` with `y = q² b²/6`. -/
noncomputable def gaussianChainFormFactor (N : ℕ) (y : ℝ) : ℝ :=
  1 / ((N : ℝ) + 1) ^ 2 *
    ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      Real.exp (-y * |(k : ℝ) - (l : ℝ)|)

/- Peeling off the last bead of a double sum over `|k − l|`. -/
private lemma pairSum_succ (f : ℝ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1), f |(k : ℝ) - (l : ℝ)| =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, f |(k : ℝ) - (l : ℝ)| +
        2 * ∑ k ∈ Finset.range n, f ((n : ℝ) - k) + f 0 := by
  have hTail : ∀ k ∈ Finset.range n, f |(k : ℝ) - (n : ℝ)| = f ((n : ℝ) - k) := by
    intro k hk
    have hLe : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hk).le
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
  have hHead : ∀ l ∈ Finset.range n, f |(n : ℝ) - (l : ℝ)| = f ((n : ℝ) - l) := by
    intro l hl
    have hLe : (l : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hl).le
    rw [abs_of_nonneg (by linarith)]
  simp only [Finset.sum_range_succ, Finset.sum_add_distrib, sub_self, abs_zero]
  rw [Finset.sum_congr rfl hTail, Finset.sum_congr rfl hHead]
  ring

/- `(1 − r) ∑_{k<n} r^{n−k} = r − r^{n+1}` with `r = e^{−y}`. -/
private lemma tailSum_exp (y : ℝ) (n : ℕ) :
    (1 - Real.exp (-y)) * ∑ k ∈ Finset.range n, Real.exp (-y * ((n : ℝ) - k)) =
      Real.exp (-y) - Real.exp (-y) ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hShift : ∀ k ∈ Finset.range n,
        Real.exp (-y * (((n + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ))) =
          Real.exp (-y * ((n : ℝ) - k)) := by
      intro k _
      push_cast
      ring_nf
    have hLast : Real.exp (-y * (((n + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ))) =
        Real.exp (-y) ^ (n + 1) := by
      rw [← Real.exp_natCast_mul]
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl hShift, hLast, mul_add, ih]
    ring

/- `(1 − r)² ∑_{k,l<n} r^{|k−l|} = n (1 − r²) − 2 r (1 − rⁿ)` with `r = e^{−y}`. -/
private lemma pairSum_exp (y : ℝ) (n : ℕ) :
    (1 - Real.exp (-y)) ^ 2 * ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        Real.exp (-y * |(k : ℝ) - (l : ℝ)|) =
      n * (1 - Real.exp (-y) ^ 2) - 2 * Real.exp (-y) * (1 - Real.exp (-y) ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hStep := pairSum_succ (fun d => Real.exp (-y * d)) n
    beta_reduce at hStep
    rw [hStep, mul_zero, Real.exp_zero]
    push_cast
    linear_combination ih + 2 * (1 - Real.exp (-y)) * tailSum_exp y n

/- `∑_{k<n} (n − k) = n (n + 1)/2`. -/
private lemma tailSum_lin (n : ℕ) :
    ∑ k ∈ Finset.range n, ((n : ℝ) - k) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hShift : ∀ k ∈ Finset.range n,
        (((n + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) = (n : ℝ) - k := by
      intro k _
      push_cast
      ring
    rw [Finset.sum_congr rfl hShift, ih]
    push_cast
    ring

/- `∑_{k,l<n} |k − l| = (n − 1) n (n + 1)/3`. -/
private lemma pairSum_abs (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, |(k : ℝ) - (l : ℝ)| =
      ((n : ℝ) - 1) * n * (n + 1) / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hStep := pairSum_succ (fun d => d) n
    beta_reduce at hStep
    rw [hStep, ih, tailSum_lin]
    push_cast
    ring

/-- Continuum Gaussian chain: the Debye function is the double integral
`∫₀¹ ∫₀¹ exp(−x |s − t|) dt ds` for `x > 0`. -/
theorem debyeFunction_eq_integral (x : ℝ) (hPos : 0 < x) :
    (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Real.exp (-x * |s - t|)) = debyeFunction x := by
  have hx : x ≠ 0 := hPos.ne'
  have hInner : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      (∫ t in (0 : ℝ)..1, Real.exp (-x * |s - t|)) =
        (2 - Real.exp (-x * s) - Real.exp (-x * (1 - s))) / x := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hCont : Continuous (fun t : ℝ => Real.exp (-x * |s - t|)) := by fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := s)
      (hCont.intervalIntegrable 0 s) (hCont.intervalIntegrable s 1)]
    have hLeft : (∫ t in (0 : ℝ)..s, Real.exp (-x * |s - t|)) =
        ∫ t in (0 : ℝ)..s, Real.exp (-x * (s - t)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs.1] at ht
      rw [abs_of_nonneg (by linarith [ht.2])]
    have hRight : (∫ t in s..1, Real.exp (-x * |s - t|)) =
        ∫ t in s..1, Real.exp (-x * (t - s)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hs.2] at ht
      rw [abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    have hLeftVal : (∫ t in (0 : ℝ)..s, Real.exp (-x * (s - t))) =
        Real.exp (-x * (s - s)) / x - Real.exp (-x * (s - 0)) / x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => Real.exp (-x * (s - t)) / x) (fun t _ => ?_)
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-x * (s - t))).intervalIntegrable _ _)
      have hD := ((((hasDerivAt_id' t).const_sub s).const_mul (-x)).exp).div_const x
      convert hD using 1
      field_simp
    have hRightVal : (∫ t in s..1, Real.exp (-x * (t - s))) =
        -Real.exp (-x * (1 - s)) / x - -Real.exp (-x * (s - s)) / x := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -Real.exp (-x * (t - s)) / x) (fun t _ => ?_)
        ((by fun_prop : Continuous fun t : ℝ => Real.exp (-x * (t - s))).intervalIntegrable _ _)
      have hD := ((((hasDerivAt_id' t).sub_const s).const_mul (-x)).exp.neg).div_const x
      convert hD using 1
      field_simp
    rw [hLeft, hRight, hLeftVal, hRightVal]
    simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hInner]
  have hOuter : (∫ s in (0 : ℝ)..1, (2 - Real.exp (-x * s) - Real.exp (-x * (1 - s))) / x) =
      (2 * 1 + Real.exp (-x * 1) / x - Real.exp (-x * (1 - 1)) / x) / x -
        (2 * 0 + Real.exp (-x * 0) / x - Real.exp (-x * (1 - 0)) / x) / x := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => (2 * s + Real.exp (-x * s) / x - Real.exp (-x * (1 - s)) / x) / x)
      (fun s _ => ?_)
      ((by fun_prop : Continuous fun s : ℝ =>
        (2 - Real.exp (-x * s) - Real.exp (-x * (1 - s))) / x).intervalIntegrable _ _)
    have hA := (hasDerivAt_id' s).const_mul 2
    have hB := (((hasDerivAt_id' s).const_mul (-x)).exp).div_const x
    have hC := ((((hasDerivAt_id' s).const_sub 1).const_mul (-x)).exp).div_const x
    have hD := ((hA.add hB).sub hC).div_const x
    convert hD using 1
    field_simp
    ring
  rw [hOuter]
  unfold debyeFunction
  simp only [sub_self, mul_zero, mul_one, sub_zero, Real.exp_zero]
  field_simp
  ring

/-- The discrete Gaussian-chain form factor at `y = x/N` tends to the Debye function as the
number of bonds `N` grows at fixed `x = q² N b²/6 > 0`. -/
theorem gaussianChainFormFactor_tendsto_debye (x : ℝ) (hPos : 0 < x) :
    Tendsto (fun N : ℕ => gaussianChainFormFactor N (x / N)) atTop (𝓝 (debyeFunction x)) := by
  have hx : x ≠ 0 := hPos.ne'
  have hu : Tendsto (fun N : ℕ => x / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat x
  -- `r_N = e^{−x/N} → 1`
  have hr : Tendsto (fun N : ℕ => Real.exp (-(x / N))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto _).comp hu.neg
  -- `r_N^{N+1} → e^{−x}`
  have hpow : Tendsto (fun N : ℕ => Real.exp (-(x / N)) ^ (N + 1)) atTop
      (𝓝 (Real.exp (-x))) := by
    have hLim : Tendsto (fun N : ℕ => Real.exp (-x + -(x / N))) atTop
        (𝓝 (Real.exp (-x))) := by
      simpa [Function.comp_def] using
        (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.add hu.neg)
    refine hLim.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
    ring
  -- `a_N = (N + 1)(1 − r_N) → x`
  have ha : Tendsto (fun N : ℕ => ((N : ℝ) + 1) * (1 - Real.exp (-(x / N)))) atTop (𝓝 x) := by
    have hD : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-1) 0 := by
      simpa using (hasDerivAt_neg' (0 : ℝ)).exp
    have hu' : Tendsto (fun N : ℕ => x / (N : ℝ)) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨hu, (eventually_ge_atTop 1).mono fun N hN =>
          Set.mem_Ioi.mpr (div_pos hPos (Nat.cast_pos.mpr hN))⟩
    have hSlope := hD.tendsto_slope_zero_right.comp hu'
    have hFac : Tendsto (fun N : ℕ => ((N : ℝ) + 1) / N) atTop (𝓝 1) := by
      have hLim : Tendsto (fun N : ℕ => 1 + 1 / (N : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at hLim
      refine hLim.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
      have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp
    have hLim := ((hFac.mul (tendsto_const_nhds (x := x))).mul hSlope).neg
    rw [show -(1 * x * -1) = x by ring] at hLim
    refine hLim.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
    have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp, smul_eq_mul, zero_add, neg_zero, Real.exp_zero]
    field_simp
    ring
  -- assemble the closed form
  have hLim : Tendsto (fun N : ℕ =>
      (1 + Real.exp (-(x / N))) / (((N : ℝ) + 1) * (1 - Real.exp (-(x / N)))) -
        2 * Real.exp (-(x / N)) * (1 - Real.exp (-(x / N)) ^ (N + 1)) /
          (((N : ℝ) + 1) * (1 - Real.exp (-(x / N)))) ^ 2) atTop
      (𝓝 ((1 + 1) / x - 2 * 1 * (1 - Real.exp (-x)) / x ^ 2)) :=
    ((tendsto_const_nhds.add hr).div ha hx).sub
      (((tendsto_const_nhds.mul hr).mul (tendsto_const_nhds.sub hpow)).div (ha.pow 2)
        (pow_ne_zero 2 hx))
  have hVal : (1 + 1) / x - 2 * 1 * (1 - Real.exp (-x)) / x ^ 2 = debyeFunction x := by
    unfold debyeFunction
    field_simp
    ring
  rw [hVal] at hLim
  refine hLim.congr' ((eventually_ge_atTop 1).mono fun N hN => ?_)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hr1 : Real.exp (-(x / N)) < 1 := Real.exp_lt_one_iff.mpr (by
    have := div_pos hPos hNpos
    linarith)
  have h1r : 1 - Real.exp (-(x / N)) ≠ 0 := by linarith
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hKey := pairSum_exp (x / N) (N + 1)
  push_cast at hKey
  have hSum : ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
      Real.exp (-(x / N) * |(k : ℝ) - (l : ℝ)|) =
        (((N : ℝ) + 1) * (1 - Real.exp (-(x / N)) ^ 2) -
          2 * Real.exp (-(x / N)) * (1 - Real.exp (-(x / N)) ^ (N + 1))) /
            (1 - Real.exp (-(x / N))) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 h1r), mul_comm]
    exact hKey
  unfold gaussianChainFormFactor
  dsimp only
  rw [hSum]
  field_simp
  ring

/-- Exact discrete Guinier law: the slope of `P_N` at `y = 0` is `−N (N + 2)/(3 (N + 1))`,
which is `−⟨R_g²⟩/3` per unit `q²` when `y = q² b²/6`. -/
theorem hasDerivAt_gaussianChainFormFactor_zero (N : ℕ) :
    HasDerivAt (gaussianChainFormFactor N)
      (-((N : ℝ) * ((N : ℝ) + 2)) / (3 * ((N : ℝ) + 1))) 0 := by
  have hTerm : ∀ c : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-y * c))
      (Real.exp (-0 * c) * (-1 * c)) 0 :=
    fun c => ((hasDerivAt_neg' (0 : ℝ)).mul_const c).exp
  have hSum : HasDerivAt (fun y : ℝ => ∑ k ∈ Finset.range (N + 1),
      ∑ l ∈ Finset.range (N + 1), Real.exp (-y * |(k : ℝ) - (l : ℝ)|))
      (∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        Real.exp (-0 * |(k : ℝ) - (l : ℝ)|) * (-1 * |(k : ℝ) - (l : ℝ)|)) 0 :=
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun l _ => hTerm _
  have hFun : gaussianChainFormFactor N = fun y : ℝ => 1 / ((N : ℝ) + 1) ^ 2 *
      ∑ k ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        Real.exp (-y * |(k : ℝ) - (l : ℝ)|) := rfl
  rw [hFun]
  convert hSum.const_mul (1 / ((N : ℝ) + 1) ^ 2) using 1
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, neg_one_mul, Finset.sum_neg_distrib]
  rw [pairSum_abs]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- Guinier law for the Debye function: `(1 − g_D(x))/x → 1/3` as `x → 0⁺`. -/
theorem debyeFunction_guinier :
    Tendsto (fun x : ℝ => (1 - debyeFunction x) / x) (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hBound : ∀ x : ℝ, 0 < x → x ≤ 1 →
      |(1 - debyeFunction x) / x - 1 / 3| ≤ 5 / 48 * x := by
    intro x hx hx1
    have hExp := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_pos hx]; exact hx1)
      (n := 4) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg,
      abs_of_pos hx] at hExp
    norm_num at hExp
    set R := Real.exp (-x) - (1 - x + x ^ 2 / 2 - x ^ 3 / 6) with hR
    have hRb : |R| ≤ x ^ 4 * (5 / 96) := by
      rw [hR]
      convert hExp using 2
      ring
    have hKey : (1 - debyeFunction x) / x - 1 / 3 = -(2 * R) / x ^ 3 := by
      unfold debyeFunction
      rw [hR]
      field_simp
      ring
    rw [hKey, abs_div, abs_neg, abs_mul, abs_two, abs_of_pos (by positivity : (0 : ℝ) < x ^ 3),
      div_le_iff₀ (by positivity)]
    nlinarith [hRb]
  rw [← tendsto_sub_nhds_zero_iff]
  have hLin : Tendsto (fun x : ℝ => 5 / 48 * x) (𝓝[>] 0) (𝓝 0) := by
    have hC : Tendsto (fun x : ℝ => 5 / 48 * x) (𝓝 0) (𝓝 (5 / 48 * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at hC
    exact tendsto_nhdsWithin_of_tendsto_nhds hC
  refine squeeze_zero_norm' ?_ hLin
  have hEv : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
    Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hEv] with x hxI
  rw [Real.norm_eq_abs]
  exact hBound x hxI.1 hxI.2.le

/-- Large-`q` tail of the Debye function: `x g_D(x) → 2` as `x → ∞`. -/
theorem debyeFunction_mul_tendsto_two :
    Tendsto (fun x : ℝ => x * debyeFunction x) atTop (𝓝 2) := by
  have hLim : Tendsto (fun x : ℝ => 2 + 2 * (Real.exp (-x) - 1) * x⁻¹) atTop
      (𝓝 (2 + 2 * (0 - 1) * 0)) :=
    tendsto_const_nhds.add
      ((tendsto_const_nhds.mul (Real.tendsto_exp_neg_atTop_nhds_zero.sub tendsto_const_nhds)).mul
        tendsto_inv_atTop_zero)
  rw [show (2 : ℝ) + 2 * (0 - 1) * 0 = 2 by ring] at hLim
  refine hLim.congr' ((eventually_gt_atTop 0).mono fun x hx => ?_)
  have hx0 : x ≠ 0 := hx.ne'
  unfold debyeFunction
  field_simp
  ring

end Coelestis.SoftMatter
