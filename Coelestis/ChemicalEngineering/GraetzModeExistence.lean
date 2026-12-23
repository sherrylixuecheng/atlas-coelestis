import Mathlib

/-!
# CE-16 · Existence of the positive first Graetz mode (part of CE-10)

Theory. The radial Graetz eigenproblem for fully developed Hagen–Poiseuille flow in a
circular tube with uniform wall temperature: find `q > 0` and `R` on `[0,1]` with
`(r R')' = −q r (1 − r²) R`, regular at the axis (flux `J = r R'` vanishes at `r = 0`),
`R(1) = 0`, and `R > 0` on `(0,1)`. Here `q = λ₀²` is the first eigenvalue, and
`r (1 − r²)` is the radial weight `graetzRadialWeight` of `GraetzSturmOrthogonality`
written inline so that this file imports only Mathlib.

Setting and assumptions. Dimensionless radius `r ∈ [0,1]`; no physical hypotheses beyond the
equation itself. The mode is built as `R(r) = Y(r²)` with the entire series
`Y(x) = ∑ a_j x^j`, `a_0 = 1`, `a_{-1} = 0`, `4 (j+1)² a_{j+1} = −q (a_j − a_{j−1})`, and
`J(r) = 2 Z(r²)` with `Z(x) = ∑ j a_j x^j = x Y'(x)`.

Proof sketch.
* `|a_j| ≤ c^j / j!` whenever `c ≥ 1` and `|q| ≤ 4c`, so `Y` and `Z` are entire, jointly
  continuous in `(q, x)`, and termwise differentiable; the recurrence gives
  `Z' = −(q/4)(1 − x) Y`.
* `Y(1; 0) = 1 > 0`, and `Y(1; 16) < 0` from twelve exact coefficients plus a geometric
  tail bound.
* `q*` is the least `q ∈ [0,16]` for which `Y(·; q)` has a nonpositive value on `[0,1]`
  (the projection of a compact set). Below `q*` the profile is positive, so `Y(·; q*) ≥ 0`.
  An interior zero would be a local minimum, so `Y = Z = 0` there; the energy
  `(Y² + Z²) e^{Lx}` is nondecreasing on `[ε, x₁]`, which forces `Y(ε) = 0` for small `ε`,
  contradicting `Y(0) = 1`. Hence the zero is at `x = 1` and `Y(·; q*) > 0` on `(0,1)`.

Catalogue id: CE-16 (existence step of the first Graetz mode, part of CE-10).

Not covered: uniqueness or simplicity of the first eigenvalue, the higher modes,
completeness of the eigenfunctions, the series solution of the full Graetz problem in
the axial variable, and the numerical value of `q` beyond `0 < q < 16`
(the enclosure `3.6565 < q/2 < 3.657` is `graetz_nusselt_enclosure` in
`GraetzNusseltEnclosure`).
-/

set_option autoImplicit false
open Set Nat

namespace Coelestis.ChemicalEngineering

/-- Coefficients of the Graetz series `R = ∑ a_j r^(2j)`. -/
noncomputable def graetzCoeff (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => -q / 4
  | (n + 2) => -q * (graetzCoeff q (n + 1) - graetzCoeff q n) / (4 * ((n : ℝ) + 2) ^ 2)

theorem graetzCoeff_bound (q c : ℝ) (hc : 1 ≤ c) (hq : |q| ≤ 4 * c) (n : ℕ) :
    |graetzCoeff q n| ≤ c ^ n / (n ! : ℝ) := by
  have key : ∀ n, |graetzCoeff q n| ≤ c ^ n / (n ! : ℝ) ∧
      |graetzCoeff q (n+1)| ≤ c ^ (n+1) / ((n+1) ! : ℝ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp [graetzCoeff], ?_⟩
      simp only [graetzCoeff, zero_add, pow_one, factorial_one, cast_one, div_one]
      rw [abs_div, abs_neg]; norm_num; linarith
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨h0, h1⟩ := ih
      have hG : (0:ℝ) < (n ! : ℝ) := by exact_mod_cast factorial_pos n
      have hf1 : ((n+1) ! : ℝ) = (n+1) * n ! := by push_cast [factorial_succ]; ring
      have hf2 : ((n+1+1) ! : ℝ) = (n+2) * ((n+1) * n !) := by
        push_cast [factorial_succ]; ring
      rw [hf1] at h1
      show |-q * (graetzCoeff q (n + 1) - graetzCoeff q n) / (4 * ((n : ℝ) + 2) ^ 2)| ≤ _
      rw [hf2, abs_div, abs_mul, abs_neg]
      have hd : (0:ℝ) < 4 * ((n:ℝ) + 2) ^ 2 := by positivity
      rw [abs_of_pos hd, div_le_div_iff₀ hd (by positivity)]
      have hsub : |graetzCoeff q (n + 1) - graetzCoeff q n| ≤
          c ^ (n+1) / ((n+1) * n !) + c ^ n / n ! :=
        (abs_sub _ _).trans (add_le_add h1 h0)
      have hc0 : (0:ℝ) ≤ c := by linarith
      have hpn : (0:ℝ) ≤ c ^ n := pow_nonneg hc0 n
      have e : c ^ (n+1) / ((n+1) * n !) + c ^ n / n ! =
          c ^ n * (c + n + 1) / ((n+1) * n !) := by
        field_simp; ring
      rw [e] at hsub
      calc |q| * |graetzCoeff q (n + 1) - graetzCoeff q n| * ((n + 2) * ((n + 1) * n !))
          ≤ (4 * c) * (c ^ n * (c + n + 1) / ((n+1) * n !)) * ((n + 2) * ((n + 1) * n !)) := by
            gcongr
        _ = 4 * c * c ^ n * (c + n + 1) * (n+2) := by field_simp
        _ ≤ c ^ (n + 1 + 1) * (4 * ((n:ℝ) + 2) ^ 2) := by
            have : c + n + 1 ≤ c * (n + 2) := by nlinarith
            have h4 : 0 ≤ 4 * c * c ^ n * (n+2) := by positivity
            calc 4 * c * c ^ n * (c + n + 1) * (n+2) = (4 * c * c ^ n * (n+2)) * (c + n + 1) := by ring
              _ ≤ (4 * c * c ^ n * (n+2)) * (c * (n + 2)) := by gcongr
              _ = _ := by ring
  exact (key n).1

theorem graetzCoeff_continuous (n : ℕ) : Continuous fun q => graetzCoeff q n := by
  have key : ∀ n, Continuous (fun q => graetzCoeff q n) ∧ Continuous (fun q => graetzCoeff q (n+1)) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [graetzCoeff]; fun_prop, by simp [graetzCoeff]; fun_prop⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have h := ih.2.sub ih.1
      show Continuous fun q => -q * (graetzCoeff q (n + 1) - graetzCoeff q n) / (4 * ((n : ℝ) + 2) ^ 2)
      exact (continuous_neg.mul h).div_const _
  exact (key n).1

theorem graetzCoeff_zero_q (n : ℕ) : graetzCoeff 0 n = if n = 0 then 1 else 0 := by
  have key : ∀ n, graetzCoeff 0 (n+1) = 0 := by
    intro n
    cases n with
    | zero => simp [graetzCoeff]
    | succ n => simp [graetzCoeff]
  cases n with
  | zero => simp [graetzCoeff]
  | succ n => simp [key]

theorem graetz_summable_of_abs_le_exp (f : ℕ → ℝ) (K : ℝ) (hf : ∀ j, |f j| ≤ K ^ j / (j ! : ℝ)) :
    Summable f :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial K) (fun j => by
    rw [Real.norm_eq_abs]; exact hf j)

theorem graetz_powerSeries_term_summable (b : ℕ → ℝ) (K : ℝ)
    (hb : ∀ j, |b j| ≤ K ^ j / (j ! : ℝ)) (x : ℝ) :
    Summable fun j => b j * x ^ j := by
  refine graetz_summable_of_abs_le_exp _ (K * |x|) (fun j => ?_)
  rw [abs_mul, abs_pow, mul_pow]
  have := hb j
  calc |b j| * |x| ^ j ≤ K ^ j / (j ! : ℝ) * |x| ^ j := by gcongr
    _ = _ := by ring

theorem graetz_natCast_le_two_pow (j : ℕ) : (j : ℝ) ≤ 2 ^ j := by
  exact_mod_cast (Nat.lt_two_pow_self).le

theorem graetz_powerSeries_deriv_term_bound (b : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ j, |b j| ≤ K ^ j / (j ! : ℝ)) (j : ℕ) (y X : ℝ) (hX1 : 1 ≤ X) (hy : |y| ≤ X) :
    |(j : ℝ) * b j * y ^ (j - 1)| ≤ (2 * K * X) ^ j / (j ! : ℝ) := by
  rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast]
  have hpow : |y| ^ (j - 1) ≤ X ^ j :=
    (pow_le_pow_left₀ (abs_nonneg y) hy _).trans (pow_le_pow_right₀ hX1 (Nat.sub_le j 1))
  have h2 := graetz_natCast_le_two_pow j
  calc (j : ℝ) * |b j| * |y| ^ (j - 1) ≤ 2 ^ j * (K ^ j / (j ! : ℝ)) * X ^ j := by
        gcongr
        exact hb j
    _ = _ := by rw [mul_pow, mul_pow]; ring

theorem graetz_powerSeries_deriv_summable (b : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ j, |b j| ≤ K ^ j / (j ! : ℝ)) (x : ℝ) :
    Summable fun j : ℕ => (j : ℝ) * b j * x ^ (j - 1) :=
  graetz_summable_of_abs_le_exp _ _ (fun j => graetz_powerSeries_deriv_term_bound b K hK hb j x (|x| + 1)
    (by linarith [abs_nonneg x]) (by linarith))

theorem graetz_powerSeries_hasDerivAt (b : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ j, |b j| ≤ K ^ j / (j ! : ℝ)) (x : ℝ) :
    HasDerivAt (fun y => ∑' j, b j * y ^ j) (∑' j : ℕ, (j : ℝ) * b j * x ^ (j - 1)) x := by
  set X := |x| + 1 with hX
  have hX1 : 1 ≤ X := by have := abs_nonneg x; linarith
  refine hasDerivAt_tsum_of_isPreconnected (u := fun j => (2 * K * X) ^ j / (j ! : ℝ))
    (g := fun j y => b j * y ^ j) (g' := fun j y => (j : ℝ) * b j * y ^ (j - 1))
    (t := Ioo (-X) X) (y₀ := 0) (Real.summable_pow_div_factorial _) isOpen_Ioo
    isPreconnected_Ioo (fun j y _ => ?_) (fun j y hy => ?_) (by constructor <;> linarith)
    (graetz_powerSeries_term_summable b K hb 0) ?_
  · have := (hasDerivAt_pow j y).const_mul (b j)
    convert this using 1; ring
  · rw [Real.norm_eq_abs]
    exact graetz_powerSeries_deriv_term_bound b K hK hb j y X hX1 (abs_lt.mpr hy).le
  · constructor <;> linarith [neg_abs_le x, le_abs_self x]

theorem graetzCoeff_bound' (q : ℝ) (n : ℕ) :
    |graetzCoeff q n| ≤ (1 + |q|) ^ n / (n ! : ℝ) :=
  graetzCoeff_bound q (1 + |q|) (by linarith [abs_nonneg q]) (by linarith [abs_nonneg q]) n

theorem graetzCoeff_mul_bound (q : ℝ) (n : ℕ) :
    |(n : ℝ) * graetzCoeff q n| ≤ (2 * (1 + |q|)) ^ n / (n ! : ℝ) := by
  rw [abs_mul, Nat.abs_cast, mul_pow, mul_div_assoc]
  exact mul_le_mul (graetz_natCast_le_two_pow n) (graetzCoeff_bound' q n) (abs_nonneg _) (by positivity)

/-- The Graetz series `Y(x) = ∑ a_j x^j`, so that `R(r) = Y(r²)`. -/
noncomputable def graetzSeries (q x : ℝ) : ℝ := ∑' j, graetzCoeff q j * x ^ j

/-- The flux series `Z(x) = ∑ j a_j x^j = x Y'(x)`. -/
noncomputable def graetzSeriesFlux (q x : ℝ) : ℝ := ∑' j : ℕ, ((j : ℝ) * graetzCoeff q j) * x ^ j

/-- The termwise derivative `Y'(x) = ∑ j a_j x^(j-1)`. -/
noncomputable def graetzSeriesSlope (q x : ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * graetzCoeff q j * x ^ (j - 1)

theorem graetzSeries_hasDerivAt (q x : ℝ) :
    HasDerivAt (graetzSeries q) (graetzSeriesSlope q x) x :=
  graetz_powerSeries_hasDerivAt (graetzCoeff q) (1 + |q|) (by positivity) (graetzCoeff_bound' q) x

theorem graetzSeriesFlux_eq (q x : ℝ) : graetzSeriesFlux q x = x * graetzSeriesSlope q x := by
  unfold graetzSeriesFlux graetzSeriesSlope
  rw [← tsum_mul_left]
  congr 1; funext j
  rcases j with _ | j
  · simp
  · simp only [Nat.add_sub_cancel]; push_cast; ring

theorem graetzSeries_summable (q x : ℝ) : Summable fun j => graetzCoeff q j * x ^ j :=
  graetz_powerSeries_term_summable _ _ (graetzCoeff_bound' q) x

theorem graetzSeries_flux_deriv_eq (q x : ℝ) :
    ∑' j : ℕ, (j : ℝ) * ((j : ℝ) * graetzCoeff q j) * x ^ (j - 1) =
      -(q / 4) * (1 - x) * graetzSeries q x := by
  have hK : (0:ℝ) ≤ 2 * (1 + |q|) := by positivity
  set c := 2 * (1 + |q|)
  have hS : Summable fun j : ℕ => (j : ℝ) * ((j : ℝ) * graetzCoeff q j) * x ^ (j - 1) :=
    graetz_powerSeries_deriv_summable _ c hK (graetzCoeff_mul_bound q) x
  have hT := (summable_nat_add_iff 1).mpr hS
  have hY := graetzSeries_summable q x
  have hA := (summable_nat_add_iff 1).mpr hY
  have hB : Summable fun n : ℕ => graetzCoeff q n * x ^ (n + 1) := by
    simpa [pow_succ, mul_assoc, mul_comm, mul_left_comm] using hY.mul_left x
  rw [hS.tsum_eq_zero_add, hT.tsum_eq_zero_add]
  unfold graetzSeries
  rw [hY.tsum_eq_zero_add]
  have hxY : x * ∑' n : ℕ, graetzCoeff q n * x ^ n = ∑' n : ℕ, graetzCoeff q n * x ^ (n + 1) := by
    rw [← tsum_mul_left]; congr 1; funext n; ring
  have hrec : ∀ n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) * (((n + 1 + 1 : ℕ) : ℝ) * graetzCoeff q (n + 1 + 1)) *
      x ^ (n + 1 + 1 - 1) =
      -(q / 4) * (graetzCoeff q (n + 1) * x ^ (n + 1) - graetzCoeff q n * x ^ (n + 1)) := by
    intro n
    show _ * (_ * (-q * (graetzCoeff q (n + 1) - graetzCoeff q n) / (4 * ((n : ℝ) + 2) ^ 2))) * _ = _
    have : (4 * ((n : ℝ) + 2) ^ 2) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp
    ring
  simp_rw [hrec]
  rw [tsum_mul_left, hA.tsum_sub hB, ← hxY, hY.tsum_eq_zero_add]
  simp only [graetzCoeff]; push_cast; ring

theorem graetzSeriesFlux_hasDerivAt (q x : ℝ) :
    HasDerivAt (graetzSeriesFlux q) (-(q / 4) * (1 - x) * graetzSeries q x) x := by
  rw [← graetzSeries_flux_deriv_eq]
  exact graetz_powerSeries_hasDerivAt (fun j : ℕ => (j : ℝ) * graetzCoeff q j) (2 * (1 + |q|))
    (by positivity) (graetzCoeff_mul_bound q) x

theorem graetzSeries_at_zero (q : ℝ) : graetzSeries q 0 = 1 := by
  unfold graetzSeries
  rw [(graetzSeries_summable q 0).tsum_eq_zero_add]
  simp [graetzCoeff]

theorem graetzSeriesFlux_at_zero (q : ℝ) : graetzSeriesFlux q 0 = 0 := by
  rw [graetzSeriesFlux_eq, zero_mul]

theorem graetzSeries_q_zero (x : ℝ) : graetzSeries 0 x = 1 := by
  unfold graetzSeries
  simp_rw [graetzCoeff_zero_q, ite_mul, one_mul, zero_mul]
  rw [tsum_ite_eq]; simp

theorem graetzSeries_continuous : Continuous fun p : ℝ × ℝ => graetzSeries p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  set Q := |p.1| + 1 with hQ
  set X := |p.2| + 1 with hX
  have hs : Ioo (-Q) Q ×ˢ Ioo (-X) X ∈ nhds p :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith [neg_abs_le p.1]) (by linarith [le_abs_self p.1]))
      (Ioo_mem_nhds (by linarith [neg_abs_le p.2]) (by linarith [le_abs_self p.2]))
  have hQ0 : 0 ≤ Q := by positivity
  refine (continuousOn_tsum (u := fun j => ((1 + Q) * X) ^ j / (j ! : ℝ))
    (f := fun j (y : ℝ × ℝ) => graetzCoeff y.1 j * y.2 ^ j) (fun j => ?_)
    (Real.summable_pow_div_factorial _) (fun j y hy => ?_)).continuousAt hs
  · exact (((graetzCoeff_continuous j).comp continuous_fst).mul
      (continuous_snd.pow j)).continuousOn
  · obtain ⟨hy1, hy2⟩ := hy
    have h1 : |y.1| ≤ 4 * (1 + Q) := by have := (abs_lt.mpr hy1).le; linarith
    have hb := graetzCoeff_bound y.1 (1 + Q) (by linarith) h1 j
    rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_pow]
    calc |graetzCoeff y.1 j| * |y.2| ^ j ≤ (1 + Q) ^ j / (j ! : ℝ) * X ^ j := by
          gcongr
          exact (abs_lt.mpr hy2).le
      _ = _ := by ring

theorem graetz_exp_tail_le (k : ℕ) :
    (4 : ℝ) ^ (k + 12) / ((k + 12) ! : ℝ) ≤ (4 ^ 12 / (12 ! : ℝ)) * (1 / 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hf : (((k + 1 + 12) ! : ℕ) : ℝ) = ((k : ℝ) + 13) * ((k + 12) ! : ℝ) := by
      rw [show k + 1 + 12 = (k + 12) + 1 by ring, factorial_succ]; push_cast; ring
    have hpos : (0 : ℝ) < ((k + 12) ! : ℝ) := by exact_mod_cast factorial_pos _
    rw [hf, show k + 1 + 12 = (k + 12) + 1 by ring, pow_succ, pow_succ]
    have h13 : (0:ℝ) < (k : ℝ) + 13 := by positivity
    calc (4:ℝ) ^ (k + 12) * 4 / (((k : ℝ) + 13) * ((k + 12) ! : ℝ))
        = (4 ^ (k + 12) / ((k + 12) ! : ℝ)) * (4 / ((k : ℝ) + 13)) := by
          field_simp
      _ ≤ (4 ^ 12 / (12 ! : ℝ) * (1 / 2) ^ k) * (1 / 2) := by
          refine mul_le_mul ih ?_ (by positivity) (by positivity)
          rw [div_le_iff₀ h13]; have := (k.cast_nonneg : (0:ℝ) ≤ k); linarith
      _ = _ := by ring

theorem graetzCoeff_sixteen_values :
    graetzCoeff 16 0 = 1 ∧ graetzCoeff 16 1 = -4 ∧ graetzCoeff 16 2 = 5 ∧
    graetzCoeff 16 3 = -4 ∧ graetzCoeff 16 4 = 9/4 ∧ graetzCoeff 16 5 = -1 ∧
    graetzCoeff 16 6 = 13/36 ∧ graetzCoeff 16 7 = -1/9 ∧ graetzCoeff 16 8 = 17/576 ∧
    graetzCoeff 16 9 = -1/144 ∧ graetzCoeff 16 10 = 7/4800 ∧ graetzCoeff 16 11 = -1/3600 := by
  have h0 : graetzCoeff 16 0 = 1 := rfl
  have h1 : graetzCoeff 16 1 = -4 := by simp only [graetzCoeff]; norm_num
  have step : ∀ n : ℕ, graetzCoeff 16 (n + 2) =
      -16 * (graetzCoeff 16 (n + 1) - graetzCoeff 16 n) / (4 * ((n : ℝ) + 2) ^ 2) := fun n => rfl
  have h2 : graetzCoeff 16 2 = 5 := by rw [step 0, h1, h0]; norm_num
  have h3 : graetzCoeff 16 3 = -4 := by rw [step 1, h2, h1]; norm_num
  have h4 : graetzCoeff 16 4 = 9/4 := by rw [step 2, h3, h2]; norm_num
  have h5 : graetzCoeff 16 5 = -1 := by rw [step 3, h4, h3]; norm_num
  have h6 : graetzCoeff 16 6 = 13/36 := by rw [step 4, h5, h4]; norm_num
  have h7 : graetzCoeff 16 7 = -1/9 := by rw [step 5, h6, h5]; norm_num
  have h8 : graetzCoeff 16 8 = 17/576 := by rw [step 6, h7, h6]; norm_num
  have h9 : graetzCoeff 16 9 = -1/144 := by rw [step 7, h8, h7]; norm_num
  have h10 : graetzCoeff 16 10 = 7/4800 := by rw [step 8, h9, h8]; norm_num
  have h11 : graetzCoeff 16 11 = -1/3600 := by rw [step 9, h10, h9]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

/-- The wall value of the series is negative at `q = 16`. -/
theorem graetzSeries_sixteen_neg : graetzSeries 16 1 < 0 := by
  have hY := graetzSeries_summable 16 1
  simp only [one_pow, mul_one] at hY
  unfold graetzSeries
  simp only [one_pow, mul_one]
  rw [← hY.sum_add_tsum_nat_add 12]
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := graetzCoeff_sixteen_values
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, h6, h7, h8,
    h9, h10, h11]
  have hb : ∀ k : ℕ, |graetzCoeff 16 (k + 12)| ≤ (4 ^ 12 / (12 ! : ℝ)) * (1 / 2) ^ k := fun k =>
    (graetzCoeff_bound 16 4 (by norm_num) (by norm_num) (k + 12)).trans (graetz_exp_tail_le k)
  have hg : Summable fun k : ℕ => (4 ^ 12 / (12 ! : ℝ)) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_two).mul_left _
  have habs : Summable fun k : ℕ => ‖graetzCoeff 16 (k + 12)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => by
      rw [Real.norm_eq_abs]; exact hb k) hg
  have htail : |∑' k : ℕ, graetzCoeff 16 (k + 12)| ≤ 2 * (4 ^ 12 / (12 ! : ℝ)) := by
    rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm habs).trans ?_
    refine (habs.tsum_le_tsum (fun k => by rw [Real.norm_eq_abs]; exact hb k) hg).trans ?_
    rw [tsum_mul_left, tsum_geometric_two]; ring_nf; rfl
  have hfac : ((12 ! : ℕ) : ℝ) = 479001600 := by norm_num [factorial]
  rw [hfac] at htail
  have := (abs_le.mp htail).2
  norm_num at this ⊢
  linarith

/-- Energy argument at a regular point: if `y` and `z` vanish together at `x₁`,
they vanish at every `ε ∈ (0, x₁]`. -/
theorem graetz_zero_propagates (y z : ℝ → ℝ) (q x₁ ε : ℝ) (hε : 0 < ε) (hεx : ε ≤ x₁)
    (hx₁ : x₁ ≤ 1)
    (hy : ∀ x ∈ Icc ε x₁, HasDerivAt y (z x / x) x)
    (hz : ∀ x ∈ Icc ε x₁, HasDerivAt z (-(q / 4) * (1 - x) * y x) x)
    (hy₁ : y x₁ = 0) (hz₁ : z x₁ = 0) : y ε = 0 := by
  set L := 1 / ε + |q| / 4 with hL
  set Φ := fun t => (y t ^ 2 + z t ^ 2) * Real.exp (L * t) with hΦ
  have hderiv : ∀ t ∈ Icc ε x₁, HasDerivAt Φ
      ((2 * y t * (z t / t) + 2 * z t * (-(q / 4) * (1 - t) * y t) +
        (y t ^ 2 + z t ^ 2) * L) * Real.exp (L * t)) t := by
    intro t ht
    have hA : HasDerivAt (fun x => y x ^ 2 + z x ^ 2)
        (2 * y t * (z t / t) + 2 * z t * (-(q / 4) * (1 - t) * y t)) t := by
      convert ((hy t ht).pow 2).add ((hz t ht).pow 2) using 1; simp
    have hB : HasDerivAt (fun x => Real.exp (L * x)) (Real.exp (L * t) * L) t := by
      convert ((hasDerivAt_id' t).const_mul L).exp using 1; ring
    convert hA.mul hB using 1
    ring
  have hmono : MonotoneOn Φ (Icc ε x₁) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ε x₁)
      (f' := fun t => (2 * y t * (z t / t) + 2 * z t * (-(q / 4) * (1 - t) * y t) +
        (y t ^ 2 + z t ^ 2) * L) * Real.exp (L * t))
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hderiv t (Ioo_subset_Icc_self ht)).hasDerivWithinAt
    · rw [interior_Icc] at ht
      apply mul_nonneg _ (Real.exp_pos _).le
      have ht0 : 0 < t := lt_trans hε ht.1
      set a := y t
      set b := z t
      have hab : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a + b), sq_nonneg (a - b)]
      have hs : 0 ≤ a ^ 2 + b ^ 2 := by positivity
      have h1t : 0 ≤ 1 - t := by linarith [ht.2]
      have h1t' : 1 - t ≤ 1 := by linarith
      -- first term
      have hT1 : -(a ^ 2 + b ^ 2) / ε ≤ 2 * a * (b / t) := by
        have e : 2 * a * (b / t) = 2 * (a * b) / t := by ring
        rw [e]
        have hneg : -(a ^ 2 + b ^ 2) ≤ 2 * (a * b) := by
          have := neg_abs_le (a * b); linarith
        calc -(a ^ 2 + b ^ 2) / ε ≤ -(a ^ 2 + b ^ 2) / t := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left hs hε ht.1.le
          _ ≤ 2 * (a * b) / t := div_le_div_of_nonneg_right hneg ht0.le
      have hT2 : -(|q| / 4) * (a ^ 2 + b ^ 2) ≤ 2 * b * (-(q / 4) * (1 - t) * a) := by
        have e : 2 * b * (-(q / 4) * (1 - t) * a) = -(q * (1 - t) * (a * b)) / 2 := by ring
        rw [e]
        have hbd : |q * (1 - t) * (a * b)| ≤ |q| * ((a ^ 2 + b ^ 2) / 2) := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t]
          calc |q| * (1 - t) * |a * b| ≤ |q| * 1 * |a * b| := by gcongr
            _ ≤ |q| * ((a ^ 2 + b ^ 2) / 2) := by rw [mul_one]; gcongr
        have := le_abs_self (q * (1 - t) * (a * b))
        linarith
      have e3 : (a ^ 2 + b ^ 2) * L = (a ^ 2 + b ^ 2) / ε + |q| / 4 * (a ^ 2 + b ^ 2) := by
        rw [hL]; ring
      rw [e3]
      have e4 : -(a ^ 2 + b ^ 2) / ε = -((a ^ 2 + b ^ 2) / ε) := neg_div _ _
      nlinarith
  have hle := hmono ⟨le_refl ε, hεx⟩ ⟨hεx, le_refl x₁⟩ hεx
  simp only [hΦ, hy₁, hz₁] at hle
  norm_num at hle
  have hz' : 0 ≤ z ε ^ 2 := sq_nonneg _
  have hpos := Real.exp_pos (L * ε)
  have : y ε ^ 2 + z ε ^ 2 ≤ 0 := by
    by_contra hc; rw [not_le] at hc
    exact absurd hle (not_le.2 (mul_pos hc hpos))
  nlinarith [sq_nonneg (y ε)]

theorem graetzSeries_continuous_q (x : ℝ) : Continuous fun q => graetzSeries q x := by
  have h : Continuous fun q : ℝ => ((q, x) : ℝ × ℝ) := by fun_prop
  have h2 := graetzSeries_continuous.comp h
  exact h2

theorem graetzSeries_slope_eq (q x : ℝ) (hx : x ≠ 0) :
    graetzSeriesSlope q x = graetzSeriesFlux q x / x := by
  rw [graetzSeriesFlux_eq]; field_simp

/-- First positive mode in the variable `x = r²`. -/
theorem graetz_first_mode_series :
    ∃ q : ℝ, 0 < q ∧ q < 16 ∧ graetzSeries q 1 = 0 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries q x := by
  have hG := graetzSeries_continuous
  set K := (Icc (0:ℝ) 16 ×ˢ Icc (0:ℝ) 1) ∩ {p : ℝ × ℝ | graetzSeries p.1 p.2 ≤ 0} with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le hG continuous_const)
  set S := Prod.fst '' K with hS
  have hSc : IsCompact S := hKc.image continuous_fst
  have hSne : S.Nonempty :=
    ⟨16, (16, 1), ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
      graetzSeries_sixteen_neg.le⟩, rfl⟩
  obtain ⟨qs, hqs⟩ : ∃ qs, qs = sInf S := ⟨_, rfl⟩
  have hmem : qs ∈ S := hqs ▸ hSc.sInf_mem hSne
  obtain ⟨⟨q0, x0⟩, ⟨⟨hq0', hx0⟩, hGx0'⟩, hq0eq⟩ := hmem
  change q0 = qs at hq0eq
  change x0 ∈ Icc (0:ℝ) 1 at hx0
  have hq0 : qs ∈ Icc (0:ℝ) 16 := hq0eq ▸ hq0'
  have hGx0 : graetzSeries qs x0 ≤ 0 := hq0eq ▸ hGx0'
  clear hq0' hGx0' hq0eq
  have hbelow : ∀ q, 0 ≤ q → q < qs → ∀ x ∈ Icc (0:ℝ) 1, 0 < graetzSeries q x := by
    intro q hq hlt x hx
    by_contra h
    rw [not_lt] at h
    have hqS : q ∈ S := ⟨(q, x), ⟨⟨⟨hq, by linarith [hq0.2]⟩, hx⟩, h⟩, rfl⟩
    exact absurd (hqs ▸ csInf_le hSc.bddBelow hqS) (not_le.2 hlt)
  have hqpos : 0 < qs := by
    rcases hq0.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, graetzSeries_q_zero] at hGx0
      norm_num at hGx0
  have hnonneg : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ graetzSeries qs x := by
    intro x hx
    have hc : Continuous fun q => graetzSeries q x := graetzSeries_continuous_q x
    have ht : Filter.Tendsto (fun q => graetzSeries q x) (nhdsWithin qs (Iio qs))
        (nhds (graetzSeries qs x)) := (hc.tendsto qs).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT hqpos] with q hq
    exact (hbelow q hq.1.le hq.2 x hx).le
  have hnozero : ∀ x₁ ∈ Ioo (0:ℝ) 1, graetzSeries qs x₁ ≠ 0 := by
    intro x₁ hx₁ h0
    have hmin : IsLocalMin (graetzSeries qs) x₁ := by
      filter_upwards [Ioo_mem_nhds hx₁.1 hx₁.2] with x hx
      rw [h0]; exact hnonneg x ⟨hx.1.le, hx.2.le⟩
    have hslope := hmin.hasDerivAt_eq_zero (graetzSeries_hasDerivAt qs x₁)
    have hflux : graetzSeriesFlux qs x₁ = 0 := by rw [graetzSeriesFlux_eq, hslope, mul_zero]
    have hc0 : ContinuousAt (graetzSeries qs) 0 := (graetzSeries_hasDerivAt qs 0).continuousAt
    have hev : ∀ᶠ x in nhds (0:ℝ), (1 / 2 : ℝ) < graetzSeries qs x :=
      hc0.eventually (lt_mem_nhds (by rw [graetzSeries_at_zero]; norm_num))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set ε := min (δ / 2) x₁ with hεdef
    have hε : 0 < ε := lt_min (by linarith) hx₁.1
    have hεx : ε ≤ x₁ := min_le_right _ _
    have hzero := graetz_zero_propagates (graetzSeries qs) (graetzSeriesFlux qs) qs x₁ ε hε hεx
      hx₁.2.le
      (fun x hx => by
        rw [← graetzSeries_slope_eq qs x (lt_of_lt_of_le hε hx.1).ne']
        exact graetzSeries_hasDerivAt qs x)
      (fun x _ => graetzSeriesFlux_hasDerivAt qs x) h0 hflux
    have hd : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have := hball hd
    rw [hzero] at this
    norm_num at this
  have hx0val : graetzSeries qs x0 = 0 := le_antisymm hGx0 (hnonneg x0 hx0)
  have hx0one : x0 = 1 := by
    rcases hx0.1.lt_or_eq with h | h
    · rcases hx0.2.lt_or_eq with h' | h'
      · exact absurd hx0val (hnozero x0 ⟨h, h'⟩)
      · exact h'
    · exfalso; rw [← h, graetzSeries_at_zero] at hx0val; norm_num at hx0val
  subst hx0one
  refine ⟨qs, hqpos, lt_of_le_of_ne hq0.2 ?_, hx0val, fun x hx =>
    lt_of_le_of_ne (hnonneg x ⟨hx.1.le, hx.2.le⟩) (hnozero x hx).symm⟩
  intro h16
  have := graetzSeries_sixteen_neg
  rw [← h16, hx0val] at this
  exact lt_irrefl _ this

/-- **Existence of the positive first Graetz mode.** There is `q ∈ (0, 16)` and a radial
profile `R` with flux `J = r R'` solving `(r R')' = −q r (1 − r²) R` on `(0,1)`,
regular at the axis (`J 0 = 0`), vanishing at the wall (`R 1 = 0`) and positive inside. -/
theorem graetz_positive_mode_exists :
    ∃ q : ℝ, ∃ R J : ℝ → ℝ, 0 < q ∧ q < 16 ∧ Continuous R ∧ Continuous J ∧ J 0 = 0 ∧
      R 1 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < R r) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
        HasDerivAt J (-q * (r * (1 - r ^ 2)) * R r) r := by
  obtain ⟨q, hq, hq16, h1, hpos⟩ := graetz_first_mode_series
  refine ⟨q, fun r => graetzSeries q (r ^ 2), fun r => 2 * graetzSeriesFlux q (r ^ 2),
    hq, hq16, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : Continuous (graetzSeries q) := continuous_iff_continuousAt.2 fun x =>
      (graetzSeries_hasDerivAt q x).continuousAt
    exact hd.comp (continuous_pow 2)
  · have hd : Continuous (graetzSeriesFlux q) := continuous_iff_continuousAt.2 fun x =>
      (graetzSeriesFlux_hasDerivAt q x).continuousAt
    exact (hd.comp (continuous_pow 2)).const_mul 2
  · simp [graetzSeriesFlux_at_zero]
  · simpa using h1
  · intro r hr
    exact hpos (r ^ 2) ⟨by positivity [hr.1], by nlinarith [hr.1, hr.2]⟩
  · intro r hr
    have hr0 : r ≠ 0 := hr.1.ne'
    have hsq := hasDerivAt_pow 2 r
    constructor
    · have h := (graetzSeries_hasDerivAt q (r ^ 2)).comp r hsq
      have e : graetzSeriesSlope q (r ^ 2) * ((2 : ℕ) * r ^ (2 - 1)) =
          2 * graetzSeriesFlux q (r ^ 2) / r := by
        rw [graetzSeries_slope_eq q (r ^ 2) (pow_ne_zero 2 hr0)]
        field_simp; push_cast; ring
      rw [e] at h
      exact h
    · have hF := graetzSeriesFlux_hasDerivAt q (r ^ 2)
      have h1 := HasDerivAt.comp (h := fun x : ℝ => x ^ 2) r hF hsq
      have h := h1.const_mul (2 : ℝ)
      have e : 2 * (-(q / 4) * (1 - r ^ 2) * graetzSeries q (r ^ 2) * ((2 : ℕ) * r ^ (2 - 1))) =
          -q * (r * (1 - r ^ 2)) * graetzSeries q (r ^ 2) := by
        push_cast; ring
      rw [e] at h
      exact h

end Coelestis.ChemicalEngineering
