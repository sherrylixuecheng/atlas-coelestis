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
  sorry

theorem graetzCoeff_continuous (n : ℕ) : Continuous fun q => graetzCoeff q n := by
  sorry

theorem graetzCoeff_zero_q (n : ℕ) : graetzCoeff 0 n = if n = 0 then 1 else 0 := by
  sorry

theorem graetz_summable_of_abs_le_exp (f : ℕ → ℝ) (K : ℝ) (hf : ∀ j, |f j| ≤ K ^ j / (j ! : ℝ)) :
    Summable f := by
  sorry

theorem graetz_powerSeries_term_summable (b : ℕ → ℝ) (K : ℝ)
    (hb : ∀ j, |b j| ≤ K ^ j / (j ! : ℝ)) (x : ℝ) :
    Summable fun j => b j * x ^ j := by
  sorry

theorem graetz_natCast_le_two_pow (j : ℕ) : (j : ℝ) ≤ 2 ^ j := by
  sorry

theorem graetz_powerSeries_deriv_term_bound (b : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ j, |b j| ≤ K ^ j / (j ! : ℝ)) (j : ℕ) (y X : ℝ) (hX1 : 1 ≤ X) (hy : |y| ≤ X) :
    |(j : ℝ) * b j * y ^ (j - 1)| ≤ (2 * K * X) ^ j / (j ! : ℝ) := by
  sorry

theorem graetz_powerSeries_deriv_summable (b : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ j, |b j| ≤ K ^ j / (j ! : ℝ)) (x : ℝ) :
    Summable fun j : ℕ => (j : ℝ) * b j * x ^ (j - 1) := by
  sorry

theorem graetz_powerSeries_hasDerivAt (b : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ j, |b j| ≤ K ^ j / (j ! : ℝ)) (x : ℝ) :
    HasDerivAt (fun y => ∑' j, b j * y ^ j) (∑' j : ℕ, (j : ℝ) * b j * x ^ (j - 1)) x := by
  sorry

theorem graetzCoeff_bound' (q : ℝ) (n : ℕ) :
    |graetzCoeff q n| ≤ (1 + |q|) ^ n / (n ! : ℝ) := by
  sorry

theorem graetzCoeff_mul_bound (q : ℝ) (n : ℕ) :
    |(n : ℝ) * graetzCoeff q n| ≤ (2 * (1 + |q|)) ^ n / (n ! : ℝ) := by
  sorry

/-- The Graetz series `Y(x) = ∑ a_j x^j`, so that `R(r) = Y(r²)`. -/
noncomputable def graetzSeries (q x : ℝ) : ℝ := ∑' j, graetzCoeff q j * x ^ j

/-- The flux series `Z(x) = ∑ j a_j x^j = x Y'(x)`. -/
noncomputable def graetzSeriesFlux (q x : ℝ) : ℝ := ∑' j : ℕ, ((j : ℝ) * graetzCoeff q j) * x ^ j

/-- The termwise derivative `Y'(x) = ∑ j a_j x^(j-1)`. -/
noncomputable def graetzSeriesSlope (q x : ℝ) : ℝ :=
  ∑' j : ℕ, (j : ℝ) * graetzCoeff q j * x ^ (j - 1)

theorem graetzSeries_hasDerivAt (q x : ℝ) :
    HasDerivAt (graetzSeries q) (graetzSeriesSlope q x) x := by
  sorry

theorem graetzSeriesFlux_eq (q x : ℝ) : graetzSeriesFlux q x = x * graetzSeriesSlope q x := by
  sorry

theorem graetzSeries_summable (q x : ℝ) : Summable fun j => graetzCoeff q j * x ^ j := by
  sorry

theorem graetzSeries_flux_deriv_eq (q x : ℝ) :
    ∑' j : ℕ, (j : ℝ) * ((j : ℝ) * graetzCoeff q j) * x ^ (j - 1) =
      -(q / 4) * (1 - x) * graetzSeries q x := by
  sorry

theorem graetzSeriesFlux_hasDerivAt (q x : ℝ) :
    HasDerivAt (graetzSeriesFlux q) (-(q / 4) * (1 - x) * graetzSeries q x) x := by
  sorry

theorem graetzSeries_at_zero (q : ℝ) : graetzSeries q 0 = 1 := by
  sorry

theorem graetzSeriesFlux_at_zero (q : ℝ) : graetzSeriesFlux q 0 = 0 := by
  sorry

theorem graetzSeries_q_zero (x : ℝ) : graetzSeries 0 x = 1 := by
  sorry

theorem graetzSeries_continuous : Continuous fun p : ℝ × ℝ => graetzSeries p.1 p.2 := by
  sorry

theorem graetz_exp_tail_le (k : ℕ) :
    (4 : ℝ) ^ (k + 12) / ((k + 12) ! : ℝ) ≤ (4 ^ 12 / (12 ! : ℝ)) * (1 / 2) ^ k := by
  sorry

theorem graetzCoeff_sixteen_values :
    graetzCoeff 16 0 = 1 ∧ graetzCoeff 16 1 = -4 ∧ graetzCoeff 16 2 = 5 ∧
    graetzCoeff 16 3 = -4 ∧ graetzCoeff 16 4 = 9/4 ∧ graetzCoeff 16 5 = -1 ∧
    graetzCoeff 16 6 = 13/36 ∧ graetzCoeff 16 7 = -1/9 ∧ graetzCoeff 16 8 = 17/576 ∧
    graetzCoeff 16 9 = -1/144 ∧ graetzCoeff 16 10 = 7/4800 ∧ graetzCoeff 16 11 = -1/3600 := by
  sorry

/-- The wall value of the series is negative at `q = 16`. -/
theorem graetzSeries_sixteen_neg : graetzSeries 16 1 < 0 := by
  sorry

/-- Energy argument at a regular point: if `y` and `z` vanish together at `x₁`,
they vanish at every `ε ∈ (0, x₁]`. -/
theorem graetz_zero_propagates (y z : ℝ → ℝ) (q x₁ ε : ℝ) (hε : 0 < ε) (hεx : ε ≤ x₁)
    (hx₁ : x₁ ≤ 1)
    (hy : ∀ x ∈ Icc ε x₁, HasDerivAt y (z x / x) x)
    (hz : ∀ x ∈ Icc ε x₁, HasDerivAt z (-(q / 4) * (1 - x) * y x) x)
    (hy₁ : y x₁ = 0) (hz₁ : z x₁ = 0) : y ε = 0 := by
  sorry

theorem graetzSeries_continuous_q (x : ℝ) : Continuous fun q => graetzSeries q x := by
  sorry

theorem graetzSeries_slope_eq (q x : ℝ) (hx : x ≠ 0) :
    graetzSeriesSlope q x = graetzSeriesFlux q x / x := by
  sorry

/-- First positive mode in the variable `x = r²`. -/
theorem graetz_first_mode_series :
    ∃ q : ℝ, 0 < q ∧ q < 16 ∧ graetzSeries q 1 = 0 ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, 0 < graetzSeries q x := by
  sorry

/-- **Existence of the positive first Graetz mode.** There is `q ∈ (0, 16)` and a radial
profile `R` with flux `J = r R'` solving `(r R')' = −q r (1 − r²) R` on `(0,1)`,
regular at the axis (`J 0 = 0`), vanishing at the wall (`R 1 = 0`) and positive inside. -/
theorem graetz_positive_mode_exists :
    ∃ q : ℝ, ∃ R J : ℝ → ℝ, 0 < q ∧ q < 16 ∧ Continuous R ∧ Continuous J ∧ J 0 = 0 ∧
      R 1 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < R r) ∧
      ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
        HasDerivAt J (-q * (r * (1 - r ^ 2)) * R r) r := by
  sorry

end Coelestis.ChemicalEngineering
