import Mathlib

/-!
# TH-33 · Law of mass action from Gibbs minimization

**Theory.** A closed ideal mixture of species `i : ι` held at fixed temperature and standard
pressure reaches chemical equilibrium where its Gibbs energy is smallest among all compositions
with the same amount of every element. At such a minimum the chemical potentials balance along
every reaction, `Σ ν_i μ_i = 0`, which is the law of mass action
`Π x_i^{ν_i} = exp(−Δ_rG°/RT)` with `Δ_rG° = Σ ν_i μ_i°`.

**Chosen version.** Finite-dimensional, ideal mixture, mole-fraction activities:
* amounts `n : ι → ℝ`, total `N = Σ n_i`, mole fractions `x_i = n_i / N`;
* chemical potentials `μ_i(n) = μ_i° + RT ln x_i` (the `RT` product is one real parameter);
* Gibbs energy `G(n) = Σ n_i μ_i(n) = Σ n_i (μ_i° + RT ln(n_i / N))`;
* element conservation `A n = b` with `A : Matrix κ ι ℝ`, written entrywise as
  `Σ_i A k i * n i = b k`; the feasible set is its strictly positive part (`PositiveFeasible`);
  reaction vectors are the `ν` with `A ν = 0` (`IsReactionVector`).

**Results.** `idealMix_stationary_of_isMinOn` (balance `Σ ν_i μ_i = 0` at a positive minimizer),
`idealMix_massAction_of_isMinOn` (`Π x_i^{ν_i} = exp(−Σ ν_i μ_i°/RT)` for `RT > 0`),
`idealMix_isMinOn_of_stationary` (balance implies global minimality for `RT ≥ 0`),
`idealMix_minimizer_unique` (`RT > 0`, `b ≠ 0`), `idealMix_exists_isMinOn` and
`idealMix_existsUnique_minimizer` (nonnegative atom counts, every species contains an element,
a positive feasible composition exists).

**Proof sketch.**
* *Stationarity.* For `ν ∈ ker A`, `n + tν` stays positive and feasible for small `|t|`. On
  positive vectors `G = Σ n_i μ_i° + RT (Σ n_i ln n_i − N ln N)`, whose derivative along `ν` at
  `t = 0` is `Σ ν_i μ_i(n)` (the `+1` terms of `d(x ln x)` cancel). A local minimum has zero
  derivative.
* *Mass action.* `Σ ν_i ln x_i = −Σ ν_i μ_i°/RT`, and `Π x_i^{ν_i} = exp(Σ ν_i ln x_i)`.
* *Sufficiency and uniqueness.* `G(m) − Σ m_i μ_i(n) = RT Σ m_i (ln x_i(m) − ln x_i(n))`, which
  is `RT · M · KL(x(m) ‖ x(n)) ≥ 0` by `ln y ≤ y − 1`, with equality only if `x(m) = x(n)`.
  Since `m − n ∈ ker A`, balance at `n` gives `Σ m_i μ_i(n) = G(n)`. Two minimizers therefore
  have equal mole fractions, so `m = (M/N) n`; then `(M/N) b = b` and `b ≠ 0` force `M = N`.
* *Existence.* The extension `Σ n_i μ_i° + RT (Σ n_i ln n_i − N ln N)` (Mathlib's `log 0 = 0`)
  is continuous; the nonnegative fibre is closed and, because every species contains an atom and
  atom counts are nonnegative, bounded. Its minimizer `n` has `N > 0` (else `b = 0`, contradicting
  a positive feasible point). If some `n_j = 0`, move towards a positive feasible `p`:
  along `n + t(p − n)` the zero coordinates contribute `t ln t · Σ_{n_i = 0} p_i`, while the rest
  is differentiable at `0`, so the energy drops for small `t > 0`. Hence `n` is positive.

**Not covered.** Non-ideal activities, pressure dependence and standard-state conversions,
several phases, boundary minimizers when no positive feasible point exists, the molecular
partition-function formula for `K` (SM-101), temperature dependence of `K` (TH-18), kinetics
(KN-01, KN-04).

Catalogue: proposed TH-33 (direction 18). Proof written by Claude Opus 5.5 medium; not yet built.
-/

set_option autoImplicit false

open Filter Topology

namespace Coelestis.Thermodynamics

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Total amount `N = Σ_i n_i` of a mixture. -/
def idealMixTotal (n : ι → ℝ) : ℝ := ∑ i, n i

/-- Mole fraction `x_i = n_i / N`. -/
noncomputable def idealMixFraction (n : ι → ℝ) (i : ι) : ℝ := n i / idealMixTotal n

/-- Ideal-mixture chemical potential `μ_i = μ_i° + RT ln x_i`. -/
noncomputable def idealMixChemPot (μ0 : ι → ℝ) (RT : ℝ) (n : ι → ℝ) (i : ι) : ℝ :=
  μ0 i + RT * Real.log (idealMixFraction n i)

/-- Gibbs energy of an ideal mixture, `G(n) = Σ_i n_i μ_i(n)`. -/
noncomputable def idealMixGibbs (μ0 : ι → ℝ) (RT : ℝ) (n : ι → ℝ) : ℝ :=
  ∑ i, n i * idealMixChemPot μ0 RT n i

/-- Strictly positive amounts satisfying element conservation `A n = b`. -/
def PositiveFeasible (A : Matrix κ ι ℝ) (b : κ → ℝ) (n : ι → ℝ) : Prop :=
  (∀ i, 0 < n i) ∧ ∀ k, ∑ i, A k i * n i = b k

/-- A reaction (stoichiometric) vector: `A ν = 0`, i.e. the reaction conserves every element. -/
def IsReactionVector (A : Matrix κ ι ℝ) (ν : ι → ℝ) : Prop :=
  ∀ k, ∑ i, A k i * ν i = 0

/-! ### Auxiliary definitions and lemmas -/

/-- The Gibbs energy written with `x ln x`; continuous on all of `ι → ℝ`. -/
private noncomputable def idealMixGibbsExt (μ0 : ι → ℝ) (RT : ℝ) (n : ι → ℝ) : ℝ :=
  ∑ i, n i * μ0 i
    + RT * (∑ i, n i * Real.log (n i) - idealMixTotal n * Real.log (idealMixTotal n))

/-- Along `n + t (p − n)`, the extended Gibbs energy with the `t ln t` part of the vanishing
coordinates removed. It is differentiable at `t = 0`. -/
private noncomputable def idealMixSmoothPart (μ0 : ι → ℝ) (RT : ℝ) (n p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i, (n i + t * (p i - n i)) * μ0 i
    + RT * (∑ i, (if n i = 0 then t * (p i * Real.log (p i))
          else (n i + t * (p i - n i)) * Real.log (n i + t * (p i - n i)))
      - (∑ i, (n i + t * (p i - n i))) * Real.log (∑ i, (n i + t * (p i - n i))))

private lemma idealMixTotal_pos {n : ι → ℝ} (hpos : ∀ i, 0 < n i) (i : ι) : 0 < idealMixTotal n := by
  unfold idealMixTotal
  exact lt_of_lt_of_le (hpos i)
    (Finset.single_le_sum (f := n) (fun j _ => (hpos j).le) (Finset.mem_univ i))

lemma idealMix_fraction_sum {n : ι → ℝ} (hN : 0 < idealMixTotal n) :
    ∑ i, idealMixFraction n i = 1 := by
  unfold idealMixFraction
  rw [← Finset.sum_div]
  exact div_self hN.ne'

private lemma idealMix_mul_fraction {n : ι → ℝ} (hN : 0 < idealMixTotal n) (i : ι) :
    n i = idealMixTotal n * idealMixFraction n i := by
  unfold idealMixFraction
  rw [mul_div_cancel₀ (n i) hN.ne']

lemma idealMixGibbs_eq_gibbsExt (μ0 : ι → ℝ) (RT : ℝ) {n : ι → ℝ} (hpos : ∀ i, 0 < n i) :
    idealMixGibbs μ0 RT n = idealMixGibbsExt μ0 RT n := by
  have hterm : ∀ i, n i * idealMixChemPot μ0 RT n i =
      n i * μ0 i + RT * (n i * Real.log (n i) - n i * Real.log (idealMixTotal n)) := by
    intro i
    unfold idealMixChemPot idealMixFraction
    rw [Real.log_div (hpos i).ne' (idealMixTotal_pos hpos i).ne']
    ring
  have hsum : ∑ i, n i * Real.log (idealMixTotal n) =
      idealMixTotal n * Real.log (idealMixTotal n) := by
    rw [← Finset.sum_mul]
    rfl
  unfold idealMixGibbs idealMixGibbsExt
  rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, hsum]

lemma idealMixGibbsExt_continuous (μ0 : ι → ℝ) (RT : ℝ) :
    Continuous (idealMixGibbsExt μ0 RT) := by
  have htot : Continuous (fun n : ι → ℝ => ∑ i, n i) :=
    continuous_finsetSum _ (fun i _ => continuous_apply i)
  have h : Continuous (fun n : ι → ℝ => ∑ i, n i * μ0 i
      + RT * (∑ i, n i * Real.log (n i) - (∑ i, n i) * Real.log (∑ i, n i))) :=
    (continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)).add
      (continuous_const.mul ((continuous_finsetSum _
        (fun i _ => Real.continuous_mul_log.comp (continuous_apply i))).sub
          (Real.continuous_mul_log.comp htot)))
  exact h

set_option maxHeartbeats 1000000 in
/-- Derivative of the Gibbs energy along a line `n + tν` through a positive point. -/
lemma idealMixGibbsExt_hasDerivAt_line (μ0 : ι → ℝ) (RT : ℝ) {n : ι → ℝ}
    (hpos : ∀ i, 0 < n i) (hN : 0 < idealMixTotal n) (ν : ι → ℝ) :
    HasDerivAt (fun t : ℝ => idealMixGibbsExt μ0 RT (fun i => n i + t * ν i))
      (∑ i, ν i * μ0 i + RT * (∑ i, (Real.log (n i) + 1) * ν i
        - (Real.log (idealMixTotal n) + 1) * ∑ i, ν i)) 0 := by
  have hlin : ∀ i, HasDerivAt (fun t : ℝ => n i + t * ν i) (ν i) 0 :=
    fun i => (hasDerivAt_mul_const (ν i)).const_add (n i)
  have hlog : ∀ i, HasDerivAt (fun t : ℝ => (n i + t * ν i) * Real.log (n i + t * ν i))
      ((Real.log (n i) + 1) * ν i) 0 := by
    intro i
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log (n i) + 1)
        (n i + 0 * ν i) := by
      rw [zero_mul, add_zero]
      exact Real.hasDerivAt_mul_log (hpos i).ne'
    simpa only [Function.comp_def] using h1.comp 0 (hlin i)
  have htot : HasDerivAt (fun t : ℝ => ∑ i, (n i + t * ν i)) (∑ i, ν i) 0 :=
    HasDerivAt.fun_sum (fun i _ => hlin i)
  have htotlog : HasDerivAt
      (fun t : ℝ => (∑ i, (n i + t * ν i)) * Real.log (∑ i, (n i + t * ν i)))
      ((Real.log (idealMixTotal n) + 1) * ∑ i, ν i) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log (idealMixTotal n) + 1)
        (∑ i, (n i + 0 * ν i)) := by
      simp only [zero_mul, add_zero]
      exact Real.hasDerivAt_mul_log hN.ne'
    exact h1.comp 0 htot
  have hL : HasDerivAt (fun t : ℝ => ∑ i, (n i + t * ν i) * μ0 i) (∑ i, ν i * μ0 i) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hlin i).mul_const (μ0 i))
  have hS : HasDerivAt (fun t : ℝ => ∑ i, (n i + t * ν i) * Real.log (n i + t * ν i))
      (∑ i, (Real.log (n i) + 1) * ν i) 0 :=
    HasDerivAt.fun_sum (fun i _ => hlog i)
  exact hL.add ((hS.sub htotlog).const_mul RT)

private lemma idealMix_line_deriv_eq (μ0 : ι → ℝ) (RT : ℝ) {n : ι → ℝ} (hpos : ∀ i, 0 < n i)
    (hN : 0 < idealMixTotal n) (ν : ι → ℝ) :
    ∑ i, ν i * μ0 i + RT * (∑ i, (Real.log (n i) + 1) * ν i
        - (Real.log (idealMixTotal n) + 1) * ∑ i, ν i)
      = ∑ i, ν i * idealMixChemPot μ0 RT n i := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold idealMixChemPot idealMixFraction
  rw [Real.log_div (hpos i).ne' hN.ne']
  ring

/-- `G(m) − Σ m_i μ_i(n) = RT Σ m_i (ln x_i(m) − ln x_i(n))`. -/
lemma idealMixGibbs_sub_tangent (μ0 : ι → ℝ) (RT : ℝ) (m n : ι → ℝ) :
    idealMixGibbs μ0 RT m - ∑ i, m i * idealMixChemPot μ0 RT n i =
      RT * ∑ i, m i * (Real.log (idealMixFraction m i) - Real.log (idealMixFraction n i)) := by
  unfold idealMixGibbs
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold idealMixChemPot
  ring

private lemma idealMix_kl_term {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    a - c ≤ a * (Real.log a - Real.log c) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hc ha)
  rw [Real.log_div hc.ne' ha.ne'] at h
  have h2 : a * (Real.log c - Real.log a) ≤ a * (c / a - 1) := mul_le_mul_of_nonneg_left h ha.le
  have h3 : a * (c / a - 1) = c - a := by
    rw [mul_sub, mul_div_cancel₀ c ha.ne', mul_one]
  have h4 : a * (Real.log a - Real.log c) = -(a * (Real.log c - Real.log a)) := by ring
  rw [h4]
  linarith

private lemma idealMix_kl_term_eq {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hEq : a * (Real.log a - Real.log c) = a - c) : a = c := by
  by_contra hne
  have hne' : c / a ≠ 1 := by
    intro h1
    rw [div_eq_one_iff_eq ha.ne'] at h1
    exact hne h1.symm
  have hl := Real.log_lt_sub_one_of_pos (div_pos hc ha) hne'
  rw [Real.log_div hc.ne' ha.ne'] at hl
  have h2 : a * (Real.log c - Real.log a) < a * (c / a - 1) := mul_lt_mul_of_pos_left hl ha
  have h3 : a * (c / a - 1) = c - a := by
    rw [mul_sub, mul_div_cancel₀ c ha.ne', mul_one]
  have h4 : a * (Real.log a - Real.log c) = -(a * (Real.log c - Real.log a)) := by ring
  rw [h4] at hEq
  linarith

private lemma idealMix_kl_term_bound {m n : ι → ℝ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) (i : ι) :
    idealMixTotal m * (idealMixFraction m i - idealMixFraction n i) ≤
      m i * (Real.log (idealMixFraction m i) - Real.log (idealMixFraction n i)) := by
  have hM := idealMixTotal_pos hm i
  have hN := idealMixTotal_pos hn i
  have ha : 0 < idealMixFraction m i := div_pos (hm i) hM
  have hc : 0 < idealMixFraction n i := div_pos (hn i) hN
  have h := mul_le_mul_of_nonneg_left (idealMix_kl_term ha hc) hM.le
  have e : m i * (Real.log (idealMixFraction m i) - Real.log (idealMixFraction n i)) =
      idealMixTotal m * (idealMixFraction m i *
        (Real.log (idealMixFraction m i) - Real.log (idealMixFraction n i))) := by
    conv_lhs => rw [idealMix_mul_fraction hM i]
    ring
  rw [e]
  exact h

/-- Gibbs' inequality in the form `Σ m_i (ln x_i(m) − ln x_i(n)) ≥ 0`. -/
lemma idealMix_kl_nonneg {m n : ι → ℝ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) :
    0 ≤ ∑ i, m i * (Real.log (idealMixFraction m i) - Real.log (idealMixFraction n i)) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨i0⟩ := hι
  have hM := idealMixTotal_pos hm i0
  have hN := idealMixTotal_pos hn i0
  calc (0:ℝ) = idealMixTotal m * (∑ i, idealMixFraction m i - ∑ i, idealMixFraction n i) := by
        rw [idealMix_fraction_sum hM, idealMix_fraction_sum hN]
        ring
    _ = ∑ i, idealMixTotal m * (idealMixFraction m i - idealMixFraction n i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    _ ≤ _ := Finset.sum_le_sum (fun i _ => idealMix_kl_term_bound hm hn i)

lemma idealMix_fraction_eq_of_kl_zero {m n : ι → ℝ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i)
    (hZero : ∑ i, m i * (Real.log (idealMixFraction m i) - Real.log (idealMixFraction n i))
      = 0) :
    ∀ i, idealMixFraction m i = idealMixFraction n i := by
  intro j
  have hM := idealMixTotal_pos hm j
  have hN := idealMixTotal_pos hn j
  have hdiff : ∑ i, (m i * (Real.log (idealMixFraction m i) - Real.log (idealMixFraction n i))
      - idealMixTotal m * (idealMixFraction m i - idealMixFraction n i)) = 0 := by
    rw [Finset.sum_sub_distrib, hZero, ← Finset.mul_sum, Finset.sum_sub_distrib,
      idealMix_fraction_sum hM, idealMix_fraction_sum hN]
    ring
  have hall : m j * (Real.log (idealMixFraction m j) - Real.log (idealMixFraction n j))
      - idealMixTotal m * (idealMixFraction m j - idealMixFraction n j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => sub_nonneg.2 (idealMix_kl_term_bound hm hn i))).1 hdiff j (Finset.mem_univ j)
  have ha : 0 < idealMixFraction m j := div_pos (hm j) hM
  have hc : 0 < idealMixFraction n j := div_pos (hn j) hN
  have e : m j * (Real.log (idealMixFraction m j) - Real.log (idealMixFraction n j)) =
      idealMixTotal m * (idealMixFraction m j *
        (Real.log (idealMixFraction m j) - Real.log (idealMixFraction n j))) := by
    conv_lhs => rw [idealMix_mul_fraction hM j]
    ring
  rw [e, ← mul_sub] at hall
  rcases mul_eq_zero.1 hall with h | h
  · exact absurd h hM.ne'
  · exact idealMix_kl_term_eq ha hc (sub_eq_zero.1 h)

lemma isReactionVector_sub {A : Matrix κ ι ℝ} {b : κ → ℝ} {m n : ι → ℝ}
    (hm : PositiveFeasible A b m) (hn : PositiveFeasible A b n) :
    IsReactionVector A (fun i => m i - n i) := by
  show ∀ k, ∑ i, A k i * (m i - n i) = 0
  intro k
  have e : ∑ i, A k i * (m i - n i) = ∑ i, A k i * m i - ∑ i, A k i * n i := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [e, hm.2 k, hn.2 k, sub_self]

private lemma idealMix_sum_sub_mul_chemPot (μ0 : ι → ℝ) (RT : ℝ) (m n : ι → ℝ) :
    ∑ i, (m i - n i) * idealMixChemPot μ0 RT n i =
      ∑ i, m i * idealMixChemPot μ0 RT n i - idealMixGibbs μ0 RT n := by
  unfold idealMixGibbs
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-! ### Interior of the minimizer (for existence) -/

private lemma idealMixGibbsExt_line_split (μ0 : ι → ℝ) (RT : ℝ) (n : ι → ℝ) {p : ι → ℝ}
    (hp : ∀ i, 0 < p i) {t : ℝ} (ht : 0 < t) :
    idealMixGibbsExt μ0 RT (fun i => n i + t * (p i - n i)) =
      idealMixSmoothPart μ0 RT n p t
        + RT * (∑ i, if n i = 0 then p i else 0) * (t * Real.log t) := by
  have hterm : ∀ i, (n i + t * (p i - n i)) * Real.log (n i + t * (p i - n i)) =
      (if n i = 0 then t * (p i * Real.log (p i))
        else (n i + t * (p i - n i)) * Real.log (n i + t * (p i - n i)))
      + (if n i = 0 then p i else 0) * (t * Real.log t) := by
    intro i
    by_cases hi : n i = 0
    · rw [if_pos hi, if_pos hi, hi, zero_add, sub_zero, Real.log_mul ht.ne' (hp i).ne']
      ring
    · rw [if_neg hi, if_neg hi]
      ring
  have hsum : ∑ i, (n i + t * (p i - n i)) * Real.log (n i + t * (p i - n i)) =
      ∑ i, (if n i = 0 then t * (p i * Real.log (p i))
        else (n i + t * (p i - n i)) * Real.log (n i + t * (p i - n i)))
      + (∑ i, if n i = 0 then p i else 0) * (t * Real.log t) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  simp only [idealMixGibbsExt, idealMixSmoothPart, idealMixTotal]
  rw [hsum]
  ring

private lemma idealMixGibbsExt_eq_smoothPart_zero (μ0 : ι → ℝ) (RT : ℝ) (n p : ι → ℝ) :
    idealMixGibbsExt μ0 RT n = idealMixSmoothPart μ0 RT n p 0 := by
  have hS : ∑ i, (if n i = 0 then (0:ℝ) else n i * Real.log (n i)) =
      ∑ i, n i * Real.log (n i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases hi : n i = 0
    · rw [if_pos hi, hi, zero_mul]
    · rw [if_neg hi]
  simp only [idealMixGibbsExt, idealMixSmoothPart, idealMixTotal, zero_mul, add_zero, hS]

set_option maxHeartbeats 2000000 in
private lemma idealMixSmoothPart_hasDerivAt (μ0 : ι → ℝ) (RT : ℝ) (n p : ι → ℝ)
    (hN : (∑ i, n i) ≠ 0) : ∃ D, HasDerivAt (idealMixSmoothPart μ0 RT n p) D 0 := by
  have hlin : ∀ i, HasDerivAt (fun t : ℝ => n i + t * (p i - n i)) (p i - n i) 0 :=
    fun i => (hasDerivAt_mul_const (p i - n i)).const_add (n i)
  have hg : ∀ i, ∃ D, HasDerivAt (fun t : ℝ => if n i = 0 then t * (p i * Real.log (p i))
      else (n i + t * (p i - n i)) * Real.log (n i + t * (p i - n i))) D 0 := by
    intro i
    by_cases hi : n i = 0
    · refine ⟨p i * Real.log (p i), ?_⟩
      simp only [if_pos hi]
      exact hasDerivAt_mul_const _
    · refine ⟨(Real.log (n i) + 1) * (p i - n i), ?_⟩
      simp only [if_neg hi]
      have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log (n i) + 1)
          (n i + 0 * (p i - n i)) := by
        rw [zero_mul, add_zero]
        exact Real.hasDerivAt_mul_log hi
      simpa only [Function.comp_def] using h1.comp 0 (hlin i)
  choose Dg hDg using hg
  let total (t : ℝ) := ∑ i, (n i + t * (p i - n i))
  have htot : HasDerivAt total (∑ i, (p i - n i)) 0 :=
    HasDerivAt.fun_sum (fun i _ => hlin i)
  have htotlog : HasDerivAt (fun t : ℝ => (∑ i, (n i + t * (p i - n i)))
      * Real.log (∑ i, (n i + t * (p i - n i))))
      ((Real.log (∑ i, n i) + 1) * ∑ i, (p i - n i)) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => x * Real.log x) (Real.log (∑ i, n i) + 1)
        (total 0) := by
      simp only [total, zero_mul, add_zero]
      exact Real.hasDerivAt_mul_log hN
    have h := h1.comp (h := total) 0 htot
    simpa only [Function.comp_def, total] using h
  have hL : HasDerivAt (fun t : ℝ => ∑ i, (n i + t * (p i - n i)) * μ0 i)
      (∑ i, (p i - n i) * μ0 i) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hlin i).mul_const (μ0 i))
  exact ⟨_, hL.add (((HasDerivAt.fun_sum (fun i _ => hDg i)).sub htotlog).const_mul RT)⟩

/-- A nonnegative point with `N > 0` that is not beaten by any point of the open segment
towards a positive point `p` is itself positive: the `t ln t` term wins near `t = 0`. -/
lemma idealMix_pos_of_segment_min (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT) {n p : ι → ℝ}
    (hn0 : ∀ i, 0 ≤ n i) (hp : ∀ i, 0 < p i) (hN : 0 < ∑ i, n i)
    (hSeg : ∀ t : ℝ, 0 < t → t < 1 →
      idealMixGibbsExt μ0 RT n ≤ idealMixGibbsExt μ0 RT (fun i => n i + t * (p i - n i))) :
    ∀ i, 0 < n i := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨j, hj⟩ := hcon
  have hj0 : n j = 0 := le_antisymm hj (hn0 j)
  have hPpos : 0 < ∑ i, (if n i = 0 then p i else 0) := by
    have hle : (if n j = 0 then p j else 0) ≤ ∑ i, (if n i = 0 then p i else 0) :=
      Finset.single_le_sum (f := fun i => if n i = 0 then p i else 0)
        (fun i _ => by by_cases h : n i = 0 <;> simp [h, (hp i).le]) (Finset.mem_univ j)
    rw [if_pos hj0] at hle
    exact lt_of_lt_of_le (hp j) hle
  obtain ⟨D, hD⟩ := idealMixSmoothPart_hasDerivAt μ0 RT n p hN.ne'
  have hslope := hD.tendsto_slope_zero_right
  have hlog : Tendsto (fun t : ℝ => RT * (∑ i, if n i = 0 then p i else 0) * Real.log t)
      (𝓝[>] (0:ℝ)) atBot :=
    Real.tendsto_log_nhdsGT_zero.const_mul_atBot (mul_pos hRT hPpos)
  have hev1 := (hslope.add_atBot hlog).eventually (Filter.eventually_lt_atBot (0:ℝ))
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioo (0:ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨t, h1, ht⟩ := (hev1.and hev2).exists
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  simp only [smul_eq_mul, zero_add] at h1
  have hmul : t * (t⁻¹ * (idealMixSmoothPart μ0 RT n p t - idealMixSmoothPart μ0 RT n p 0)
      + RT * (∑ i, if n i = 0 then p i else 0) * Real.log t) < 0 :=
    mul_neg_of_pos_of_neg ht0 h1
  have hinv : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
  have hexp : t * (t⁻¹ * (idealMixSmoothPart μ0 RT n p t - idealMixSmoothPart μ0 RT n p 0)
      + RT * (∑ i, if n i = 0 then p i else 0) * Real.log t) =
      idealMixSmoothPart μ0 RT n p t - idealMixSmoothPart μ0 RT n p 0
        + RT * (∑ i, if n i = 0 then p i else 0) * (t * Real.log t) := by
    linear_combination
      (idealMixSmoothPart μ0 RT n p t - idealMixSmoothPart μ0 RT n p 0) * hinv
  rw [hexp] at hmul
  have hsplit := idealMixGibbsExt_line_split μ0 RT n hp ht0
  have hzero := idealMixGibbsExt_eq_smoothPart_zero μ0 RT n p
  have hseg := hSeg t ht0 ht1
  linarith

/-! ### Main results -/

/-- First-order condition: at a positive minimizer of the Gibbs energy on the element fibre,
the chemical potentials balance along every reaction vector. -/
theorem idealMix_stationary_of_isMinOn (μ0 : ι → ℝ) (RT : ℝ) (A : Matrix κ ι ℝ) (b : κ → ℝ)
    {n : ι → ℝ} (hFeas : PositiveFeasible A b n)
    (hMin : IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n)
    {ν : ι → ℝ} (hReact : IsReactionVector A ν) :
    ∑ i, ν i * idealMixChemPot μ0 RT n i = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  obtain ⟨i0⟩ := hι
  have hN : 0 < idealMixTotal n := idealMixTotal_pos hFeas.1 i0
  have hderiv := idealMixGibbsExt_hasDerivAt_line μ0 RT hFeas.1 hN ν
  rw [idealMix_line_deriv_eq μ0 RT hFeas.1 hN ν] at hderiv
  refine IsLocalMin.hasDerivAt_eq_zero ?_ hderiv
  have hev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, 0 < n i + t * ν i := by
    refine Filter.eventually_all.2 (fun i => ?_)
    have hc : Continuous (fun t : ℝ => n i + t * ν i) := by fun_prop
    have ht : Tendsto (fun t : ℝ => n i + t * ν i) (𝓝 0) (𝓝 (n i)) :=
      hc.tendsto' 0 (n i) (by simp)
    exact ht.eventually_const_lt (hFeas.1 i)
  show ∀ᶠ t in 𝓝 (0:ℝ), idealMixGibbsExt μ0 RT (fun i => n i + 0 * ν i)
    ≤ idealMixGibbsExt μ0 RT (fun i => n i + t * ν i)
  filter_upwards [hev] with t ht
  have hfeas : PositiveFeasible A b (fun i => n i + t * ν i) := by
    refine ⟨ht, fun k => ?_⟩
    show ∑ i, A k i * (n i + t * ν i) = b k
    have e : ∑ i, A k i * (n i + t * ν i) = ∑ i, A k i * n i + t * ∑ i, A k i * ν i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [e, hFeas.2 k, hReact k, mul_zero, add_zero]
  have h0 : (fun i => n i + 0 * ν i) = n := by
    funext i
    ring
  rw [h0, ← idealMixGibbs_eq_gibbsExt μ0 RT hFeas.1, ← idealMixGibbs_eq_gibbsExt μ0 RT ht]
  exact (isMinOn_iff.1 hMin) _ hfeas

/-- **Law of mass action.** At a positive Gibbs minimizer,
`Π x_i^{ν_i} = exp(−Δ_rG°/RT)` with `Δ_rG° = Σ ν_i μ_i°`, for every reaction vector `ν`. -/
theorem idealMix_massAction_of_isMinOn (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) {n : ι → ℝ} (hFeas : PositiveFeasible A b n)
    (hMin : IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n)
    {ν : ι → ℝ} (hReact : IsReactionVector A ν) :
    ∏ i, idealMixFraction n i ^ ν i = Real.exp (-(∑ i, ν i * μ0 i) / RT) := by
  have hStat := idealMix_stationary_of_isMinOn μ0 RT A b hFeas hMin hReact
  have hx : ∀ i, 0 < idealMixFraction n i := fun i =>
    div_pos (hFeas.1 i) (idealMixTotal_pos hFeas.1 i)
  have hsplit : ∑ i, ν i * idealMixChemPot μ0 RT n i =
      ∑ i, ν i * μ0 i + RT * ∑ i, Real.log (idealMixFraction n i) * ν i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold idealMixChemPot
    ring
  have hlog : ∑ i, Real.log (idealMixFraction n i) * ν i = -(∑ i, ν i * μ0 i) / RT := by
    rw [eq_div_iff hRT.ne']
    rw [hsplit] at hStat
    linear_combination hStat
  calc ∏ i, idealMixFraction n i ^ ν i
      = ∏ i, Real.exp (Real.log (idealMixFraction n i) * ν i) :=
        Finset.prod_congr rfl (fun i _ => Real.rpow_def_of_pos (hx i) (ν i))
    _ = Real.exp (∑ i, Real.log (idealMixFraction n i) * ν i) := (Real.exp_sum _ _).symm
    _ = Real.exp (-(∑ i, ν i * μ0 i) / RT) := by rw [hlog]

/-- Sufficiency: a positive feasible composition with balanced chemical potentials minimizes
the Gibbs energy over the positive element fibre. -/
theorem idealMix_isMinOn_of_stationary (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 ≤ RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) {n : ι → ℝ} (hFeas : PositiveFeasible A b n)
    (hStat : ∀ ν, IsReactionVector A ν → ∑ i, ν i * idealMixChemPot μ0 RT n i = 0) :
    IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n := by
  refine isMinOn_iff.2 (fun m hm => ?_)
  have hm' : PositiveFeasible A b m := hm
  have h1 : ∑ i, (m i - n i) * idealMixChemPot μ0 RT n i = 0 :=
    hStat _ (isReactionVector_sub hm' hFeas)
  rw [idealMix_sum_sub_mul_chemPot μ0 RT m n] at h1
  have h3 := idealMixGibbs_sub_tangent μ0 RT m n
  have h4 := mul_nonneg hRT (idealMix_kl_nonneg hm'.1 hFeas.1)
  linarith

/-- Uniqueness of the positive Gibbs minimizer for nonzero element totals. -/
theorem idealMix_minimizer_unique (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hb : b ≠ 0) {n m : ι → ℝ}
    (hFeasN : PositiveFeasible A b n) (hFeasM : PositiveFeasible A b m)
    (hMinN : IsMinOn (idealMixGibbs μ0 RT) {x | PositiveFeasible A b x} n)
    (hMinM : IsMinOn (idealMixGibbs μ0 RT) {x | PositiveFeasible A b x} m) :
    m = n := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Subsingleton.elim m n
  obtain ⟨i0⟩ := hι
  have h1 : ∑ i, (m i - n i) * idealMixChemPot μ0 RT n i = 0 :=
    idealMix_stationary_of_isMinOn μ0 RT A b hFeasN hMinN (isReactionVector_sub hFeasM hFeasN)
  rw [idealMix_sum_sub_mul_chemPot μ0 RT m n] at h1
  have h3 := idealMixGibbs_sub_tangent μ0 RT m n
  have hle1 := (isMinOn_iff.1 hMinN) m hFeasM
  have hle2 := (isMinOn_iff.1 hMinM) n hFeasN
  have hRTKL : RT * ∑ i, m i * (Real.log (idealMixFraction m i)
      - Real.log (idealMixFraction n i)) = 0 := by
    linarith
  have hKL : ∑ i, m i * (Real.log (idealMixFraction m i)
      - Real.log (idealMixFraction n i)) = 0 := by
    rcases mul_eq_zero.1 hRTKL with h | h
    · exact absurd h hRT.ne'
    · exact h
  have hfrac := idealMix_fraction_eq_of_kl_zero hFeasM.1 hFeasN.1 hKL
  have hM := idealMixTotal_pos hFeasM.1 i0
  have hscale : ∀ i, m i = idealMixTotal m / idealMixTotal n * n i := by
    intro i
    rw [idealMix_mul_fraction hM i, hfrac i]
    unfold idealMixFraction
    ring
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
  have hk' : b k ≠ 0 := hk
  have hsumk : ∑ i, A k i * m i = idealMixTotal m / idealMixTotal n * ∑ i, A k i * n i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [hscale i]; ring)
  have hc : (idealMixTotal m / idealMixTotal n - 1) * b k = 0 := by
    have hmk := hFeasM.2 k
    rw [hsumk, hFeasN.2 k] at hmk
    rw [sub_mul, one_mul, hmk, sub_self]
  have hc1 : idealMixTotal m / idealMixTotal n = 1 := by
    rcases mul_eq_zero.1 hc with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h hk'
  funext i
  rw [hscale i, hc1, one_mul]

/-- Existence of a positive Gibbs minimizer when atom counts are nonnegative, every species
contains an element, and a positive feasible composition exists. -/
theorem idealMix_exists_isMinOn (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hAtomsNonneg : ∀ k i, 0 ≤ A k i)
    (hEachSpeciesHasAtom : ∀ i, ∃ k, 0 < A k i)
    (hFeasible : ∃ p, PositiveFeasible A b p) :
    ∃ n, PositiveFeasible A b n ∧ IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n := by
  obtain ⟨p, hp, hpb⟩ := hFeasible
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨p, ⟨hp, hpb⟩, isMinOn_iff.2 (fun m _ =>
      le_of_eq (congrArg (idealMixGibbs μ0 RT) (Subsingleton.elim p m)))⟩
  obtain ⟨i0⟩ := hι
  have hcol : ∀ j, 0 < ∑ k, A k j := fun j => by
    obtain ⟨k, hk⟩ := hEachSpeciesHasAtom j
    exact lt_of_lt_of_le hk (Finset.single_le_sum (f := fun k' => A k' j)
      (fun k' _ => hAtomsNonneg k' j) (Finset.mem_univ k))
  have hbound : ∀ n : ι → ℝ, (∀ i, 0 ≤ n i) → (∀ k, ∑ i, A k i * n i = b k) →
      ∀ j, n j ≤ (∑ k, b k) / ∑ k, A k j := by
    intro n hn0 hnb j
    rw [le_div_iff₀ (hcol j)]
    have e : ∑ k, b k = ∑ i, (∑ k, A k i) * n i := by
      calc ∑ k, b k = ∑ k, ∑ i, A k i * n i := Finset.sum_congr rfl (fun k _ => (hnb k).symm)
        _ = ∑ i, ∑ k, A k i * n i := Finset.sum_comm
        _ = ∑ i, (∑ k, A k i) * n i :=
          Finset.sum_congr rfl (fun i _ => (Finset.sum_mul _ _ _).symm)
    rw [e, mul_comm]
    exact Finset.single_le_sum (f := fun i => (∑ k, A k i) * n i)
      (fun i _ => mul_nonneg (Finset.sum_nonneg (fun k _ => hAtomsNonneg k i)) (hn0 i))
      (Finset.mem_univ j)
  have hcpt : IsCompact ({n : ι → ℝ | ∀ i, 0 ≤ n i} ∩ {n | ∀ k, ∑ i, A k i * n i = b k}) := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi (fun j => isCompact_Icc (a := (0:ℝ)) (b := (∑ k, b k) / ∑ k, A k j)))
      (IsClosed.inter ?_ ?_) ?_
    · simp only [Set.setOf_forall]
      exact isClosed_iInter (fun i => isClosed_le continuous_const (continuous_apply i))
    · simp only [Set.setOf_forall]
      exact isClosed_iInter (fun k => isClosed_eq
        (continuous_finsetSum _ (fun i _ => continuous_const.mul (continuous_apply i)))
        continuous_const)
    · intro n hn
      exact Set.mem_univ_pi.2 (fun j => ⟨hn.1 j, hbound n hn.1 hn.2 j⟩)
  obtain ⟨n, hnK, hnmin⟩ := hcpt.exists_isMinOn ⟨p, fun i => (hp i).le, hpb⟩
    (idealMixGibbsExt_continuous μ0 RT).continuousOn
  have hn0 : ∀ i, 0 ≤ n i := hnK.1
  have hnb : ∀ k, ∑ i, A k i * n i = b k := hnK.2
  have hNpos : 0 < ∑ i, n i := by
    rcases (Finset.sum_nonneg (fun i _ => hn0 i) : (0:ℝ) ≤ ∑ i, n i).lt_or_eq with h | h
    · exact h
    · exfalso
      have hz : ∀ i, n i = 0 := fun i =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn0 i)).1 h.symm i (Finset.mem_univ i)
      obtain ⟨k, hk⟩ := hEachSpeciesHasAtom i0
      have hbk : 0 < b k := by
        rw [← hpb k]
        exact lt_of_lt_of_le (mul_pos hk (hp i0))
          (Finset.single_le_sum (f := fun i => A k i * p i)
            (fun i _ => mul_nonneg (hAtomsNonneg k i) (hp i).le) (Finset.mem_univ i0))
      have hbk0 := hnb k
      simp only [hz, mul_zero, Finset.sum_const_zero] at hbk0
      linarith
  have hseg : ∀ t : ℝ, 0 < t → t < 1 →
      idealMixGibbsExt μ0 RT n ≤ idealMixGibbsExt μ0 RT (fun i => n i + t * (p i - n i)) := by
    intro t ht0 ht1
    apply (isMinOn_iff.1 hnmin)
    refine ⟨fun i => ?_, fun k => ?_⟩
    · show 0 ≤ n i + t * (p i - n i)
      have e : n i + t * (p i - n i) = (1 - t) * n i + t * p i := by ring
      rw [e]
      exact add_nonneg (mul_nonneg (by linarith) (hn0 i)) (mul_nonneg ht0.le (hp i).le)
    · show ∑ i, A k i * (n i + t * (p i - n i)) = b k
      have e : ∑ i, A k i * (n i + t * (p i - n i)) =
          ∑ i, A k i * n i + t * (∑ i, A k i * p i - ∑ i, A k i * n i) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [e, hnb k, hpb k]
      ring
  have hpos : ∀ i, 0 < n i := idealMix_pos_of_segment_min μ0 hRT hn0 hp hNpos hseg
  refine ⟨n, ⟨hpos, hnb⟩, isMinOn_iff.2 (fun m hm => ?_)⟩
  have hm' : PositiveFeasible A b m := hm
  rw [idealMixGibbs_eq_gibbsExt μ0 RT hpos, idealMixGibbs_eq_gibbsExt μ0 RT hm'.1]
  exact (isMinOn_iff.1 hnmin) m ⟨fun i => (hm'.1 i).le, hm'.2⟩

/-- Existence and uniqueness of the positive equilibrium composition. -/
theorem idealMix_existsUnique_minimizer (μ0 : ι → ℝ) {RT : ℝ} (hRT : 0 < RT)
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (hb : b ≠ 0) (hAtomsNonneg : ∀ k i, 0 ≤ A k i)
    (hEachSpeciesHasAtom : ∀ i, ∃ k, 0 < A k i)
    (hFeasible : ∃ p, PositiveFeasible A b p) :
    ∃! n, PositiveFeasible A b n ∧
      IsMinOn (idealMixGibbs μ0 RT) {m | PositiveFeasible A b m} n := by
  obtain ⟨n, hn, hmin⟩ :=
    idealMix_exists_isMinOn μ0 hRT A b hAtomsNonneg hEachSpeciesHasAtom hFeasible
  exact ⟨n, ⟨hn, hmin⟩, fun m hm => idealMix_minimizer_unique μ0 hRT A b hb hn hm.1 hmin hm.2⟩

end Coelestis.Thermodynamics
