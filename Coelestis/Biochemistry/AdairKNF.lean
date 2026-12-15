import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# BC-09 · Adair saturation and the equilibrium KNF sequential model

For a macromolecule with a positive number of sites and equilibrium occupancy weights βᵢ xⁱ,
the Adair saturation is the mean occupancy divided by the site count. The strictly positive
aggregate coefficients βᵢ already include site multiplicity. Log-concentration differentiation
gives the occupancy variance divided by the site count. The Hill slope bound uses i² ≤ n i.
Binomial coefficients give the independent identical-site isotherm.

In the equilibrium KNF model, occupancy selects the subunit conformation, and microstate weights
factor into intrinsic binding factors and normalized pairwise contact factors. Summing over
occupancy classes gives the Adair coefficients. Conformational kinetics are outside this model.
-/

namespace Coelestis.Biochemistry

open Finset

/-- Unnormalized occupancy moment. Moment zero is the binding polynomial. -/
noncomputable def adairMoment (n : ℕ) (β : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (n + 1), (i : ℝ) ^ k * (β i * x ^ i)

/-- Fractional saturation, the normalized occupancy first moment per site. -/
noncomputable def adairSaturation (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  adairMoment n β x 1 / ((n : ℝ) * adairMoment n β x 0)

/-- The derivative of the log odds of occupancy with respect to log concentration. -/
noncomputable def adairHillSlope (n : ℕ) (β : ℕ → ℝ) (x : ℝ) : ℝ :=
  deriv (fun u => Real.log (adairSaturation n β (Real.exp u) /
    (1 - adairSaturation n β (Real.exp u)))) (Real.log x)

private lemma adair_moment_pos (n k i : ℕ) (hi : i ≤ n)
    (β : ℕ → ℝ) (hβ : ∀ j ≤ n, 0 < β j) (x : ℝ) (hx : 0 < x)
    (hk : 0 < (i : ℝ) ^ k) : 0 < adairMoment n β x k := by
  refine sum_pos' (fun j hj => ?_) ⟨i, mem_range.mpr (by omega), ?_⟩
  · exact mul_nonneg (by positivity) (mul_nonneg (hβ j (by simpa using hj)).le (by positivity))
  · exact mul_pos hk (mul_pos (hβ i hi) (by positivity))

private lemma adair_moment_log_deriv (n k : ℕ) (β : ℕ → ℝ) (u : ℝ) :
    HasDerivAt (fun v => adairMoment n β (Real.exp v) k)
      (adairMoment n β (Real.exp u) (k + 1)) u := by
  have h (i : ℕ) :
      HasDerivAt (fun v => ((i : ℝ) ^ k * β i) * Real.exp (v * i))
        (((i : ℝ) ^ k * β i) * (Real.exp (u * i) * i)) u := by
    simpa using (((Real.hasDerivAt_exp (u * i)).comp u
      ((hasDerivAt_id u).mul_const (i : ℝ))).const_mul ((i : ℝ) ^ k * β i))
  have hsum := HasDerivAt.sum (u := range (n + 1)) (fun i _ => h i)
  convert hsum using 1
  · ext v
    rw [Finset.sum_apply]
    unfold adairMoment
    apply sum_congr rfl
    intro i _
    rw [mul_comm v (i : ℝ), Real.exp_natCast_mul]
    ring
  · unfold adairMoment
    apply sum_congr rfl
    intro i _
    rw [mul_comm u (i : ℝ), Real.exp_natCast_mul, pow_succ]
    ring

private lemma adair_variance_pos (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) (x : ℝ) (hx : 0 < x) :
    0 < adairMoment n β x 2 * adairMoment n β x 0 - adairMoment n β x 1 ^ 2 := by
  let Z := adairMoment n β x 0
  let M := adairMoment n β x 1
  have hZ : 0 < Z := adair_moment_pos n 0 0 (by omega) β hβ x hx (by norm_num)
  have hM : 0 < M := adair_moment_pos n 1 1 (by omega) β hβ x hx (by norm_num)
  have hv : 0 < ∑ i ∈ range (n + 1), ((i : ℝ) * Z - M) ^ 2 * (β i * x ^ i) := by
    refine sum_pos' (fun i hi => ?_) ⟨0, by simp, ?_⟩
    · exact mul_nonneg (sq_nonneg _) (mul_nonneg (hβ i (by simpa using hi)).le (by positivity))
    · simp only [Nat.cast_zero, zero_mul, zero_sub, pow_zero, mul_one, neg_sq]
      exact mul_pos (by positivity) (hβ 0 (by omega))
  have heq : (∑ i ∈ range (n + 1), ((i : ℝ) * Z - M) ^ 2 * (β i * x ^ i)) =
      Z ^ 2 * adairMoment n β x 2 - (2 * Z * M) * M + M ^ 2 * Z := by
    have h (k : ℕ) (a : ℝ) : a * adairMoment n β x k =
        ∑ i ∈ range (n + 1), a * ((i : ℝ) ^ k * (β i * x ^ i)) := by
      simp [adairMoment, mul_sum]
    change _ = Z ^ 2 * adairMoment n β x 2 - (2 * Z * M) *
      adairMoment n β x 1 + M ^ 2 * adairMoment n β x 0
    rw [h 2 (Z ^ 2), h 1 (2 * Z * M), h 0 (M ^ 2), ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hfact : Z ^ 2 * adairMoment n β x 2 - (2 * Z * M) * M + M ^ 2 * Z =
      Z * (adairMoment n β x 2 * Z - M ^ 2) := by ring
  rw [heq, hfact] at hv
  exact pos_of_mul_pos_right hv hZ.le

/-- Log-concentration derivative of saturation equals occupancy variance divided by site count. -/
theorem adair_saturation_log_deriv (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) (u : ℝ) :
    HasDerivAt (fun v => adairSaturation n β (Real.exp v))
      ((adairMoment n β (Real.exp u) 2 * adairMoment n β (Real.exp u) 0 -
          adairMoment n β (Real.exp u) 1 ^ 2) /
        ((n : ℝ) * adairMoment n β (Real.exp u) 0 ^ 2)) u := by
  have hZ := adair_moment_pos n 0 0 (by omega) β hβ (Real.exp u) (Real.exp_pos _) (by norm_num)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := (adair_moment_log_deriv n 1 β u).div
    ((adair_moment_log_deriv n 0 β u).const_mul (n : ℝ)) (ne_of_gt (mul_pos hn' hZ))
  unfold adairSaturation
  convert h using 1
  field_simp

/-- Adair saturation strictly increases at positive free ligand concentrations. -/
theorem adair_saturation_strictMonoOn (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) :
    StrictMonoOn (adairSaturation n β) (Set.Ioi 0) := by
  have hmono : StrictMono (fun u => adairSaturation n β (Real.exp u)) :=
    strictMono_of_deriv_pos fun u => by
      rw [(adair_saturation_log_deriv n hn β hβ u).deriv]
      exact div_pos (adair_variance_pos n hn β hβ _ (Real.exp_pos _))
        (mul_pos (by exact_mod_cast hn) (sq_pos_of_pos
          (adair_moment_pos n 0 0 (by omega) β hβ _ (Real.exp_pos _) (by norm_num))))
  intro x hx y hy hxy
  have h := hmono (Real.strictMonoOn_log hx hy hxy)
  simpa [Real.exp_log (show 0 < x from hx), Real.exp_log (show 0 < y from hy)] using h

/-- Binomial Adair coefficients give the independent identical-site isotherm. -/
theorem adair_saturation_binomial (n : ℕ) (hn : 0 < n) (K x : ℝ)
    (hK : 0 ≤ K) (hx : 0 ≤ x) :
    adairSaturation n (fun i => (n.choose i : ℝ) * K ^ i) x = K * x / (1 + K * x) := by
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
  have hmatch (k : ℕ) : adairMoment n (fun i => (n.choose i : ℝ) * K ^ i) x k =
      ∑ i ∈ range (n + 1), (i : ℝ) ^ k * (n.choose i : ℝ) * t ^ i := by
    unfold adairMoment
    refine sum_congr rfl fun i _ => ?_
    simp [t, mul_pow]
    ring
  unfold adairSaturation
  rw [hmatch, hmatch]
  simp only [pow_one, pow_zero, one_mul]
  rw [hB, hP]
  change _ = t / (1 + t)
  have hbase : 0 < 1 + t := by dsimp [t]; positivity
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (1 + t) ^ n = (1 + t) ^ (n - 1) * (1 + t) by
    rw [← pow_succ, show n - 1 + 1 = n by omega]]
  field_simp

private lemma adair_complement_pos (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) (x : ℝ) (hx : 0 < x) :
    0 < (n : ℝ) * adairMoment n β x 0 - adairMoment n β x 1 := by
  unfold adairMoment
  simp only [pow_zero, one_mul, pow_one, mul_sum, ← sum_sub_distrib, ← sub_mul]
  refine sum_pos' (fun i hi => ?_) ⟨0, by simp, ?_⟩
  · have hle : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by simpa using hi)
    exact mul_nonneg (sub_nonneg.mpr hle)
      (mul_nonneg (hβ i (by simpa using hi)).le (by positivity))
  · simp only [Nat.cast_zero, sub_zero, pow_zero, mul_one]
    exact mul_pos (by exact_mod_cast hn) (hβ 0 (by omega))

/-- The Hill slope is site count times variance divided by the product of mean bound and free counts. -/
theorem adair_hill_slope_eq (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) (x : ℝ) (hx : 0 < x) :
    adairHillSlope n β x =
      (n : ℝ) * (adairMoment n β x 2 * adairMoment n β x 0 - adairMoment n β x 1 ^ 2) /
        (adairMoment n β x 1 * ((n : ℝ) * adairMoment n β x 0 - adairMoment n β x 1)) := by
  let u := Real.log x
  let y := fun v => adairSaturation n β (Real.exp v)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hZ (z : ℝ) (hz : 0 < z) : 0 < adairMoment n β z 0 :=
    adair_moment_pos n 0 0 (by omega) β hβ z hz (by norm_num)
  have hM (z : ℝ) (hz : 0 < z) : 0 < adairMoment n β z 1 :=
    adair_moment_pos n 1 1 (by omega) β hβ z hz (by norm_num)
  have hs (v : ℝ) : 0 < y v ∧ 0 < 1 - y v := by
    have hden := mul_pos hn' (hZ (Real.exp v) (Real.exp_pos v))
    constructor
    · exact div_pos (hM (Real.exp v) (Real.exp_pos v)) hden
    · apply sub_pos.mpr
      rw [show y v = adairMoment n β (Real.exp v) 1 /
        ((n : ℝ) * adairMoment n β (Real.exp v) 0) by rfl, div_lt_iff₀ hden, one_mul]
      exact sub_pos.mp (adair_complement_pos n hn β hβ _ (Real.exp_pos v))
  have hd := adair_saturation_log_deriv n hn β hβ u
  have hlog := (hd.log (hs u).1.ne').sub ((hd.const_sub (1 : ℝ)).log (hs u).2.ne')
  have hfun : (fun v => Real.log (y v / (1 - y v))) =
      (fun v => Real.log (y v) - Real.log (1 - y v)) := by
    funext v
    exact Real.log_div (hs v).1.ne' (hs v).2.ne'
  unfold adairHillSlope
  change deriv (fun v => Real.log (y v / (1 - y v))) u = _
  rw [hfun]
  change deriv ((fun v => Real.log (y v)) - (fun v => Real.log (1 - y v))) u = _
  rw [hlog.deriv]
  dsimp only [y, u]
  rw [Real.exp_log hx]
  have hcomp := adair_complement_pos n hn β hβ x hx
  have hpart := hZ x hx
  have hbound := hM x hx
  have hscale : (n : ℝ) * adairMoment n β x 0 ≠ 0 := (mul_pos hn' hpart).ne'
  unfold adairSaturation
  have hcomp' : adairMoment n β x 0 * (n : ℝ) - adairMoment n β x 1 ≠ 0 := by
    simpa only [mul_comm] using hcomp.ne'
  field_simp [hn'.ne', hpart.ne', hbound.ne', hcomp.ne', hcomp']
  ring

/-- The Hill slope is at most the number of sites for the Adair occupancy model. -/
theorem adair_hill_slope_le (n : ℕ) (hn : 0 < n)
    (β : ℕ → ℝ) (hβ : ∀ i ≤ n, 0 < β i) (x : ℝ) (hx : 0 < x) :
    adairHillSlope n β x ≤ n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hZ := adair_moment_pos n 0 0 (by omega) β hβ x hx (by norm_num)
  have hM := adair_moment_pos n 1 1 (by omega) β hβ x hx (by norm_num)
  have hsecond : adairMoment n β x 2 ≤ (n : ℝ) * adairMoment n β x 1 := by
    unfold adairMoment
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hle : (i : ℝ) ≤ n := by exact_mod_cast (show i ≤ n by simpa using hi)
    rw [pow_one, sq, ← mul_assoc (n : ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by positivity))
      (mul_nonneg (hβ i (by simpa using hi)).le (by positivity))
  rw [adair_hill_slope_eq n hn β hβ x hx,
    div_le_iff₀ (mul_pos hM (adair_complement_pos n hn β hβ x hx))]
  have hprod := mul_le_mul_of_nonneg_right hsecond hZ.le
  have hscaled := mul_le_mul_of_nonneg_left hprod hn'.le
  linarith only [show (n : ℝ) * (adairMoment n β x 2 * adairMoment n β x 0) ≤
    n * (n * adairMoment n β x 1 * adairMoment n β x 0) from hscaled]

/-- KNF microstate's concentration-independent factor. A member of the occupied-site set
has changed conformation. The contact constants are normalized to the empty-empty contact
factor of one. The contact list represents each physical contact once. -/
noncomputable def knfFactor (n : ℕ) (contacts : Finset (Fin n × Fin n))
    (K mixed both : ℝ) (occupied : Finset (Fin n)) : ℝ :=
  K ^ occupied.card * ∏ e ∈ contacts,
    if e.1 ∈ occupied then (if e.2 ∈ occupied then both else mixed)
    else (if e.2 ∈ occupied then mixed else 1)

/-- Aggregate KNF coefficient for occupancy i, by summing the corresponding microstates. -/
noncomputable def knfAdairCoefficient (n : ℕ) (contacts : Finset (Fin n × Fin n))
    (K mixed both : ℝ) (i : ℕ) : ℝ :=
  ∑ occupied ∈ ((univ : Finset (Fin n)).powersetCard i), knfFactor n contacts K mixed both occupied

/-- The KNF contact model has the Adair moments obtained by grouping occupancy classes. -/
theorem knf_adair_moment (n : ℕ) (contacts : Finset (Fin n × Fin n))
    (K mixed both x : ℝ) (k : ℕ) :
    adairMoment n (knfAdairCoefficient n contacts K mixed both) x k =
      ∑ occupied ∈ ((univ : Finset (Fin n)).powerset),
        (occupied.card : ℝ) ^ k * (knfFactor n contacts K mixed both occupied * x ^ occupied.card) := by
  let states := (univ : Finset (Fin n)).powerset
  have hmaps (s : Finset (Fin n)) (_ : s ∈ states) : s.card ∈ range (n + 1) := by
    have hc := card_le_univ s
    simp only [Fintype.card_fin] at hc
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps]
  unfold adairMoment knfAdairCoefficient
  refine sum_congr rfl fun i _ => ?_
  have hf : states.filter (fun s => s.card = i) =
      (univ : Finset (Fin n)).powersetCard i := by
    ext s
    simp [states, mem_powersetCard]
  rw [← hf, sum_mul, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [(mem_filter.mp hs).2]

/-- A KNF dimer with one contact. At unit intrinsic affinity and unit double-occupancy factor,
a mixed contact factor greater than one yields a Hill slope below one at half saturation. -/
theorem knf_dimer_negative_cooperativity (mixed : ℝ) (hmixed : 1 < mixed) :
    let β := knfAdairCoefficient 2 {(0, 1)} 1 mixed 1
    adairSaturation 2 β 1 = 1 / 2 ∧ adairHillSlope 2 β 1 < 1 := by
  dsimp only
  let β := knfAdairCoefficient 2 {(0, 1)} 1 mixed 1
  change adairSaturation 2 β 1 = 1 / 2 ∧ adairHillSlope 2 β 1 < 1
  have h0 : β 0 = 1 := by
    simp [β, knfAdairCoefficient, knfFactor]
  have hs : (univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have ht : (univ : Finset (Fin 2)).powersetCard 2 = {{0, 1}} := by decide
  have h1 : β 1 = 2 * mixed := by
    simp [β, knfAdairCoefficient, hs, knfFactor]
    ring
  have h2 : β 2 = 1 := by
    simp [β, knfAdairCoefficient, ht, knfFactor]
  have hp (i : ℕ) (hi : i ≤ 2) : 0 < β i := by
    interval_cases i
    · simp [h0]
    · rw [h1]
      linarith
    · simp [h2]
  have hden : 0 < 2 + 2 * mixed := by linarith
  constructor
  · simp only [adairSaturation, adairMoment, sum_range_succ, sum_range_zero, zero_add, h0, h1, h2]
    norm_num
    field_simp
    ring
  · rw [adair_hill_slope_eq 2 (by norm_num) β hp 1 one_pos]
    simp only [adairMoment, sum_range_succ, sum_range_zero, zero_add, h0, h1, h2]
    norm_num
    rw [div_lt_iff₀ (by nlinarith)]
    nlinarith

end Coelestis.Biochemistry
