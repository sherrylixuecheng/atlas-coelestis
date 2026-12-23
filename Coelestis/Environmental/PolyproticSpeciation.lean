import ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# General n-protic speciation: Bjerrum fractions (EG-01 extension)

**Theory.** An acid `HₙA` with stepwise dissociation constants `K₁, …, Kₙ` in a solution with
hydrogen-ion concentration `h = [H⁺]`. With the cumulative products `β_k = K₁ ⋯ K_k` (`β₀ = 1`),
the mole fraction of the species `H_{n−k}A^{k−}` is

  `α_k(h) = h^{n−k} β_k / D(h)`,   `D(h) = Σ_{j=0}^{n} h^{n−j} β_j`.

This file proves, for every `n`:
* `α_k > 0` and `Σ_k α_k = 1` (`speciesFraction_pos`, `speciesFraction_sum_one`);
* the fully protonated fraction `α₀` is strictly increasing in `h` and the fully deprotonated
  fraction `α_n` strictly decreasing in `h` (`n ≥ 1`); with `h = 10^{−pH}` this is the statement
  in pH: `α₀` strictly decreases and `α_n` strictly increases with pH
  (`speciesFraction_zero_strictAnti_pH`, `speciesFraction_top_strictMono_pH`);
* every interior fraction `α_k`, `0 < k < n`, has exactly one maximiser `h* > 0`
  (`speciesFraction_interior_unique_max`), and `h*` is characterized as the unique positive root
  of the stationarity polynomial
  `F_k(h) = Σ_j (j − k) h^{n−j} β_j`
  (`speciesFraction_le_of_stationary`, `speciationStationary_eq_zero_of_isMax`). Equivalently the
  maximum of `α_k` is where the mean number of released protons `Σ_j j α_j` equals `k`.

**What happens to the rule "α_k is maximal at h² = K_k K_{k+1}".** It is exact for the diprotic
case `n = 2, k = 1` (`speciesFraction_two_isMax_iff`, reusing the imported EG-01.7
`alpha1_max_iff`), with no ordering of the constants needed. It is false in general: for every
triprotic acid (`n = 3`) with positive constants, whatever their order, `α₁` is *not* maximal at
`h = √(K₁K₂)` (`triprotic_not_max_at_geometric_mean`), because there
`F₁(h) = 2K₁K₂K₃ ≠ 0`. The rule is the two-species approximation that neglects all species other
than `k − 1, k, k + 1`; it is accurate only when neighbouring constants are well separated. The
hypothesis `K_k > K_{k+1}` is not needed for existence or uniqueness of the maximum, and does not
make the rule exact.

**Setting and assumptions.** Ideal dilute solution (concentrations stand for activities), all
species of one acid in equilibrium. `hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j` (positive dissociation
constants; `K` is indexed from 1), `0 < h`. The pH form uses `h = 10^{−pH}` in standard
concentration units. Interior fractions need `0 < k < n`.

**Version.** Exact closed-form fractions for a single n-protic acid. The maximum is stated in the
variable `h`; since `h ↦ −log₁₀ h` is a bijection of `(0, ∞)` onto `ℝ`, "unique maximiser in h" and
"unique maximiser in pH" are the same statement.

**Proof sketch.** Sum and positivity are algebra. Monotonicity of `α₀`, `α_n` compares the sums
term by term. For the maximum, `1/α_k = Σ_j c_j t^{k−j}` in `t = h/h*` is a sum of exponentials in
`ln h`; the tangent inequality `e^u ≥ 1 + u` (strict for `u ≠ 0`) applied termwise, together with
`F_k(h*) = 0`, gives `α_k(h) ≤ α_k(h*)` with equality only at `h = h*`. A root exists by the
intermediate value theorem: `F_k(0) = (n − k)β_n > 0` and `F_k(b) < 0` for large `b`.

**Not covered.** Activity corrections, ionic strength, mixtures of acids, water autoionization
and charge balance (AN-01); a closed form of the maximiser for `n ≥ 3`; error bounds for the
approximation `h*² ≈ K_k K_{k+1}`.

Catalogue id: EG-12 (extension of EG-01). Written by Claude Opus 5.5 medium.
Source to be checked (Bjerrum's speciation fractions; triage cites Bjerrum 1914 and Butler 1964,
not verified here).
-/

set_option autoImplicit false

namespace Coelestis.Environmental


/-- Cumulative dissociation product `β_k = K₁ ⋯ K_k`, with `β₀ = 1`. -/
noncomputable def cumDissoc (K : ℕ → ℝ) (k : ℕ) : ℝ := ∏ j ∈ Finset.Icc 1 k, K j

/-- Unnormalized weight `h^{n−k} β_k` of the species that has released `k` protons. -/
noncomputable def speciesWeight (n : ℕ) (K : ℕ → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  h ^ (n - k) * cumDissoc K k

/-- Bjerrum denominator `D(h) = Σ_{j=0}^{n} h^{n−j} β_j`. -/
noncomputable def speciationDenom (n : ℕ) (K : ℕ → ℝ) (h : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), speciesWeight n K h j

/-- Mole fraction `α_k(h)` of the species that has released `k` protons. -/
noncomputable def speciesFraction (n : ℕ) (K : ℕ → ℝ) (h : ℝ) (k : ℕ) : ℝ :=
  speciesWeight n K h k / speciationDenom n K h

/-- Stationarity polynomial `F_k(h) = Σ_j (j − k) h^{n−j} β_j`; it vanishes exactly where the mean
number of released protons equals `k`. -/
noncomputable def speciationStationary (n : ℕ) (K : ℕ → ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - k) * speciesWeight n K h j

theorem cumDissoc_zero (K : ℕ → ℝ) : cumDissoc K 0 = 1 := by
  simp [cumDissoc]

theorem cumDissoc_succ (K : ℕ → ℝ) (k : ℕ) : cumDissoc K (k + 1) = cumDissoc K k * K (k + 1) :=
  Finset.prod_Icc_succ_top (by omega) K

theorem cumDissoc_pos {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {k : ℕ}
    (hkn : k ≤ n) : 0 < cumDissoc K k :=
  Finset.prod_pos fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
    exact hK j (Finset.mem_Icc.mpr ⟨h1, h2.trans hkn⟩)

theorem speciesWeight_pos {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {h : ℝ}
    (hh : 0 < h) {k : ℕ} (hkn : k ≤ n) : 0 < speciesWeight n K h k :=
  mul_pos (pow_pos hh _) (cumDissoc_pos hK hkn)

theorem speciationDenom_pos {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {h : ℝ}
    (hh : 0 < h) : 0 < speciationDenom n K h :=
  Finset.sum_pos (fun j hj => speciesWeight_pos hK hh (Nat.lt_add_one_iff.mp (Finset.mem_range.mp hj)))
    Finset.nonempty_range_add_one

theorem speciesFraction_pos {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {h : ℝ}
    (hh : 0 < h) {k : ℕ} (hkn : k ≤ n) : 0 < speciesFraction n K h k :=
  div_pos (speciesWeight_pos hK hh hkn) (speciationDenom_pos hK hh)

/-- The Bjerrum fractions of an n-protic acid sum to one. -/
theorem speciesFraction_sum_one {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {h : ℝ}
    (hh : 0 < h) : ∑ k ∈ Finset.range (n + 1), speciesFraction n K h k = 1 := by
  unfold speciesFraction
  rw [← Finset.sum_div]
  exact div_self (speciationDenom_pos hK hh).ne'

/-- `x^n y^{n−k} ≤ y^n x^{n−k}` for `0 < x < y`, strictly when `k ≠ 0`. -/
private lemma cross_pow {x y : ℝ} (hx : 0 < x) (hxy : x < y) {n k : ℕ} (hkn : k ≤ n) :
    x ^ n * y ^ (n - k) ≤ y ^ n * x ^ (n - k) ∧
      (k ≠ 0 → x ^ n * y ^ (n - k) < y ^ n * x ^ (n - k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by omega⟩
  rw [Nat.add_sub_cancel, pow_add, pow_add]
  have hpos : 0 < x ^ m * y ^ m := by have := hx.trans hxy; positivity
  constructor
  · have hle : x ^ k ≤ y ^ k := pow_le_pow_left₀ hx.le hxy.le k
    calc x ^ m * x ^ k * y ^ m = (x ^ m * y ^ m) * x ^ k := by ring
      _ ≤ (x ^ m * y ^ m) * y ^ k := mul_le_mul_of_nonneg_left hle hpos.le
      _ = y ^ m * y ^ k * x ^ m := by ring
  · intro hk
    have hlt : x ^ k < y ^ k := pow_lt_pow_left₀ hxy hx.le hk
    calc x ^ m * x ^ k * y ^ m = (x ^ m * y ^ m) * x ^ k := by ring
      _ < (x ^ m * y ^ m) * y ^ k := mul_lt_mul_of_pos_left hlt hpos
      _ = y ^ m * y ^ k * x ^ m := by ring

/-- The fully protonated fraction `α₀` is strictly increasing in `h` (`n ≥ 1`). -/
theorem speciesFraction_zero_strictMonoOn {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    (hn : 0 < n) : StrictMonoOn (fun h => speciesFraction n K h 0) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  show speciesWeight n K x 0 / speciationDenom n K x < speciesWeight n K y 0 / speciationDenom n K y
  rw [div_lt_div_iff₀ (speciationDenom_pos hK hx') (speciationDenom_pos hK hy')]
  unfold speciationDenom
  rw [Finset.mul_sum, Finset.mul_sum]
  have key : ∀ j ∈ Finset.range (n + 1),
      speciesWeight n K x 0 * speciesWeight n K y j = (x ^ n * y ^ (n - j)) * cumDissoc K j ∧
      speciesWeight n K y 0 * speciesWeight n K x j = (y ^ n * x ^ (n - j)) * cumDissoc K j := by
    intro j _
    simp only [speciesWeight, Nat.sub_zero, cumDissoc_zero]
    constructor <;> ring
  apply Finset.sum_lt_sum
  · intro j hj
    have hjn := Nat.lt_add_one_iff.mp (Finset.mem_range.mp hj)
    rw [(key j hj).1, (key j hj).2]
    exact mul_le_mul_of_nonneg_right (cross_pow hx' hxy hjn).1 (cumDissoc_pos hK hjn).le
  · refine ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_⟩
    rw [(key n (Finset.mem_range.mpr (Nat.lt_succ_self n))).1,
      (key n (Finset.mem_range.mpr (Nat.lt_succ_self n))).2]
    exact mul_lt_mul_of_pos_right ((cross_pow hx' hxy le_rfl).2 hn.ne') (cumDissoc_pos hK le_rfl)

/-- The fully deprotonated fraction `α_n` is strictly decreasing in `h` (`n ≥ 1`). -/
theorem speciesFraction_top_strictAntiOn {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    (hn : 0 < n) : StrictAntiOn (fun h => speciesFraction n K h n) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  show speciesWeight n K y n / speciationDenom n K y < speciesWeight n K x n / speciationDenom n K x
  have hW : speciesWeight n K y n = speciesWeight n K x n := by simp [speciesWeight]
  rw [hW]
  refine div_lt_div_of_pos_left (speciesWeight_pos hK hx' le_rfl) (speciationDenom_pos hK hx') ?_
  unfold speciationDenom
  apply Finset.sum_lt_sum
  · intro j hj
    have hjn := Nat.lt_add_one_iff.mp (Finset.mem_range.mp hj)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx'.le hxy.le _) (cumDissoc_pos hK hjn).le
  · refine ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), ?_⟩
    exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxy hx'.le (by omega))
      (cumDissoc_pos hK (Nat.zero_le n))

private lemma hydrogen_order {p q : ℝ} (hpq : p < q) : (10 : ℝ) ^ (-q) < 10 ^ (-p) :=
  Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg hpq)

/-- In pH (`h = 10^{−pH}`): the fully protonated fraction strictly decreases with pH. -/
theorem speciesFraction_zero_strictAnti_pH {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    (hn : 0 < n) : StrictAnti (fun p : ℝ => speciesFraction n K ((10 : ℝ) ^ (-p)) 0) := by
  intro p q hpq
  exact speciesFraction_zero_strictMonoOn hK hn (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (by norm_num) _))
    (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (by norm_num) _)) (hydrogen_order hpq)

/-- In pH (`h = 10^{−pH}`): the fully deprotonated fraction strictly increases with pH. -/
theorem speciesFraction_top_strictMono_pH {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    (hn : 0 < n) : StrictMono (fun p : ℝ => speciesFraction n K ((10 : ℝ) ^ (-p)) n) := by
  intro p q hpq
  exact speciesFraction_top_strictAntiOn hK hn (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (by norm_num) _))
    (Set.mem_Ioi.mpr (Real.rpow_pos_of_pos (by norm_num) _)) (hydrogen_order hpq)

/-- Tangent-line inequality `B (1 + ln A − ln B) ≤ A`, strict when `ln A ≠ ln B`. -/
private lemma tangent_log {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    B * (1 + (Real.log A - Real.log B)) ≤ A ∧
      (Real.log A - Real.log B ≠ 0 → B * (1 + (Real.log A - Real.log B)) < A) := by
  have hB0 : B ≠ 0 := hB.ne'
  have hAB : B * (A / B) = A := mul_div_cancel₀ A hB0
  have hlog : Real.log (A / B) = Real.log A - Real.log B := Real.log_div hA.ne' hB0
  have hexp : Real.exp (Real.log (A / B)) = A / B := Real.exp_log (div_pos hA hB)
  constructor
  · have h1 := Real.add_one_le_exp (Real.log (A / B))
    rw [hexp, hlog] at h1
    calc B * (1 + (Real.log A - Real.log B)) ≤ B * (A / B) :=
          mul_le_mul_of_nonneg_left (by linarith) hB.le
      _ = A := hAB
  · intro hne
    have h1 := Real.add_one_lt_exp (show Real.log (A / B) ≠ 0 by rwa [hlog])
    rw [hexp, hlog] at h1
    calc B * (1 + (Real.log A - Real.log B)) < B * (A / B) :=
          mul_lt_mul_of_pos_left (by linarith) hB
      _ = A := hAB

private lemma log_speciesWeight {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {z : ℝ}
    (hz : 0 < z) {i : ℕ} (hin : i ≤ n) :
    Real.log (speciesWeight n K z i) = ((n : ℝ) - i) * Real.log z + Real.log (cumDissoc K i) := by
  unfold speciesWeight
  rw [Real.log_mul (pow_pos hz _).ne' (cumDissoc_pos hK hin).ne', Real.log_pow, Nat.cast_sub hin]

private lemma log_cross {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    Real.log (speciesWeight n K x j * speciesWeight n K y k) -
        Real.log (speciesWeight n K y j * speciesWeight n K x k) =
      ((k : ℝ) - j) * (Real.log x - Real.log y) := by
  rw [Real.log_mul (speciesWeight_pos hK hx hj).ne' (speciesWeight_pos hK hy hk).ne',
    Real.log_mul (speciesWeight_pos hK hy hj).ne' (speciesWeight_pos hK hx hk).ne',
    log_speciesWeight hK hx hj, log_speciesWeight hK hy hk, log_speciesWeight hK hy hj,
    log_speciesWeight hK hx hk]
  ring

/-- **Maximum at a stationary point.** If `h* > 0` is a root of the stationarity polynomial
`F_k`, then `α_k(h) ≤ α_k(h*)` for every `h > 0`, with equality only at `h = h*`. -/
theorem speciesFraction_le_of_stationary {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n) {hs : ℝ} (hhs : 0 < hs)
    (hF : speciationStationary n K k hs = 0) {h : ℝ} (hh : 0 < h) :
    speciesFraction n K h k ≤ speciesFraction n K hs k ∧
      (speciesFraction n K h k = speciesFraction n K hs k ↔ h = hs) := by
  have hterm : ∀ j ∈ Finset.range (n + 1),
      speciesWeight n K h k * speciesWeight n K hs j *
          (1 + ((k : ℝ) - j) * (Real.log h - Real.log hs)) ≤
        speciesWeight n K h j * speciesWeight n K hs k ∧
      (h ≠ hs → j ≠ k →
        speciesWeight n K h k * speciesWeight n K hs j *
            (1 + ((k : ℝ) - j) * (Real.log h - Real.log hs)) <
          speciesWeight n K h j * speciesWeight n K hs k) := by
    intro j hj
    have hjn := Nat.lt_add_one_iff.mp (Finset.mem_range.mp hj)
    have t := tangent_log (mul_pos (speciesWeight_pos hK hh hjn) (speciesWeight_pos hK hhs hkn))
      (mul_pos (speciesWeight_pos hK hhs hjn) (speciesWeight_pos hK hh hkn))
    rw [log_cross hK hh hhs hjn hkn] at t
    have e : speciesWeight n K h k * speciesWeight n K hs j *
        (1 + ((k : ℝ) - j) * (Real.log h - Real.log hs)) =
        speciesWeight n K hs j * speciesWeight n K h k *
        (1 + ((k : ℝ) - j) * (Real.log h - Real.log hs)) := by ring
    rw [e]
    refine ⟨t.1, fun hne hjk => t.2 ?_⟩
    refine mul_ne_zero (sub_ne_zero.mpr fun hc => hjk (Nat.cast_injective hc).symm) ?_
    exact sub_ne_zero.mpr fun hc => hne (Real.log_injOn_pos (Set.mem_Ioi.mpr hh)
      (Set.mem_Ioi.mpr hhs) hc)
  have hlhs : ∑ j ∈ Finset.range (n + 1), speciesWeight n K h k * speciesWeight n K hs j *
      (1 + ((k : ℝ) - j) * (Real.log h - Real.log hs)) =
      speciesWeight n K h k * speciationDenom n K hs -
        speciesWeight n K h k * (Real.log h - Real.log hs) * speciationStationary n K k hs := by
    unfold speciationDenom speciationStationary
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hrhs : ∑ j ∈ Finset.range (n + 1), speciesWeight n K h j * speciesWeight n K hs k =
      speciesWeight n K hs k * speciationDenom n K h := by
    unfold speciationDenom
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hDh := speciationDenom_pos hK hh
  have hDs := speciationDenom_pos hK hhs
  have hle : speciesFraction n K h k ≤ speciesFraction n K hs k := by
    unfold speciesFraction
    rw [div_le_div_iff₀ hDh hDs]
    have := Finset.sum_le_sum fun j hj => (hterm j hj).1
    rw [hlhs, hrhs, hF, mul_zero, sub_zero] at this
    exact this
  refine ⟨hle, ⟨fun heq => ?_, fun heq => by rw [heq]⟩⟩
  by_contra hne
  have hlt : speciesFraction n K h k < speciesFraction n K hs k := by
    unfold speciesFraction
    rw [div_lt_div_iff₀ hDh hDs]
    have := Finset.sum_lt_sum (fun j hj => (hterm j hj).1)
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n), (hterm 0 (Finset.mem_range.mpr (Nat.succ_pos n))).2 hne
        (by omega)⟩
    rw [hlhs, hrhs, hF, mul_zero, sub_zero] at this
    exact this
  exact absurd heq hlt.ne

/-- `F_k(0) = (n − k) β_n`. -/
private lemma speciationStationary_zero {n : ℕ} {K : ℕ → ℝ} (k : ℕ) :
    speciationStationary n K k 0 = ((n : ℝ) - k) * cumDissoc K n := by
  unfold speciationStationary speciesWeight
  have hz : ∑ j ∈ Finset.range n, ((j : ℝ) - k) * ((0 : ℝ) ^ (n - j) * cumDissoc K j) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hnj : n - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [zero_pow hnj]
  rw [Finset.sum_range_succ, hz]
  simp

/-- For an interior species (`0 < k < n`) the stationarity polynomial has a positive root. -/
theorem exists_speciationStationary_root {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ∃ hs : ℝ, 0 < hs ∧ speciationStationary n K k hs = 0 := by
  have hF0 : 0 < speciationStationary n K k 0 := by
    rw [speciationStationary_zero]
    have : (k : ℝ) < n := Nat.cast_lt.mpr hkn
    exact mul_pos (by linarith) (cumDissoc_pos hK le_rfl)
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = ∑ i ∈ Finset.range n,
      |(((i + 1 : ℕ) : ℝ) - k)| * cumDissoc K (i + 1) := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    rw [hCdef]
    exact Finset.sum_nonneg fun i hi => mul_nonneg (abs_nonneg _)
      (cumDissoc_pos hK (by have := Finset.mem_range.mp hi; omega)).le
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = C / k + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by have := div_nonneg hC0 hkR.le; linarith
  have hb : 0 < b := by linarith
  have hkb : (k : ℝ) * b = C + k := by
    rw [hbdef, mul_add, mul_one, mul_div_cancel₀ C hkR.ne']
  have hsum : ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) - k) * speciesWeight n K b (i + 1) ≤
      b ^ (n - 1) * C := by
    rw [hCdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have hβ := cumDissoc_pos hK (show i + 1 ≤ n by omega)
    have hp : b ^ (n - (i + 1)) ≤ b ^ (n - 1) := pow_le_pow_right₀ hb1 (by omega)
    unfold speciesWeight
    calc (((i + 1 : ℕ) : ℝ) - k) * (b ^ (n - (i + 1)) * cumDissoc K (i + 1))
        ≤ |(((i + 1 : ℕ) : ℝ) - k)| * (b ^ (n - (i + 1)) * cumDissoc K (i + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |(((i + 1 : ℕ) : ℝ) - k)| * (b ^ (n - 1) * cumDissoc K (i + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hβ.le) (abs_nonneg _)
      _ = b ^ (n - 1) * (|(((i + 1 : ℕ) : ℝ) - k)| * cumDissoc K (i + 1)) := by ring
  have h0 : (((0 : ℕ) : ℝ) - k) * speciesWeight n K b 0 = -(k * b ^ n) := by
    simp [speciesWeight, cumDissoc_zero]
  have hpow : b ^ n = b ^ (n - 1) * b := by
    rw [← pow_succ]
    congr 1
    omega
  have hFb : speciationStationary n K k b < 0 := by
    have hexp : speciationStationary n K k b =
        ∑ i ∈ Finset.range n, (((i + 1 : ℕ) : ℝ) - k) * speciesWeight n K b (i + 1) +
          (((0 : ℕ) : ℝ) - k) * speciesWeight n K b 0 := by
      unfold speciationStationary
      rw [Finset.sum_range_succ']
    have hval : b ^ (n - 1) * C - k * b ^ n = -(k * b ^ (n - 1)) := by
      rw [hpow]
      linear_combination (-(b ^ (n - 1))) * hkb
    have hpos : 0 < (k : ℝ) * b ^ (n - 1) := by positivity
    rw [hexp, h0]
    linarith
  have hcont : Continuous (speciationStationary n K k) := by
    show Continuous fun h : ℝ =>
      ∑ j ∈ Finset.range (n + 1), ((j : ℝ) - k) * (h ^ (n - j) * cumDissoc K j)
    exact continuous_finsetSum _ fun j _ => by fun_prop
  obtain ⟨c, hc, hFc⟩ := intermediate_value_Icc' hb.le hcont.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (speciationStationary n K k b) (speciationStationary n K k 0) from
      ⟨hFb.le, hF0.le⟩)
  refine ⟨c, lt_of_le_of_ne hc.1 fun hc0 => ?_, hFc⟩
  rw [← hc0] at hFc
  linarith

/-- **Unique maximum of an interior fraction.** For `0 < k < n`, `α_k` has exactly one
maximiser `h* > 0` over `h > 0`. No ordering of the constants is assumed. -/
theorem speciesFraction_interior_unique_max {n : ℕ} {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j)
    {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    ∃! hs : ℝ, 0 < hs ∧ ∀ h : ℝ, 0 < h → speciesFraction n K h k ≤ speciesFraction n K hs k := by
  obtain ⟨r, hr, hFr⟩ := exists_speciationStationary_root hK hk0 hkn
  refine ⟨r, ⟨hr, fun h hh => (speciesFraction_le_of_stationary hK hk0 hkn.le hr hFr hh).1⟩, ?_⟩
  rintro s ⟨hs, hmax⟩
  have h1 := speciesFraction_le_of_stationary hK hk0 hkn.le hr hFr hs
  exact h1.2.mp (le_antisymm h1.1 (hmax r hr))

/-- The maximiser of an interior fraction is a root of the stationarity polynomial. -/
theorem speciationStationary_eq_zero_of_isMax {n : ℕ} {K : ℕ → ℝ}
    (hK : ∀ j ∈ Finset.Icc 1 n, 0 < K j) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) {hs : ℝ} (hhs : 0 < hs)
    (hmax : ∀ h : ℝ, 0 < h → speciesFraction n K h k ≤ speciesFraction n K hs k) :
    speciationStationary n K k hs = 0 := by
  obtain ⟨r, hr, hFr⟩ := exists_speciationStationary_root hK hk0 hkn
  have h1 := speciesFraction_le_of_stationary hK hk0 hkn.le hr hFr hhs
  rw [h1.2.mp (le_antisymm h1.1 (hmax r hr))]
  exact hFr

/-- For `n = 2` the Bjerrum fractions are the imported carbonate fractions of EG-01. -/
theorem speciesFraction_two_eq (K : ℕ → ℝ) (h : ℝ) :
    speciesFraction 2 K h 0 =
        ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha0 (K 1) (K 2) h ∧
      speciesFraction 2 K h 1 =
        ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha1 (K 1) (K 2) h ∧
      speciesFraction 2 K h 2 =
        ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha2 (K 1) (K 2) h := by
  have hβ1 : cumDissoc K 1 = K 1 := by
    have e := cumDissoc_succ K 0
    rw [cumDissoc_zero, one_mul] at e
    exact e
  have hβ2 : cumDissoc K 2 = K 1 * K 2 := by
    have e := cumDissoc_succ K 1
    rw [hβ1] at e
    exact e
  have hD : speciationDenom 2 K h =
      ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.carbDenom (K 1) (K 2) h := by
    simp only [speciationDenom, speciesWeight, Finset.sum_range_succ, Finset.sum_range_zero, cumDissoc_zero,
      hβ1, hβ2, ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.carbDenom]
    ring
  simp only [speciesFraction, hD, speciesWeight, cumDissoc_zero, hβ1, hβ2,
    ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha0,
    ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha1,
    ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha2]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- **Diprotic case.** For `n = 2`, `h > 0` maximizes `α₁` exactly when `h² = K₁K₂`. Reuses the
imported EG-01.7 (`alpha1_max_iff`). -/
theorem speciesFraction_two_isMax_iff {K : ℕ → ℝ} (hK1 : 0 < K 1) (hK2 : 0 < K 2) {h : ℝ}
    (hh : 0 < h) :
    (∀ h' : ℝ, 0 < h' → speciesFraction 2 K h' 1 ≤ speciesFraction 2 K h 1) ↔
      h ^ 2 = K 1 * K 2 := by
  have hprod : 0 ≤ K 1 * K 2 := (mul_pos hK1 hK2).le
  have hs : 0 < Real.sqrt (K 1 * K 2) := Real.sqrt_pos.mpr (mul_pos hK1 hK2)
  have hmax := fun (z : ℝ) (hz : 0 < z) =>
    ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha1_max_iff hK1 hK2 hz
  constructor
  · intro hall
    have hge := hall _ hs
    rw [(speciesFraction_two_eq K (Real.sqrt (K 1 * K 2))).2.1,
      (speciesFraction_two_eq K h).2.1] at hge
    have hsq := (hmax _ hs).2.mpr rfl
    have hge' : K 1 / (2 * Real.sqrt (K 1 * K 2) + K 1) ≤
        ChemPaperLib.EnvironmentalAndGeochemistry.AquaticAndPourbaix.alpha1 (K 1) (K 2) h := by
      rw [← hsq]
      exact hge
    have heq := le_antisymm (hmax h hh).1 hge'
    rw [(hmax h hh).2.mp heq]
    exact Real.sq_sqrt hprod
  · intro hsq h' hh'
    have hroot : h = Real.sqrt (K 1 * K 2) := by rw [← hsq, Real.sqrt_sq hh.le]
    rw [(speciesFraction_two_eq K h').2.1, (speciesFraction_two_eq K h).2.1,
      (hmax h hh).2.mpr hroot]
    exact (hmax h' hh').1

/-- **The rule h² = K_k K_{k+1} fails for n ≥ 3.** For every triprotic acid with positive
constants (in any order), `α₁` is not maximal at `h = √(K₁K₂)`. -/
theorem triprotic_not_max_at_geometric_mean {K : ℕ → ℝ} (hK : ∀ j ∈ Finset.Icc 1 3, 0 < K j) :
    ¬ ∀ h : ℝ, 0 < h →
      speciesFraction 3 K h 1 ≤ speciesFraction 3 K (Real.sqrt (K 1 * K 2)) 1 := by
  intro hall
  have hK1 := hK 1 (by simp)
  have hK2 := hK 2 (by simp)
  have hK3 := hK 3 (by simp)
  have hs : 0 < Real.sqrt (K 1 * K 2) := Real.sqrt_pos.mpr (mul_pos hK1 hK2)
  have hF := speciationStationary_eq_zero_of_isMax hK (by norm_num) (by norm_num) hs hall
  have hβ1 : cumDissoc K 1 = K 1 := by
    have e := cumDissoc_succ K 0
    rw [cumDissoc_zero, one_mul] at e
    exact e
  have hβ2 : cumDissoc K 2 = K 1 * K 2 := by
    have e := cumDissoc_succ K 1
    rw [hβ1] at e
    exact e
  have hβ3 : cumDissoc K 3 = K 1 * K 2 * K 3 := by
    have e := cumDissoc_succ K 2
    rw [hβ2] at e
    exact e
  have hexp : ∀ z : ℝ, speciationStationary 3 K 1 z =
      -z ^ 3 + K 1 * K 2 * z + 2 * (K 1 * K 2 * K 3) := by
    intro z
    simp only [speciationStationary, speciesWeight, Finset.sum_range_succ, Finset.sum_range_zero,
      cumDissoc_zero, hβ1, hβ2, hβ3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hsq := Real.sq_sqrt (mul_pos hK1 hK2).le
  rw [hexp] at hF
  have hcube : Real.sqrt (K 1 * K 2) ^ 3 = K 1 * K 2 * Real.sqrt (K 1 * K 2) := by
    have e : Real.sqrt (K 1 * K 2) ^ 3 = Real.sqrt (K 1 * K 2) ^ 2 * Real.sqrt (K 1 * K 2) := by
      ring
    rw [e, hsq]
  have : 0 < K 1 * K 2 * K 3 := by positivity
  linarith

end Coelestis.Environmental
