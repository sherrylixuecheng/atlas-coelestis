import Coelestis.SoftMatter.SquareSAWGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Non-backtracking bound and the scaling base for square-lattice walks (PS-04)

Each nonempty self-avoiding walk on the square lattice starts in one of four directions.
Each later step has at most three choices, since it cannot undo the preceding step.
The resulting counting bound sharpens the connective-constant upper bound to 3.

If the FormalChem scaling ratio tends to a positive amplitude, taking nth roots removes
the amplitude and the polynomial factor. Hence the exponential base in the conjecture
must be the connective constant and strictly below 3. The ratio convergence with exponent 11/32 remains conjectural.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- Appending the next step advances the lattice position by its displacement. -/
theorem square_saw_point_succ {n : ℕ} (walk : Fin n → Fin 4) (i : Fin n) :
    sawPoint walk i.succ = sawPoint walk i.castSucc + sqStep (walk i) := by
  let step (k : ℕ) : ℤ × ℤ := if hk : k < n then sqStep (walk ⟨k, hk⟩) else 0
  have hpoint (j : Fin (n + 1)) : sawPoint walk j = ∑ k ∈ Finset.range j.val, step k := by
    rw [sawPoint, ← Finset.sum_attach (Finset.range j.val) step]
    apply Finset.sum_congr rfl
    intro k _
    have hk : k.val < n :=
      (Finset.mem_range.mp k.property).trans_le (Nat.le_of_lt_succ j.isLt)
    simp [step, hk]
  rw [hpoint, hpoint]
  simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ]
  simp [step, i.isLt]

/-- Adjacent steps in a self-avoiding walk cannot be opposite. -/
theorem square_saw_no_immediate_reversal {n : ℕ} {walk : Fin (n + 1) → Fin 4}
    (hwalk : IsSAW walk) (j : Fin n) :
    walk j.succ ≠ flipStep (walk j.castSucc) := by
  intro hflip
  have hmiddle : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
  have hsame : sawPoint walk j.succ.succ = sawPoint walk j.castSucc.castSucc := by
    rw [square_saw_point_succ walk j.succ, hmiddle, square_saw_point_succ walk j.castSucc,
      add_assoc, (sqStep_add_eq_zero_iff _ _).mpr hflip, add_zero]
  have hindex := congrArg Fin.val (hwalk hsame)
  change j.val + 1 + 1 = j.val at hindex
  omega

/-- The first step has four choices and each subsequent step at most three. -/
theorem square_saw_count_le_four_mul_three_pow (n : ℕ) :
    sawCount (n + 1) ≤ 4 * 3 ^ n := by
  classical
  let walks := Finset.univ.filter (fun walk : Fin (n + 1) → Fin 4 => IsSAW walk)
  let code (walk : walks) : Fin 4 × (Fin n → Fin 3) :=
    (walk.val 0, fun j =>
      (finSuccAboveEquiv (flipStep (walk.val j.castSucc))).symm
        ⟨walk.val j.succ,
          square_saw_no_immediate_reversal (Finset.mem_filter.mp walk.property).2 j⟩)
  have hdecode (walk : walks) (j : Fin n) :
      (flipStep (walk.val j.castSucc)).succAbove ((code walk).2 j) = walk.val j.succ := by
    let pivot := flipStep (walk.val j.castSucc)
    let next : {s : Fin 4 // s ≠ pivot} :=
      ⟨walk.val j.succ,
        square_saw_no_immediate_reversal (Finset.mem_filter.mp walk.property).2 j⟩
    have h := congrArg Subtype.val ((finSuccAboveEquiv pivot).apply_symm_apply next)
    simpa only [finSuccAboveEquiv_apply] using h
  have hinj : Function.Injective code := by
    intro walk other heq
    have hfirst : walk.val 0 = other.val 0 := congrArg Prod.fst heq
    have hcodes (j : Fin n) : (code walk).2 j = (code other).2 j :=
      congrArg (fun c : Fin 4 × (Fin n → Fin 3) => c.2 j) heq
    have hsteps (k : ℕ) : ∀ j : Fin (n + 1), j.val = k → walk.val j = other.val j := by
      induction k with
      | zero =>
          intro j hj
          have hj0 : j = 0 := Fin.ext hj
          simpa only [hj0] using hfirst
      | succ k ih =>
          intro j hj
          let prev : Fin n := ⟨k, by have := j.isLt; omega⟩
          have hnext : prev.succ = j := Fin.ext hj.symm
          have hprev := ih prev.castSucc rfl
          rw [← hnext, ← hdecode walk prev, ← hdecode other prev, hprev, hcodes]
    apply Subtype.ext
    funext j
    exact hsteps j.val j rfl
  change walks.card ≤ 4 * 3 ^ n
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective code hinj

private theorem square_saw_real_count_bound (n : ℕ) (hn : n ≠ 0) :
    (sawCount n : ℝ) ≤ (4 / 3 : ℝ) * 3 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h : (sawCount (m + 1) : ℝ) ≤ 4 * 3 ^ m := by
    exact_mod_cast square_saw_count_le_four_mul_three_pow m
  calc
    _ ≤ 4 * 3 ^ m := h
    _ = _ := by rw [pow_succ]; ring

/-- The no-reversal count bounds the square-lattice connective constant by 3. -/
theorem square_saw_connective_constant_le_three :
    ∃ μ : ℝ, 2 ≤ μ ∧ μ ≤ 3 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  obtain ⟨μ, hlower, _, hroot, hpower⟩ := square_saw_connective_constant
  refine ⟨μ, hlower, ?_, hroot, hpower⟩
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hfactor : Tendsto (fun n : ℕ => (4 / 3 : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds (x := (4 / 3 : ℝ))).rpow hinv (Or.inl (by norm_num))
  have hupper : Tendsto (fun n : ℕ => (4 / 3 : ℝ) ^ (n : ℝ)⁻¹ * 3) atTop (𝓝 3) := by
    simpa only [one_mul] using hfactor.mul_const (3 : ℝ)
  apply le_of_tendsto_of_tendsto hroot hupper
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  calc
    _ ≤ ((4 / 3 : ℝ) * 3 ^ n) ^ (n : ℝ)⁻¹ :=
      Real.rpow_le_rpow (by positivity) (square_saw_real_count_bound n hn) (by positivity)
    _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity),
      Real.pow_rpow_inv_natCast (by norm_num) hn]

/-- The roots of the count converge to the base of any positive scaling limit. -/
private lemma square_saw_root_limit_of_scaling {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hscaling : Tendsto
      (fun n : ℕ => (sawCount n : ℝ) / (b ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)))
      atTop (𝓝 A)) :
    Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 b) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hratio :
      Tendsto (fun n : ℕ =>
        ((sawCount n : ℝ) / (b ^ n * (n : ℝ) ^ ((11 : ℝ) / 32))) ^ (n : ℝ)⁻¹)
        atTop (𝓝 1) := by
    simpa only [Real.rpow_zero] using hscaling.rpow hinv (Or.inl hA.ne')
  have hpoly : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (((11 : ℝ) / 32) * (n : ℝ)⁻¹)) atTop (𝓝 1) := by
    have h := (tendsto_rpow_div_mul_add (11 / 32 : ℝ) 1 0 zero_ne_one).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
    simpa only [Function.comp_def, one_mul, add_zero, div_eq_mul_inv] using h
  have hproduct : Tendsto (fun n : ℕ =>
      ((sawCount n : ℝ) / (b ^ n * (n : ℝ) ^ ((11 : ℝ) / 32))) ^ (n : ℝ)⁻¹ *
        (b * (n : ℝ) ^ (((11 : ℝ) / 32) * (n : ℝ)⁻¹))) atTop (𝓝 b) := by
    simpa only [mul_one, one_mul] using hratio.mul (hpoly.const_mul b)
  refine hproduct.congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  let D : ℝ := b ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hD : 0 < D := mul_pos (pow_pos hb _) (Real.rpow_pos_of_pos hnpos _)
  have hDroot : D ^ (n : ℝ)⁻¹ = b * (n : ℝ) ^ (((11 : ℝ) / 32) * (n : ℝ)⁻¹) := by
    dsimp only [D]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.pow_rpow_inv_natCast hb.le hn, ← Real.rpow_mul hnpos.le]
  change ((sawCount n : ℝ) / D) ^ (n : ℝ)⁻¹ * _ = _
  rw [← hDroot, ← Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) hD.le) hD.le,
    div_mul_cancel₀ _ hD.ne']

/-- FormalChem's conjecture is equivalent to positive-amplitude convergence at the
already determined connective constant. -/
theorem square_saw_scaling_iff_at_connective_constant {μ : ℝ}
    (hroot : Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ)) :
    NienhuisSquareLatticeScaling ↔
      ∃ A : ℝ, 0 < A ∧
        Tendsto
          (fun n : ℕ => (sawCount n : ℝ) / (μ ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)))
          atTop (𝓝 A) := by
  constructor
  · rintro ⟨A, b, hA, hb, hscaling⟩
    have hbase : b = μ :=
      tendsto_nhds_unique (square_saw_root_limit_of_scaling hA (by linarith) hscaling) hroot
    exact ⟨A, hA, hbase ▸ hscaling⟩
  · rintro ⟨A, hA, hscaling⟩
    obtain ⟨b, hb, _, hbroot, _⟩ := square_saw_connective_constant
    have hbase : b = μ := tendsto_nhds_unique hbroot hroot
    exact ⟨A, μ, hA, by linarith, hscaling⟩

/-- A positive scaling amplitude with exponent 11/32 forces its base below 3. -/
theorem square_saw_scaling_base_lt_three {A b : ℝ} (hA : 0 < A) (hb : 0 < b)
    (hscaling : Tendsto
      (fun n : ℕ => (sawCount n : ℝ) / (b ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)))
      atTop (𝓝 A)) : b < 3 := by
  obtain ⟨μ, _, hupper, hroot, _⟩ := square_saw_connective_constant_le_three
  have heq : b = μ := tendsto_nhds_unique (square_saw_root_limit_of_scaling hA hb hscaling) hroot
  have hle : b ≤ 3 := heq.symm ▸ hupper
  by_contra! hge
  have hb3 : b = 3 := le_antisymm hle hge
  rw [hb3] at hscaling
  have hpoly : Tendsto (fun n : ℕ => (n : ℝ) ^ ((11 : ℝ) / 32)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : 0 < (11 : ℝ) / 32)).comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun n : ℕ => (4 / 3 : ℝ) / (n : ℝ) ^ ((11 : ℝ) / 32))
      atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hpoly.inv_tendsto_atTop.const_mul (4 / 3 : ℝ)
  have hA_le : A ≤ 0 := by
    apply le_of_tendsto_of_tendsto hscaling hzero
    filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hpow : 0 < (n : ℝ) ^ ((11 : ℝ) / 32) := Real.rpow_pos_of_pos hnpos _
    calc
      _ ≤ ((4 / 3 : ℝ) * 3 ^ n) / (3 ^ n * (n : ℝ) ^ ((11 : ℝ) / 32)) :=
        div_le_div_of_nonneg_right (square_saw_real_count_bound n hn) (by positivity)
      _ = _ := by
        field_simp [pow_ne_zero n (by norm_num : (3 : ℝ) ≠ 0), hpow.ne'] <;> ring
  exact hA.not_ge hA_le

end Coelestis.SoftMatter
