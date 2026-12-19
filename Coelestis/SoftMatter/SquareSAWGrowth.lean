import Conjectures.SquareLatticeSAW
import Mathlib.Analysis.Subadditive
import Mathlib.Tactic

/-!
# Exponential growth of square-lattice self-avoiding walks (PS-04)

Cutting a self-avoiding walk at step `m` preserves self-avoidance of the prefix and
of the translated suffix. The two positive coordinate steps increase the sum of the
coordinates by one at every step. These walks give a lower bound of `2 ^ n`.
Mathlib's multiplicative Fekete lemma gives the connective constant, and the
two-step count supplies an upper bound. The Nienhuis power correction and amplitude
remain conjectural.

Proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Conjectures.SquareLatticeSAW Filter
open scoped Topology

namespace Coelestis.SoftMatter

/-- Extend a finite step sequence by zero for ordinary range sums. -/
private def squareStepAt {n : ℕ} (walk : Fin n → Fin 4) (j : ℕ) : ℤ × ℤ :=
  if hj : j < n then sqStep (walk ⟨j, hj⟩) else 0

private theorem square_saw_point_range {n : ℕ} (walk : Fin n → Fin 4) (i : Fin (n + 1)) :
    sawPoint walk i = ∑ j ∈ Finset.range i.val, squareStepAt walk j := by
  rw [sawPoint, ← Finset.sum_attach (Finset.range i.val) (squareStepAt walk)]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val < n := (Finset.mem_range.mp j.property).trans_le (Nat.le_of_lt_succ i.isLt)
  simp [squareStepAt, hj]

private def squarePrefix {m n : ℕ} (walk : Fin (m + n) → Fin 4) (j : Fin m) : Fin 4 :=
  walk ⟨j.val, j.isLt.trans_le (Nat.le_add_right m n)⟩

private def squareSuffix {m n : ℕ} (walk : Fin (m + n) → Fin 4) (j : Fin n) : Fin 4 :=
  walk ⟨m + j.val, Nat.add_lt_add_left j.isLt m⟩

private theorem square_prefix_point {m n : ℕ} (walk : Fin (m + n) → Fin 4) (i : Fin (m + 1)) :
    sawPoint (squarePrefix walk) i = sawPoint walk ⟨i.val, by have := i.isLt; omega⟩ := by
  simp only [square_saw_point_range, Fin.val_mk]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j < m := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt)
  have hjmn : j < m + n := hjm.trans_le (Nat.le_add_right m n)
  simp [squareStepAt, squarePrefix, hjm, hjmn]

private theorem square_suffix_point {m n : ℕ} (walk : Fin (m + n) → Fin 4) (i : Fin (n + 1)) :
    sawPoint walk ⟨m + i.val, by have := i.isLt; omega⟩ =
      sawPoint walk ⟨m, by omega⟩ + sawPoint (squareSuffix walk) i := by
  simp only [square_saw_point_range, Fin.val_mk]
  rw [Finset.sum_range_add (squareStepAt walk) m i.val]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt)
  have hmjn : m + j < m + n := Nat.add_lt_add_left hjn m
  simp [squareStepAt, squareSuffix, hjn, hmjn]

private theorem square_prefix_isSAW {m n : ℕ} {walk : Fin (m + n) → Fin 4} (h : IsSAW walk) :
    IsSAW (squarePrefix walk) := by
  intro i j hij
  rw [square_prefix_point, square_prefix_point] at hij
  have hindex := congrArg Fin.val (h hij)
  exact Fin.ext hindex

private theorem square_suffix_isSAW {m n : ℕ} {walk : Fin (m + n) → Fin 4} (h : IsSAW walk) :
    IsSAW (squareSuffix walk) := by
  intro i j hij
  have hpoint :
      sawPoint walk ⟨m + i.val, by have := i.isLt; omega⟩ =
        sawPoint walk ⟨m + j.val, by have := j.isLt; omega⟩ := by
    rw [square_suffix_point walk i, square_suffix_point walk j, hij]
  have hindex := congrArg Fin.val (h hpoint)
  exact Fin.ext (Nat.add_left_cancel hindex)

private noncomputable def squareWalks (n : ℕ) : Finset (Fin n → Fin 4) := by
  classical
  exact Finset.univ.filter IsSAW

private theorem mem_squareWalks {n : ℕ} {walk : Fin n → Fin 4} :
    walk ∈ squareWalks n ↔ IsSAW walk := by
  classical
  simp [squareWalks]

/-- Cutting a walk into two blocks gives a submultiplicative counting bound. -/
theorem square_saw_count_submultiplicative (m n : ℕ) :
    sawCount (m + n) ≤ sawCount m * sawCount n := by
  classical
  let cut (walk : squareWalks (m + n)) : squareWalks m × squareWalks n :=
    (⟨squarePrefix walk.val, mem_squareWalks.mpr (square_prefix_isSAW (mem_squareWalks.mp walk.property))⟩,
     ⟨squareSuffix walk.val, mem_squareWalks.mpr (square_suffix_isSAW (mem_squareWalks.mp walk.property))⟩)
  have hinj : Function.Injective cut := by
    intro walk other h
    apply Subtype.ext
    funext j
    by_cases hj : j.val < m
    · exact congrArg (fun blocks : squareWalks m × squareWalks n => blocks.1.val ⟨j.val, hj⟩) h
    · let k : Fin n := ⟨j.val - m, by have := j.isLt; omega⟩
      have hk : (⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩ : Fin (m + n)) = j := by
        apply Fin.ext
        change m + (j.val - m) = j.val
        omega
      have he := congrArg (fun blocks : squareWalks m × squareWalks n => blocks.2.val k) h
      change walk.val ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩ =
        other.val ⟨m + k.val, Nat.add_lt_add_left k.isLt m⟩ at he
      simpa only [hk] using he
  change (squareWalks (m + n)).card ≤ (squareWalks m).card * (squareWalks n).card
  simpa only [Fintype.card_prod, Fintype.card_coe] using Fintype.card_le_of_injective cut hinj

private def squareDirectedStep (d : Fin 2) : Fin 4 := if d = 0 then 1 else 3

private theorem square_directed_step_injective : Function.Injective squareDirectedStep := by
  intro d e h
  fin_cases d <;> fin_cases e <;> simp_all [squareDirectedStep]

private theorem square_directed_walk_isSAW {n : ℕ} (walk : Fin n → Fin 2) :
    IsSAW (squareDirectedStep ∘ walk) := by
  have hheight (i : Fin (n + 1)) :
      (sawPoint (squareDirectedStep ∘ walk) i).1 + (sawPoint (squareDirectedStep ∘ walk) i).2 =
        (i.val : ℤ) := by
    rw [square_saw_point_range, Prod.fst_sum, Prod.snd_sum, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _j ∈ Finset.range i.val, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hjn : j < n := (Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ i.isLt)
        simp only [squareStepAt, dif_pos hjn, Function.comp_apply]
        generalize walk ⟨j, hjn⟩ = d
        fin_cases d <;> decide
      _ = (i.val : ℤ) := by simp
  intro i j hij
  have h := congrArg (fun point : ℤ × ℤ => point.1 + point.2) hij
  change (sawPoint (squareDirectedStep ∘ walk) i).1 + (sawPoint (squareDirectedStep ∘ walk) i).2 =
    (sawPoint (squareDirectedStep ∘ walk) j).1 + (sawPoint (squareDirectedStep ∘ walk) j).2 at h
  rw [hheight i, hheight j] at h
  exact Fin.ext (by exact_mod_cast h)

/-- All walks using only the positive coordinate directions are self-avoiding. -/
theorem square_saw_count_two_pow_le (n : ℕ) : 2 ^ n ≤ sawCount n := by
  classical
  let directed (walk : Fin n → Fin 2) : squareWalks n :=
    ⟨squareDirectedStep ∘ walk, mem_squareWalks.mpr (square_directed_walk_isSAW walk)⟩
  have hinj : Function.Injective directed := by
    intro walk other h
    funext j
    exact square_directed_step_injective (congrArg (fun w : squareWalks n => w.val j) h)
  change 2 ^ n ≤ (squareWalks n).card
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe] using
    Fintype.card_le_of_injective directed hinj

/-- The connective constant is the infimum of the positive-length nth roots.
The two-step count gives the upper bound. -/
theorem square_saw_connective_constant :
    ∃ μ : ℝ, 2 ≤ μ ∧ μ ≤ Real.sqrt 12 ∧
      Tendsto (fun n : ℕ => (sawCount n : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 μ) ∧
      ∀ n : ℕ, 0 < n → μ ^ n ≤ (sawCount n : ℝ) := by
  have hsub : Submultiplicative (fun n : ℕ => (sawCount n : ℝ)) := by
    intro m n
    change (sawCount (m + n) : ℝ) ≤ (sawCount m : ℝ) * (sawCount n : ℝ)
    exact_mod_cast square_saw_count_submultiplicative m n
  have hnonneg (n : ℕ) : 0 ≤ (sawCount n : ℝ) := Nat.cast_nonneg _
  have hlim := hsub.tendsto_lim hnonneg
  have hroot (n : ℕ) (hn : n ≠ 0) : 2 ≤ (sawCount n : ℝ) ^ (n : ℝ)⁻¹ := by
    have hcount : (2 : ℝ) ^ n ≤ (sawCount n : ℝ) := by
      exact_mod_cast square_saw_count_two_pow_le n
    calc
      2 = ((2 : ℝ) ^ n) ^ (n : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast (by norm_num) hn).symm
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hcount (by positivity)
  have hlower : 2 ≤ hsub.lim :=
    ge_of_tendsto hlim ((eventually_ne_atTop 0).mono fun n hn => hroot n hn)
  refine ⟨hsub.lim, hlower, ?_, hlim, ?_⟩
  · have hupper := hsub.lim_le_rpow hnonneg (n := 2) (by decide)
    simpa only [sawCount_two, Nat.cast_ofNat, inv_eq_one_div, Real.sqrt_eq_rpow] using hupper
  · intro n hn
    calc
      hsub.lim ^ n ≤ ((sawCount n : ℝ) ^ (n : ℝ)⁻¹) ^ n :=
        pow_le_pow_left₀ (by linarith) (hsub.lim_le_rpow hnonneg hn.ne') n
      _ = (sawCount n : ℝ) := Real.rpow_inv_natCast_pow (hnonneg n) hn.ne'

end Coelestis.SoftMatter
