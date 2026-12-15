import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

/-!
# Finite Zimm–Bragg chain (BC-11)

The state 0 is coil and 1 is helix. A coil has unit weight, the first helix state of a
run has weight `σ * s`, and subsequent helix states in the run have weight `s`.
An open chain starts after a virtual coil with no constraint on the last state.
Sum over all binary words, splitting at the first letter for the matrix identity.
The normalized partition sum has a positive limit for `s > 0` and `0 < σ ≤ 1`,
from the two roots of the transfer matrix characteristic polynomial. The result
concerns a homogeneous chain with fixed parameters.
-/

namespace Coelestis.Biochemistry

open scoped BigOperators Matrix
open Filter

set_option autoImplicit false

/-- Weight for appending state `j` after state `i`. -/
def zimmBraggStep (σ s : ℝ) (i j : Fin 2) : ℝ :=
  if j = 0 then 1 else if i = 0 then σ * s else s

/-- Weight of a word given the state immediately before it. -/
def zimmBraggWeight (σ s : ℝ) : (n : ℕ) → Fin 2 → (Fin n → Fin 2) → ℝ
  | 0, _, _ => 1
  | n + 1, i, word =>
      zimmBraggStep σ s i (word 0) * zimmBraggWeight σ s n (word 0) (Fin.tail word)

/-- Open-chain partition sum, with state `i` at the virtual left boundary. -/
noncomputable def zimmBraggPartition (σ s : ℝ) (n : ℕ) (i : Fin 2) : ℝ :=
  ∑ word : Fin n → Fin 2, zimmBraggWeight σ s n i word

/-- Rows index the previous state and columns index the appended state. -/
def zimmBraggTransfer (σ s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  zimmBraggStep σ s

private theorem zimmBragg_partition_succ (σ s : ℝ) (n : ℕ) (i : Fin 2) :
    zimmBraggPartition σ s (n + 1) i =
      ∑ j, zimmBraggTransfer σ s i j * zimmBraggPartition σ s n j := by
  classical
  unfold zimmBraggPartition
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp [Fin.consEquiv_apply, zimmBraggWeight, zimmBraggTransfer, Finset.mul_sum]

private theorem zimmBragg_partition_zero (σ s : ℝ) (i : Fin 2) :
    zimmBraggPartition σ s 0 i = 1 := by
  classical
  simp [zimmBraggPartition, zimmBraggWeight]

/-- Summing over both final states gives the partition sum with the given left boundary. -/
theorem zimmBragg_partition_eq_transfer (σ s : ℝ) (n : ℕ) (i : Fin 2) :
    zimmBraggPartition σ s n i = ∑ j, (zimmBraggTransfer σ s ^ n) i j := by
  classical
  induction n generalizing i with
  | zero => simp [zimmBragg_partition_zero, Matrix.one_apply]
  | succ n ih =>
    rw [zimmBragg_partition_succ, pow_succ']
    simp only [Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    exact Finset.sum_comm

/-- Square root of the discriminant of the two-state transfer matrix. -/
noncomputable def zimmBraggGap (σ s : ℝ) : ℝ :=
  Real.sqrt ((s - 1) ^ 2 + 4 * σ * s)

/-- The dominant root of the transfer matrix characteristic polynomial. -/
noncomputable def zimmBraggRoot (σ s : ℝ) : ℝ :=
  (1 + s + zimmBraggGap σ s) / 2

private theorem zimmBragg_partition_coil_succ (σ s : ℝ) (n : ℕ) :
    zimmBraggPartition σ s (n + 1) 0 =
      zimmBraggPartition σ s n 0 + σ * s * zimmBraggPartition σ s n 1 := by
  rw [zimmBragg_partition_succ, Fin.sum_univ_two]
  norm_num [zimmBraggTransfer, zimmBraggStep]

private theorem zimmBragg_partition_helix_succ (σ s : ℝ) (n : ℕ) :
    zimmBraggPartition σ s (n + 1) 1 =
      zimmBraggPartition σ s n 0 + s * zimmBraggPartition σ s n 1 := by
  rw [zimmBragg_partition_succ, Fin.sum_univ_two]
  norm_num [zimmBraggTransfer, zimmBraggStep]

private theorem zimmBragg_partition_recurrence (σ s : ℝ) (n : ℕ) :
    zimmBraggPartition σ s (n + 2) 0 =
      (1 + s) * zimmBraggPartition σ s (n + 1) 0 -
        s * (1 - σ) * zimmBraggPartition σ s n 0 := by
  rw [zimmBragg_partition_coil_succ σ s (n + 1),
    zimmBragg_partition_coil_succ σ s n, zimmBragg_partition_helix_succ σ s n]
  ring

/-- The coil-start partition sum divided by the dominant root to the chain length
converges to the explicit positive coefficient of the dominant root. -/
theorem zimmBragg_partition_scaled_limit (σ s : ℝ)
    (hs : 0 < s) (hσ : 0 < σ) (hσle : σ ≤ 1) :
    let lower := (1 + s - zimmBraggGap σ s) / 2
    let coefficient := (1 + σ * s - lower) / zimmBraggGap σ s
    0 < coefficient ∧ Tendsto
      (fun n : ℕ => zimmBraggPartition σ s n 0 / zimmBraggRoot σ s ^ n)
      atTop (nhds coefficient) := by
  let gap := zimmBraggGap σ s
  let upper := zimmBraggRoot σ s
  let lower := (1 + s - gap) / 2
  let coefficient := (1 + σ * s - lower) / gap
  change 0 < coefficient ∧ Tendsto
    (fun n : ℕ => zimmBraggPartition σ s n 0 / upper ^ n) atTop (nhds coefficient)
  have hσs : 0 < σ * s := mul_pos hσ hs
  have hdisc : 0 < (s - 1) ^ 2 + 4 * σ * s := by positivity
  have hgap : 0 < gap := Real.sqrt_pos.2 hdisc
  have hgap_sq : gap ^ 2 = (s - 1) ^ 2 + 4 * σ * s := Real.sq_sqrt hdisc.le
  have hupper_def : upper = (1 + s + gap) / 2 := rfl
  have hlower_def : lower = (1 + s - gap) / 2 := rfl
  have hdiff : upper - lower = gap := by linarith
  have hupper : 0 < upper := by linarith
  have hnonneg : 0 ≤ lower := by
    by_contra! h
    have hgt : 0 < gap - (1 + s) := by linarith
    have hsum : 0 < gap + (1 + s) := by linarith
    nlinarith [mul_pos hgt hsum, mul_nonneg hs.le (sub_nonneg.mpr hσle)]
  have hlower_lt : lower < 1 := by
    by_contra! h
    have hle : gap ≤ s - 1 := by linarith
    have hnonneg' : 0 ≤ s - 1 + gap := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hnonneg']
  have hcoefficient : 0 < coefficient := div_pos (by linarith) hgap
  have hupper_sq : upper ^ 2 = (1 + s) * upper - s * (1 - σ) := by
    rw [hupper_def]
    nlinarith
  have hlower_sq : lower ^ 2 = (1 + s) * lower - s * (1 - σ) := by
    rw [hlower_def]
    nlinarith
  have hclosed (n : ℕ) :
      zimmBraggPartition σ s n 0 = coefficient * upper ^ n + (1 - coefficient) * lower ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => simp [zimmBragg_partition_zero]
    | one =>
      rw [zimmBragg_partition_coil_succ σ s 0, zimmBragg_partition_zero, zimmBragg_partition_zero]
      simp only [pow_one, mul_one]
      have hcoef : coefficient * gap = 1 + σ * s - lower :=
        div_mul_cancel₀ _ hgap.ne'
      rw [← hdiff] at hcoef
      nlinarith
    | more n ih ih' =>
      rw [zimmBragg_partition_recurrence, ih, ih']
      simp only [pow_add, pow_one, hupper_sq, hlower_sq]
      ring
  have hratio : |lower / upper| < 1 := by
    rw [abs_of_nonneg (div_nonneg hnonneg hupper.le), div_lt_one hupper]
    linarith
  refine ⟨hcoefficient, ?_⟩
  have heq (n : ℕ) :
      zimmBraggPartition σ s n 0 / upper ^ n =
        coefficient + (1 - coefficient) * (lower / upper) ^ n := by
    rw [hclosed, add_div, mul_div_assoc, div_self (pow_ne_zero n hupper.ne'), mul_one,
      mul_div_assoc, ← div_pow lower upper]
  simp_rw [heq]
  simpa using tendsto_const_nhds.add
    (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio))

/-- The bulk spectral helix fraction, expressed in terms of the transfer discriminant. -/
noncomputable def zimmBraggBulkFraction (σ s : ℝ) : ℝ :=
  (1 + (s - 1) / zimmBraggGap σ s) / 2

private theorem zimmBragg_gap_deriv (σ s : ℝ) (hs : 0 < s) (hσ : 0 < σ) :
    HasDerivAt (zimmBraggGap σ) ((s - 1 + 2 * σ) / zimmBraggGap σ s) s := by
  have hdisc : 0 < (s - 1) ^ 2 + 4 * σ * s := by positivity
  have hpoly : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 + 4 * σ * x)
      (2 * (s - 1) + 4 * σ) s := by
    convert (((hasDerivAt_id s).sub_const 1).pow 2).add
      ((hasDerivAt_id s).const_mul (4 * σ)) using 1
    · funext x
      simp [id, Pi.add_apply, Pi.pow_apply]
    · simp [id]
  unfold zimmBraggGap
  convert hpoly.sqrt hdisc.ne' using 1
  have hg : Real.sqrt ((s - 1) ^ 2 + 4 * σ * s) ≠ 0 := (Real.sqrt_pos.2 hdisc).ne'
  field_simp [hg]
  <;> ring

/-- Logarithmic response of the dominant partition factor to the propagation weight. -/
theorem zimmBragg_bulk_fraction_eq_log_response (σ s : ℝ) (hs : 0 < s) (hσ : 0 < σ) :
    zimmBraggBulkFraction σ s = s * deriv (fun x => Real.log (zimmBraggRoot σ x)) s := by
  have hdisc : 0 < (s - 1) ^ 2 + 4 * σ * s := by positivity
  have hg : 0 < zimmBraggGap σ s := Real.sqrt_pos.2 hdisc
  have hg_sq : zimmBraggGap σ s ^ 2 = (s - 1) ^ 2 + 4 * σ * s :=
    Real.sq_sqrt hdisc.le
  have hr : 0 < zimmBraggRoot σ s := by unfold zimmBraggRoot; linarith
  have hd : HasDerivAt (zimmBraggRoot σ)
      ((1 + (s - 1 + 2 * σ) / zimmBraggGap σ s) / 2) s := by
    change HasDerivAt (fun x : ℝ => (1 + x + zimmBraggGap σ x) / 2) _ s
    simpa [id] using
      (((hasDerivAt_id s).const_add 1).add (zimmBragg_gap_deriv σ s hs hσ)).div_const 2
  rw [(hd.log hr.ne').deriv]
  unfold zimmBraggBulkFraction
  have hr_formula : zimmBraggRoot σ s = (1 + s + zimmBraggGap σ s) / 2 := rfl
  rw [hr_formula]
  have hden : 1 + s + zimmBraggGap σ s ≠ 0 := by linarith
  field_simp [hg.ne', hden]
  nlinarith

private theorem zimmBragg_bulk_fraction_deriv (σ s : ℝ) (hs : 0 < s) (hσ : 0 < σ) :
    HasDerivAt (zimmBraggBulkFraction σ) (σ * (s + 1) / zimmBraggGap σ s ^ 3) s := by
  have hdisc : 0 < (s - 1) ^ 2 + 4 * σ * s := by positivity
  have hg : 0 < zimmBraggGap σ s := Real.sqrt_pos.2 hdisc
  have hg_sq : zimmBraggGap σ s ^ 2 = (s - 1) ^ 2 + 4 * σ * s :=
    Real.sq_sqrt hdisc.le
  have hd := ((hasDerivAt_id s).sub_const 1).div (zimmBragg_gap_deriv σ s hs hσ) hg.ne'
  convert (hd.const_add 1).div_const 2 using 1
  · rfl
  · simp only [id, one_mul]
    field_simp [hg.ne']
    first
    | linear_combination -zimmBraggGap σ s * hg_sq
    | linear_combination -hg_sq

/-- Strict increase of the bulk spectral helix fraction with propagation weight. -/
theorem zimmBragg_bulk_fraction_strictMono (σ : ℝ) (hσ : 0 < σ) :
    StrictMonoOn (zimmBraggBulkFraction σ) (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · intro s hs
    exact (zimmBragg_bulk_fraction_deriv σ s hs hσ).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ioi] at hs
    have hs' : 0 < s := hs
    have hg : 0 < zimmBraggGap σ s := by unfold zimmBraggGap; positivity
    rw [(zimmBragg_bulk_fraction_deriv σ s hs' hσ).deriv]
    positivity

/-- At unit propagation weight the bulk fraction is one half, and its slope has exact
inverse-square-root dependence on the nucleation weight. -/
theorem zimmBragg_bulk_fraction_midpoint (σ : ℝ) (hσ : 0 < σ) :
    zimmBraggBulkFraction σ 1 = 1 / 2 ∧
      HasDerivAt (zimmBraggBulkFraction σ) (1 / (4 * Real.sqrt σ)) 1 := by
  constructor
  · simp [zimmBraggBulkFraction]
  · have hgap : zimmBraggGap σ 1 = 2 * Real.sqrt σ := by
      unfold zimmBraggGap
      have hfour : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hfour]
    have hsq := Real.sq_sqrt hσ.le
    have hsqrt : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
    convert zimmBragg_bulk_fraction_deriv σ 1 zero_lt_one hσ using 1
    rw [hgap]
    field_simp [hsqrt.ne']
    nlinarith [congrArg (fun x : ℝ => x * Real.sqrt σ) hsq]

end Coelestis.Biochemistry
