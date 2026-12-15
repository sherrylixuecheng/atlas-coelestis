/-
Copyright (c) 2026 FormalChem Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FormalChem Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Wyman linkage for two ligands

## ModelAssumptions

- **Premise structure**: `ModelAssumptions` (5 local fields — `countX`, `countY`, `coeff`,
  `nonneg`, `supported`; no parent).
- **Physical idealizations**: Two ligands exchange with a finite ensemble at fixed state
  coefficients.
- **Validity regime**: Log activities are real. Conditional averages use sectors of positive
  weight.
- **Failure modes**: An unsupported sector has zero weight and cannot define a conditional law.
- **Regime-independent results**: The partition sum is the moment of the constant observable one.

A finite equilibrium ensemble in one phase exchanges two nonreacting ligands. Each state
has natural occupancies and an activity-independent nonnegative coefficient. At least one
coefficient is positive. With log activities `u = β μX`, `v = β μY` (chemical potentials
relative to standard state), the statistical weight is `K exp(X u + Y v)`.
The dimensionless grand potential is minus the log partition function.

A conditional association constant compares two specified X-occupancy sectors with positive
support. Its logarithmic derivative measures their difference in mean Y occupancy. For a
single X step the sectors are adjacent. A positive derivative at one activity describes
a local ensemble response. With several Y sites it need not increase every stepwise affinity:
at unit activity the Y polynomials 1 + 2y + y² and 1 + y + 4y² have means 1 and 3/2,
while the first Y association constant decreases from 2 to 1. For binary Y binding the
mean is the bound probability, strictly increasing in the conditional association constant
at fixed positive activity. The saturation results require positive empty and full sectors
and a positive finite capacity. The median is defined by endpoint coefficients and proved
to satisfy Wyman's equal-area condition.

Reference: J. Wyman and S. J. Gill, *Binding and Linkage* (1990), Ch. 1.
-/

namespace Chemlib.Biochemistry.WymanLinkage

open Filter
open scoped Topology Interval

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- State occupancies and nonnegative coefficients with nonempty positive support. -/
structure ModelAssumptions (ι : Type*) where
  /-- Number of X ligands in each state. -/
  countX : ι → ℕ
  /-- Number of Y ligands in each state. -/
  countY : ι → ℕ
  /-- Activity-independent statistical coefficient of each state. -/
  coeff : ι → ℝ
  nonneg : ∀ s, 0 ≤ coeff s
  supported : ∃ s, 0 < coeff s

variable (M : ModelAssumptions ι)

/-- Real-valued X occupancy. -/
def X (s : ι) : ℝ := M.countX s
/-- Real-valued Y occupancy. -/
def Y (s : ι) : ℝ := M.countY s

/-- State weight at log activities `u` and `v`. -/
def weight (u v : ℝ) (s : ι) : ℝ :=
  M.coeff s * Real.exp (X M s * u + Y M s * v)

/-- Unnormalized weighted sum of an observable. -/
def moment (f : ι → ℝ) (u v : ℝ) : ℝ := ∑ s, weight M u v s * f s

/-- Sum of all state weights. -/
def partition (u v : ℝ) : ℝ := moment M (fun _ => 1) u v

/-- Natural logarithm of the partition function. -/
def logPartition (u v : ℝ) : ℝ := Real.log (partition M u v)

/-- Normalized ensemble average. -/
def mean (f : ι → ℝ) (u v : ℝ) : ℝ := moment M f u v / partition M u v

/-- Mean product of two centered observables. -/
def covariance (f g : ι → ℝ) (u v : ℝ) : ℝ :=
  mean M (fun s => (f s - mean M f u v) * (g s - mean M g u v)) u v

omit [Fintype ι] in
private theorem weight_nn (u v : ℝ) (s : ι) : 0 ≤ weight M u v s :=
  mul_nonneg (M.nonneg s) (Real.exp_pos _).le

private theorem partition_pos (u v : ℝ) : 0 < partition M u v := by
  obtain ⟨s, hs⟩ := M.supported
  simp only [partition, moment, mul_one]
  exact Finset.sum_pos' (fun i _ => weight_nn M u v i)
    ⟨s, Finset.mem_univ _, mul_pos hs (Real.exp_pos _)⟩

omit [Fintype ι] in
theorem modelAssumptions_nonempty [Nonempty ι] : Nonempty (ModelAssumptions ι) :=
  ⟨⟨fun _ => 0, fun _ => 0, fun _ => 1, fun _ => zero_le_one,
    ⟨Classical.arbitrary ι, zero_lt_one⟩⟩⟩

private theorem moment_deriv (f : ι → ℝ) {p q : ℝ → ℝ} {a b t : ℝ}
    (hp : HasDerivAt p a t) (hq : HasDerivAt q b t) :
    HasDerivAt (fun z => moment M f (p z) (q z))
      (moment M (fun s => f s * (X M s * a + Y M s * b)) (p t) (q t)) t := by
  apply HasDerivAt.fun_sum
  intro s _
  have h := (((hp.const_mul (X M s)).add (hq.const_mul (Y M s))).exp.const_mul
    (M.coeff s)).mul_const (f s)
  convert h using 1 <;> first | rfl | simp only [weight, Pi.add_apply]; ring

private theorem moment_x (f : ι → ℝ) (u v : ℝ) :
    HasDerivAt (fun z => moment M f z v)
      (moment M (fun s => f s * X M s) u v) u := by
  simpa using moment_deriv M f (hasDerivAt_id u) (hasDerivAt_const u v)

private theorem moment_y (f : ι → ℝ) (u v : ℝ) :
    HasDerivAt (moment M f u) (moment M (fun s => f s * Y M s) u v) v := by
  simpa using moment_deriv M f (hasDerivAt_const v u) (hasDerivAt_id v)

private theorem part_x (u v : ℝ) : HasDerivAt (fun z => partition M z v)
    (moment M (X M) u v) u := by
  simpa [partition] using moment_x M (fun _ => 1) u v

private theorem part_y (u v : ℝ) : HasDerivAt (partition M u) (moment M (Y M) u v) v := by
  change HasDerivAt (moment M (fun _ => 1) u) _ v
  simpa using moment_y M (fun _ => 1) u v

theorem logPartition_hasDerivAt_X (u v : ℝ) :
    HasDerivAt (fun z => logPartition M z v) (mean M (X M) u v) u :=
  (part_x M u v).log (partition_pos M u v).ne'

theorem logPartition_hasDerivAt_Y (u v : ℝ) :
    HasDerivAt (logPartition M u) (mean M (Y M) u v) v :=
  (part_y M u v).log (partition_pos M u v).ne'

/-- Grand potential in chemical-potential coordinates, with positive inverse thermal energy β. -/
def grandPotential (β μX μY : ℝ) : ℝ := -logPartition M (β * μX) (β * μY) / β

/-- The model gives normalized populations and the thermodynamic responses to both chemical
potentials, including the sign and thermal-energy conversion from the log binding polynomial. -/
theorem modelAssumptions_bridge {β : ℝ} (hβ : 0 < β) (μX μY : ℝ) :
    let u := β * μX
    let v := β * μY
    0 < partition M u v ∧ (∀ s, 0 ≤ weight M u v s / partition M u v) ∧
    (∑ s, weight M u v s / partition M u v) = 1 ∧
    HasDerivAt (fun z => grandPotential M β z μY) (-mean M (X M) u v) μX ∧
    HasDerivAt (grandPotential M β μX) (-mean M (Y M) u v) μY := by
  dsimp only
  refine ⟨partition_pos M _ _, fun s => div_nonneg (weight_nn M _ _ s) (partition_pos M _ _).le,
    ?_, ?_, ?_⟩
  · rw [← Finset.sum_div]
    simpa [partition, moment] using div_self (partition_pos M (β*μX) (β*μY)).ne'
  · have h := (((logPartition_hasDerivAt_X M (β*μX) (β*μY)).comp μX
      ((hasDerivAt_id μX).const_mul β)).neg).div_const β
    simpa [grandPotential, Function.comp_def, neg_div, hβ.ne'] using h
  · change HasDerivAt (fun z => grandPotential M β μX z) _ _
    have h := (((logPartition_hasDerivAt_Y M (β*μX) (β*μY)).comp μY
      ((hasDerivAt_id μY).const_mul β)).neg).div_const β
    simpa [grandPotential, Function.comp_def, neg_div, hβ.ne'] using h

private theorem covariance_raw (f g : ι → ℝ) (u v : ℝ) :
    covariance M f g u v = mean M (fun s => f s * g s) u v -
      mean M f u v * mean M g u v := by
  let F := mean M f u v
  let G := mean M g u v
  have h : moment M (fun s => (f s - F) * (g s - G)) u v =
      moment M (fun s => f s * g s) u v - moment M f u v * G -
      moment M g u v * F + partition M u v * F * G := by
    simp only [moment, partition, mul_one, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s _
    ring
  change moment M _ u v / partition M u v = _
  rw [h]
  dsimp only [F, G, mean]
  field_simp [(partition_pos M u v).ne']
  ring

private theorem covariance_swap (f g : ι → ℝ) (u v : ℝ) :
    covariance M f g u v = covariance M g f u v := by
  simp only [covariance, mul_comm]

private theorem mean_x (f : ι → ℝ) (u v : ℝ) :
    HasDerivAt (fun z => mean M f z v) (covariance M f (X M) u v) u := by
  rw [covariance_raw]
  convert (moment_x M f u v).div (part_x M u v) (partition_pos M u v).ne' using 1 <;> try rfl
  unfold mean
  field_simp [(partition_pos M u v).ne']

private theorem mean_y (f : ι → ℝ) (u v : ℝ) :
    HasDerivAt (mean M f u) (covariance M f (Y M) u v) v := by
  rw [covariance_raw]
  convert (moment_y M f u v).div (part_y M u v) (partition_pos M u v).ne' using 1 <;> try rfl
  unfold mean
  field_simp [(partition_pos M u v).ne']

theorem meanX_hasDerivAt_Y (u v : ℝ) :
    HasDerivAt (mean M (X M) u) (covariance M (X M) (Y M) u v) v := mean_y M _ u v

theorem meanY_hasDerivAt_X (u v : ℝ) :
    HasDerivAt (fun z => mean M (Y M) z v) (covariance M (X M) (Y M) u v) u := by
  rw [covariance_swap]
  exact mean_x M _ u v

/-- Both mixed derivatives of the log binding potential equal the same centered moment. -/
theorem mixedPartials_eq_covariance (u v : ℝ) :
    deriv (fun t => deriv (fun z => logPartition M z t) u) v = covariance M (X M) (Y M) u v ∧
    deriv (fun z => deriv (logPartition M z) v) u = covariance M (X M) (Y M) u v := by
  simp only [(logPartition_hasDerivAt_X M _ _).deriv, (logPartition_hasDerivAt_Y M _ _).deriv]
  exact ⟨(meanX_hasDerivAt_Y M u v).deriv, (meanY_hasDerivAt_X M u v).deriv⟩

private theorem variance_nn (f : ι → ℝ) (u v : ℝ) : 0 ≤ covariance M f f u v :=
  div_nonneg (Finset.sum_nonneg fun s _ =>
    mul_nonneg (weight_nn M u v s) (mul_self_nonneg _)) (partition_pos M u v).le

theorem selfResponses_eq_variances (u v : ℝ) :
    HasDerivAt (fun z => mean M (X M) z v) (covariance M (X M) (X M) u v) u ∧
    HasDerivAt (mean M (Y M) u) (covariance M (Y M) (Y M) u v) v ∧
    0 ≤ covariance M (X M) (X M) u v ∧ 0 ≤ covariance M (Y M) (Y M) u v :=
  ⟨mean_x M _ u v, mean_y M _ u v, variance_nn M _ u v, variance_nn M _ u v⟩

/-- Positive semidefiniteness of the full response matrix, including its off-diagonal term. -/
theorem responseMatrix_posSemidefinite (u v a b : ℝ) :
    0 ≤ a^2 * covariance M (X M) (X M) u v +
      2*a*b * covariance M (X M) (Y M) u v + b^2 * covariance M (Y M) (Y M) u v := by
  let dx := fun s => X M s - mean M (X M) u v
  let dy := fun s => Y M s - mean M (Y M) u v
  have h : 0 ≤ (∑ s, weight M u v s * (a * dx s + b * dy s)^2) / partition M u v :=
    div_nonneg (Finset.sum_nonneg fun s _ => mul_nonneg (weight_nn M u v s) (sq_nonneg _))
      (partition_pos M u v).le
  convert h using 1
  simp only [covariance, mean, moment, dx, dy, ← mul_div_assoc, ← add_div,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Selection of states with a specified number of X ligands. -/
def indicator (k : ℕ) (s : ι) : ℝ := if M.countX s = k then 1 else 0

/-- Positive support in the sector with exactly `k` X ligands. -/
def Occupied (k : ℕ) : Prop := ∃ s, M.countX s = k ∧ 0 < M.coeff s

/-- Coefficient of the X activity to power k, after summing over Y binding. -/
def sectorSum (k : ℕ) (v : ℝ) : ℝ := moment M (indicator M k) 0 v

/-- Conditional mean Y occupancy in X sector `k`. -/
def sectorMeanY (k : ℕ) (v : ℝ) : ℝ :=
  moment M (fun s => indicator M k s * Y M s) 0 v / sectorSum M k v

/-- Ratio of sector weights for the transition from `k` to `l`. -/
def association (k l : ℕ) (v : ℝ) : ℝ := sectorSum M l v / sectorSum M k v

/-- Change in mean Y occupancy from sector `k` to sector `l`. -/
def uptakeDifference (k l : ℕ) (v : ℝ) : ℝ := sectorMeanY M l v - sectorMeanY M k v

private theorem sector_pos {k : ℕ} (hk : Occupied M k) (v : ℝ) : 0 < sectorSum M k v := by
  obtain ⟨s, hs, hpos⟩ := hk
  apply Finset.sum_pos' (fun i _ => mul_nonneg (weight_nn M 0 v i)
    (show 0 ≤ indicator M k i by unfold indicator; split <;> norm_num))
  refine ⟨s, Finset.mem_univ _, ?_⟩
  simpa [indicator, hs, weight] using mul_pos hpos (Real.exp_pos (Y M s * v))

private theorem sector_deriv (k : ℕ) (v : ℝ) :
    HasDerivAt (sectorSum M k) (moment M (fun s => indicator M k s * Y M s) 0 v) v :=
  moment_y M _ 0 v

private theorem conditional_mean_cont {k : ℕ} (hk : Occupied M k) :
    Continuous (sectorMeanY M k) :=
  continuous_iff_continuousAt.mpr fun v =>
    (moment_y M _ 0 v).continuousAt.div (sector_deriv M k v).continuousAt (sector_pos M hk v).ne'

/-- Wyman's linkage equation for the effective association between two populated X sectors. -/
theorem logAssociation_hasDerivAt {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l) (v : ℝ) :
    HasDerivAt (fun t => Real.log (association M k l t)) (uptakeDifference M k l v) v := by
  have h := ((sector_deriv M l v).log (sector_pos M hl v).ne').sub
    ((sector_deriv M k v).log (sector_pos M hk v).ne')
  simpa only [association, Real.log_div (sector_pos M hl _).ne' (sector_pos M hk _).ne',
    Pi.sub_def, uptakeDifference, sectorMeanY] using h

theorem positiveLinkage_iff {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l) (v : ℝ) :
    0 < deriv (fun t => Real.log (association M k l t)) v ↔
      sectorMeanY M k v < sectorMeanY M l v := by
  rw [(logAssociation_hasDerivAt M hk hl v).deriv, uptakeDifference, sub_pos]

/-- Two X sectors with Y coefficient rows (1,2,1) and (1,1,4). -/
def twoSiteExample : ModelAssumptions (Fin 2 × Fin 3) where
  countX := fun s => s.1.val
  countY := fun s => s.2.val
  coeff := fun s => if s.1 = 0 then (if s.2 = 1 then 2 else 1)
                     else (if s.2 = 2 then 4 else 1)
  nonneg := by intro s; split <;> split <;> norm_num
  supported := ⟨(0,0), by norm_num⟩

/-- Locally increasing X affinity is compatible with a smaller first Y association constant. -/
theorem positiveLinkage_stepwise_counterexample :
    deriv (fun t => Real.log (association twoSiteExample 0 1 t)) 0 = 1 / 2 ∧
    twoSiteExample.coeff (1,1) / twoSiteExample.coeff (1,0) <
      twoSiteExample.coeff (0,1) / twoSiteExample.coeff (0,0) := by
  have hk : Occupied twoSiteExample 0 := ⟨(0,0), rfl, by norm_num [twoSiteExample]⟩
  have hl : Occupied twoSiteExample 1 := ⟨(1,0), rfl, by norm_num [twoSiteExample]⟩
  rw [(logAssociation_hasDerivAt _ hk hl _).deriv]
  norm_num [uptakeDifference, sectorMeanY, sectorSum, moment, indicator, weight, Y,
    twoSiteExample, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]

/-- Association free energy in energy units, with thermal energy τ = RT. -/
def linkageFreeEnergy (k l : ℕ) (τ v : ℝ) : ℝ := -τ * Real.log (association M k l v)

private theorem uptake_integral {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l) (a b : ℝ) :
    (∫ v in a..b, uptakeDifference M k l v) =
      Real.log (association M k l b) - Real.log (association M k l a) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => logAssociation_hasDerivAt M hk hl v)
    (((conditional_mean_cont M hl).sub (conditional_mean_cont M hk)).intervalIntegrable ..)

theorem linkageFreeEnergy_integral {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l)
    (τ a b : ℝ) : linkageFreeEnergy M k l τ b - linkageFreeEnergy M k l τ a =
      -τ * ∫ v in a..b, uptakeDifference M k l v := by
  rw [uptake_integral M hk hl]
  unfold linkageFreeEnergy
  ring

/-- Bohr linkage for Y = proton: the base-ten log affinity has pH slope minus proton uptake. -/
theorem bohrSlope {k l : ℕ} (hk : Occupied M k) (hl : Occupied M l) (pH : ℝ) :
    HasDerivAt (fun p => Real.log (association M k l (-Real.log 10 * p)) / Real.log 10)
      (-uptakeDifference M k l (-Real.log 10 * pH)) pH := by
  have h := ((logAssociation_hasDerivAt M hk hl _).comp pH
    ((hasDerivAt_id pH).const_mul (-Real.log 10))).div_const (Real.log 10)
  convert h using 1 <;> first | rfl | simp
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 10)).ne']

/-- Activity at which the empty and saturated terms of the X polynomial balance. -/
def medianActivity (n : ℕ) (v : ℝ) : ℝ := Real.exp (-Real.log (association M 0 n v) / n)

/-- Shift in log median activity is the integrated empty-minus-saturated effector uptake
per ligand. The endpoint equation applies to any two populated endpoint coefficients. -/
theorem medianActivity_linkageIntegral {n : ℕ} (hn : 0 < n)
    (h0 : Occupied M 0) (hN : Occupied M n) (a b : ℝ) :
    (n : ℝ) * (Real.log (medianActivity M n b) - Real.log (medianActivity M n a)) =
      -(∫ v in a..b, uptakeDifference M 0 n v) := by
  simp only [medianActivity, Real.log_exp, uptake_integral M h0 hN]
  field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
  ring

/-- At either endpoint the appropriately rescaled partition function retains only its
endpoint coefficient. The direction a is negative at the empty end and positive at saturation. -/
private theorem endpoint_limit {k : ℕ} (hk : Occupied M k) (v a : ℝ)
    (hd : ∀ s, M.coeff s ≠ 0 → M.countX s ≠ k → (X M s - k) * a < 0) :
    Tendsto (fun r => logPartition M (a*r) v - k*(a*r)) atTop (𝓝 (Real.log (sectorSum M k v))) := by
  let term := fun (s : ι) (r : ℝ) =>
    weight M 0 v s * Real.exp (((X M s - k) * a) * r)
  have ht (s : ι) : Tendsto (term s) atTop (𝓝 (weight M 0 v s * indicator M k s)) := by
    by_cases hs : M.countX s = k
    · simp [term, X, hs, indicator]
    by_cases hz : M.coeff s = 0
    · simp [term, weight, hz]
    have h := Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (hd s hz hs)).2 tendsto_id)
    simpa [term, indicator, hs, Function.comp_def] using h.const_mul (weight M 0 v s)
  have hsum := tendsto_finsetSum Finset.univ (fun s _ => ht s)
  have heq (r : ℝ) : ∑ s, term s r = partition M (a*r) v / Real.exp (k*(a*r)) := by
    simp only [partition, moment, mul_one, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro s _
    simp only [term, weight, mul_zero, zero_add, mul_assoc, ← Real.exp_add, mul_div_assoc,
      ← Real.exp_sub]
    congr 2
    ring
  have hlog := hsum.log (show sectorSum M k v ≠ 0 from (sector_pos M hk v).ne')
  simpa only [heq, Real.log_div (partition_pos M _ _).ne' (Real.exp_pos _).ne',
    Real.log_exp, logPartition, sectorSum, moment] using hlog

/-- The two improper areas on either side of the log median exist separately and are equal.
Only positive-weight states constrain the capacity. -/
theorem medianActivity_equalAreas {n : ℕ} (hn : 0 < n)
    (h0 : Occupied M 0) (hN : Occupied M n) (hcap : ∀ s, 0 < M.coeff s → M.countX s ≤ n)
    (v : ℝ) :
    let m := Real.log (medianActivity M n v)
    let area := logPartition M m v - Real.log (sectorSum M 0 v)
    Tendsto (fun r => ∫ u in (-r)..m, mean M (X M) u v) atTop (𝓝 area) ∧
    Tendsto (fun r => ∫ u in m..r, (n : ℝ) - mean M (X M) u v) atTop (𝓝 area) := by
  let m := Real.log (medianActivity M n v)
  change Tendsto (fun r => ∫ u in (-r)..m, _) _ _ ∧ Tendsto (fun r => ∫ u in m..r, _) _ _
  have hc : Continuous (fun u => mean M (X M) u v) :=
    continuous_iff_continuousAt.mpr fun u => (mean_x M _ u v).continuousAt
  have hi (a b : ℝ) : (∫ u in a..b, mean M (X M) u v) =
      logPartition M b v - logPartition M a v :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => logPartition_hasDerivAt_X M u v)
      (hc.intervalIntegrable ..)
  have hlow : Tendsto (fun r => logPartition M (-r) v) atTop (𝓝 (Real.log (sectorSum M 0 v))) := by
    simpa using endpoint_limit M h0 v (-1) (by
      intro s _ hs
      have h : (0 : ℝ) < X M s := by
        unfold X
        exact_mod_cast Nat.pos_of_ne_zero hs
      simpa using h)
  have hhigh : Tendsto (fun r => logPartition M r v - n*r) atTop (𝓝
      (Real.log (sectorSum M n v))) := by
    simpa using endpoint_limit M hN v 1 (by
      intro s hz hs
      have h : X M s < (n : ℝ) := by
        unfold X
        exact_mod_cast lt_of_le_of_ne (hcap s (lt_of_le_of_ne (M.nonneg s) hz.symm)) hs
      simpa using h)
  have hm : (n : ℝ) * m = Real.log (sectorSum M 0 v) - Real.log (sectorSum M n v) := by
    simp only [m, medianActivity, Real.log_exp, association,
      Real.log_div (sector_pos M hN _).ne' (sector_pos M h0 _).ne']
    field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
    ring
  constructor
  · simpa only [hi] using tendsto_const_nhds.sub hlow
  · have ht := (tendsto_const_nhds (x := logPartition M m v - n*m)).sub hhigh
    have harea : logPartition M m v - n*m - Real.log (sectorSum M n v) =
        logPartition M m v - Real.log (sectorSum M 0 v) := by rw [hm]; ring
    rw [harea] at ht
    refine ht.congr fun r => ?_
    rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hc.intervalIntegrable ..), hi]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring

end

end Chemlib.Biochemistry.WymanLinkage
