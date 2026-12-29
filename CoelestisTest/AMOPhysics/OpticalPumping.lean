import Coelestis.AMOPhysics.OpticalPumping

/-!
# Tests for AM-30 · Optical pumping

Non-vacuity: the D1 data (`Γ = (Γp, 0)`, branching rows `(2/3, 1/3)` and `(0, 1)`) satisfy every
hypothesis of the general theorems (nonnegative rates and branching ratios, unit row sums, no
downward branching, the non-stretched level pumped with positive net loss `Γp/3`), and so does a
three-level example. Known answers: with `Γp = 3`, `γ = 1` the D1 stationary state is
`(1/4, 3/4)`, its polarization is `1/2`, its mean index `3/4` exceeds the unpolarized `1/2`;
the fully polarized `(0, 1)` is stationary without relaxation and `(1/2, 1/2)` is not.
-/

namespace Coelestis.AMOPhysics.Test

open Coelestis.AMOPhysics
open Filter Topology

/-- The D1 non-stretched level has net loss rate `Γp/3`. -/
example (Γp : ℝ) : netLossRate (d1PumpRate Γp) d1Branching 0 = Γp / 3 := by
  norm_num [netLossRate, d1PumpRate, d1Branching]; ring

/-- The D1 stretched state is a trap. -/
example (Γp : ℝ) : netLossRate (d1PumpRate Γp) d1Branching 1 = 0 := by
  simp [netLossRate, d1PumpRate]

/-- Full polarization `(0, 1)` is stationary without relaxation, `(1/2, 1/2)` is not. -/
example : IsStationary (pumpGenerator (d1PumpRate 3) d1Branching) ![0, 1] :=
  ((d1_unique_stationary 3 (by norm_num) ![0, 1]).2 rfl).2

example : ¬ IsStationary (pumpGenerator (d1PumpRate 3) d1Branching) ![1 / 2, 1 / 2] := by
  intro h
  have := congrFun h 1
  simp [pumpGenerator_mulVec, Fin.sum_univ_two, d1PumpRate, d1Branching] at this

/-- Known answer: `Γp = 3`, `γ = 1` gives `p = (1/4, 3/4)`. -/
example : IsDistribution (![1 / 4, 3 / 4] : Fin 2 → ℝ) ∧
    IsStationary (pumpRelaxGenerator (d1PumpRate 3) d1Branching 1) ![1 / 4, 3 / 4] := by
  rw [d1_relax_stationary_iff 3 1 (by norm_num) (by norm_num)]
  funext i; fin_cases i <;> norm_num

example : (2 * (3 : ℝ) + 3 * 1) / (2 * 3 + 6 * 1) - 3 * 1 / (2 * 3 + 6 * 1) = 1 / 2 := by
  rw [(d1_relax_polarization 3 1 (by norm_num) (by norm_num)).1]; norm_num

/-- Unpolarized mean index `1/2` and stationary mean `3/4` for `d = 2`. -/
example : meanIndex (fun _ : Fin 2 => 1 / ((1 : ℕ) + 1 : ℝ)) = 1 / 2 := by
  norm_num [meanIndex, Fin.sum_univ_two]

example : meanIndex (![1 / 4, 3 / 4] : Fin 2 → ℝ) = 3 / 4 := by
  norm_num [meanIndex, Fin.sum_univ_two]

/-- The general mean theorem applies to the D1 data (non-vacuity of its hypotheses). -/
example : meanIndex (fun _ : Fin 2 => 1 / ((1 : ℕ) + 1 : ℝ)) <
    meanIndex (![1 / 4, 3 / 4] : Fin 2 → ℝ) := by
  have hStat := ((d1_relax_stationary_iff 3 1 (by norm_num) (by norm_num) ![1 / 4, 3 / 4]).2
    (by funext i; fin_cases i <;> norm_num)).2
  exact pumpRelax_mean_gt_unpolarized (n := 1) (d1PumpRate 3) d1Branching 1
    (fun i => by fin_cases i <;> norm_num [d1PumpRate]) d1Branching_nonneg d1Branching_sum
    d1Branching_noDownward (by norm_num)
    ⟨0, by norm_num [netLossRate, d1PumpRate, d1Branching]⟩ _
    (by rw [Fin.sum_univ_two]; norm_num) hStat

/-- A three-level example (`J = 1`, `m = −1, 0, +1`) satisfying the selection rule hypotheses:
decays from `m' = m + 1` with branching `1/2` back and `1/2` up; `m = +1` is dark. -/
private noncomputable def threeBranching : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 2, 1 / 2, 0], ![0, 1 / 2, 1 / 2], ![0, 0, 1]]

example : (∀ i j, 0 ≤ threeBranching i j) ∧ (∀ i, ∑ j, threeBranching i j = 1) ∧
    (∀ i j, j < i → threeBranching i j = 0) := by
  refine ⟨fun i j => ?_, fun i => ?_, fun i j h => ?_⟩
  · fin_cases i <;> fin_cases j <;> norm_num [threeBranching]
  · fin_cases i <;> norm_num [threeBranching, Fin.sum_univ_three]
  · fin_cases i <;> fin_cases j <;> simp_all [threeBranching]

/-- For this three-level example the unique stationary distribution is `δ_{m=+1}`. -/
example (p : Fin 3 → ℝ) :
    (IsDistribution p ∧ IsStationary (pumpGenerator ![1, 1, 0] threeBranching) p) ↔
      p = Pi.single (Fin.last 2) 1 := by
  refine pump_unique_stationary (n := 2) _ _ (fun i j => ?_) (fun i => ?_) (fun i j h => ?_)
    (fun i hi => ?_) p
  · fin_cases i <;> fin_cases j <;> norm_num [threeBranching]
  · fin_cases i <;> simp [threeBranching, Fin.sum_univ_succ] <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp_all [threeBranching]
  · fin_cases i <;> simp_all [netLossRate, threeBranching] <;> norm_num

-- ==== appended: R-AM30 (Claude Opus 5.5 medium, 2026-12-25) ====

/-! Tests of the restored items. Non-vacuity: the D1 data with `Γp = 3`, `γ = 1` satisfy every
hypothesis of `pumpRelax_tendsto`, with the solution `p(t) = exp(t L) (1, 0)` and the
stationary vector `(1/4, 3/4)`. Known answers: the D1 decay channels have squared
Clebsch–Gordan coefficients `2/3` and `1/3` summing to one, and the D1 solution from `(1, 0)` is
`(1/4 + (3/4) e^{−2t}, 3/4 − (3/4) e^{−2t})`. -/

/-- Known answer: the two decay channels of `m' = +1/2` exhaust the branching. -/
example : PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 1 0 ^ 2 +
    PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 0 1 ^ 2 = 1 := by
  rw [d1_cg_sq_bright, d1_cg_sq_dark]; norm_num

/-- Known answer: the bright channel `m' = +1/2 → m = −1/2` is the `2/3` entry of `d1Branching`. -/
example : d1Branching 0 0 = 2 / 3 := by
  rw [d1Branching_eq_cg_sq]; exact d1_cg_sq_bright

/-- A channel violating the weight rule (`m = +1/2`, `q = +1`) vanishes. -/
example : PhyslibAlpha.Sl2.cgCoefficient 1 2 1 0 0 0 = 0 := d1_cg_eq_zero (by norm_num)

/-- Known answer: the D1 solution with `Γp = 3`, `γ = 1` from `(1, 0)`. -/
example (t : ℝ) :
    rateEvolution (pumpRelaxGenerator (d1PumpRate 3) d1Branching 1) t ![1, 0] =
      ![1 / 4 + 3 / 4 * Real.exp (-(2 * t)), 3 / 4 - 3 / 4 * Real.exp (-(2 * t))] := by
  have hStat : IsStationary (pumpRelaxGenerator (d1PumpRate 3) d1Branching 1) ![1 / 4, 3 / 4] :=
    ((d1_relax_stationary_iff 3 1 (by norm_num) (by norm_num) _).2 (by
      funext i; fin_cases i <;> norm_num)).2
  rw [d1_evolution 3 1 ![1, 0] ![1 / 4, 3 / 4] hStat (by simp [Fin.sum_univ_two]; norm_num) t]
  have h2 : -((3 / 3 + 1) * t) = -(2 * t) := by ring
  rw [h2]
  funext i
  fin_cases i <;> simp <;> ring

/-- Non-vacuity of `pumpRelax_tendsto`: the D1 solution from `(1, 0)` converges to `(1/4, 3/4)`. -/
example : Tendsto (fun t => rateEvolution (pumpRelaxGenerator (d1PumpRate 3) d1Branching 1) t ![1, 0])
    atTop (𝓝 ![1 / 4, 3 / 4]) := by
  have hStat : IsStationary (pumpRelaxGenerator (d1PumpRate 3) d1Branching 1) ![1 / 4, 3 / 4] :=
    ((d1_relax_stationary_iff 3 1 (by norm_num) (by norm_num) _).2 (by
      funext i; fin_cases i <;> norm_num)).2
  refine pumpRelax_tendsto (d1PumpRate 3) d1Branching 1 (fun i => ?_) d1Branching_nonneg
    d1Branching_sum (by norm_num) _ (fun t _ => rateEvolution_hasDerivAt _ _ t) _ hStat ?_
  · fin_cases i <;> norm_num [d1PumpRate]
  · simp [rateEvolution_zero, Fin.sum_univ_two]; norm_num

end Coelestis.AMOPhysics.Test
