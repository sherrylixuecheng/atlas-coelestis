import Coelestis.CriticalPhenomena.KramersWannierGridDuality

/-!
# Tests for the Kramers–Wannier grid duality (CP-04)

Known answers on the one-square grid (its two even subgraphs, its partition function, and the
domain wall of a flipped plaquette), and witnesses that the hypotheses of the duality and of the
singular-point theorem can hold: the self-dual coupling satisfies `tanh K = e^{−2L}` with `L = K`,
and `f K = ½ log sinh 2K` obeys the Kramers–Wannier relation. The limit free energy equals
`log 2` at `K = 0`.
-/

set_option autoImplicit false

open Finset

namespace Coelestis.CriticalPhenomena

/-- Known answer: the one-square grid has exactly two even subgraphs, `∅` and its 4-cycle. -/
theorem kwGridTest_evenEdgeSets_one_one :
    evenEdgeSets (sqGridSrc 1 1) (sqGridTgt 1 1) = {∅, univ} := by
  decide

/-- Known answer: for one plaquette, `Z = 2⁴ cosh⁴ K (1 + tanh⁴ K)`. -/
example (K : ℝ) :
    multigraphIsingPartition (sqGridSrc 1 1) (sqGridTgt 1 1) K =
      16 * Real.cosh K ^ 4 * (1 + Real.tanh K ^ 4) := by
  have hCard : (univ : Finset (SqGridEdge 1 1)).card = 4 := by decide
  rw [sqGrid_highTemperature, kwGridTest_evenEdgeSets_one_one, sum_pair (by decide), card_empty,
    hCard, pow_zero]
  norm_num

/-- Known answer: flipping the single unit square against the outer face makes all four
edges domain walls. -/
example : disagreeEdges (sqGridFaceA 1 1) (sqGridFaceB 1 1)
    (fun f => if f = none then 0 else 1) = univ := by
  decide

/-- Known answer: the all-zero face configuration has no domain wall. -/
example : disagreeEdges (sqGridFaceA 2 3) (sqGridFaceB 2 3) (fun _ => 0) = ∅ := by
  decide

/-- Witness for `hDual`: at the self-dual coupling, `tanh K_c = e^{−2K_c}`. -/
theorem kwGridTest_selfDual_tanh :
    Real.tanh criticalCoupling = Real.exp (-2 * criticalCoupling) := by
  have h := tanh_eq_exp_neg_two_mul_dualCoupling criticalCoupling_pos
  rwa [(dualCoupling_eq_self_iff_eq_criticalCoupling criticalCoupling_pos).mpr rfl] at h

/-- The finite duality applies on the `2 × 2` grid at the self-dual coupling. -/
example :
    2 * Real.exp (criticalCoupling * (2 * (2 + 1) + (2 + 1) * 2 : ℕ)) *
        multigraphIsingPartition (sqGridSrc 2 2) (sqGridTgt 2 2) criticalCoupling =
      2 ^ ((2 + 1) * (2 + 1)) * Real.cosh criticalCoupling ^ (2 * (2 + 1) + (2 + 1) * 2) *
        multigraphIsingPartition (sqGridFaceA 2 2) (sqGridFaceB 2 2) criticalCoupling :=
  sqGrid_kramersWannier 2 2 kwGridTest_selfDual_tanh

/-- Witness for `hRel`: `f K = ½ log sinh 2K` satisfies `f K = f K* + log sinh 2K`. -/
theorem kwGridTest_halfLogSinh_rel : ∀ K, 0 < K →
    Real.log (Real.sinh (2 * K)) / 2 =
      Real.log (Real.sinh (2 * dualCoupling K)) / 2 + Real.log (Real.sinh (2 * K)) := by
  intro K hK
  have hProd := sinh_two_mul_dualCoupling hK
  have hs : 0 < Real.sinh (2 * K) := Real.sinh_pos_iff.mpr (by linarith)
  have hs' : 0 < Real.sinh (2 * dualCoupling K) :=
    Real.sinh_pos_iff.mpr (by linarith [dualCoupling_pos hK])
  have hLog : Real.log (Real.sinh (2 * K)) + Real.log (Real.sinh (2 * dualCoupling K)) = 0 := by
    rw [← Real.log_mul hs.ne' hs'.ne', hProd, Real.log_one]
  linarith

/-- The smoothness transfer theorem applies to this `f` (with `k = 2`). -/
example {K : ℝ} (hK : 0 < K) :
    ContDiffAt ℝ 2 (fun K => Real.log (Real.sinh (2 * K)) / 2) K ↔
      ContDiffAt ℝ 2 (fun K => Real.log (Real.sinh (2 * K)) / 2) (dualCoupling K) :=
  contDiffAt_iff_contDiffAt_dualCoupling _ kwGridTest_halfLogSinh_rel hK

/-- Known answer: at infinite temperature the free energy per site is `log 2`. -/
example : sqGridFreeEnergy 0 = Real.log 2 := by
  have h := sqGridFreeEnergy_bounds (le_refl (0 : ℝ))
  linarith [h.1, h.2]

/-- The unconditional free-energy duality at the self-dual point is consistent:
`log sinh 2K_c = 0`. -/
example : sqGridFreeEnergy criticalCoupling =
    sqGridFreeEnergy criticalCoupling + Real.log (Real.sinh (2 * criticalCoupling)) := by
  have h := sqGridFreeEnergy_kramersWannier criticalCoupling_pos
  rwa [(dualCoupling_eq_self_iff_eq_criticalCoupling criticalCoupling_pos).mpr rfl] at h

/-- At the critical coupling the free energy lies between `log 2` and `log 2 + 2K_c`. -/
example : Real.log 2 ≤ sqGridFreeEnergy criticalCoupling ∧
    sqGridFreeEnergy criticalCoupling ≤ Real.log 2 + 2 * criticalCoupling :=
  sqGridFreeEnergy_bounds criticalCoupling_pos.le

/-- At the self-dual coupling the soft mode has zero dispersion while the zone-edge
mode has dispersion `arcosh 3`. -/
example : onsagerDispersion criticalCoupling 0 = 0 ∧
    onsagerDispersion criticalCoupling (1 / 2) = Real.arcosh 3 := by
  constructor
  · exact (onsagerDispersion_zeroMomentum_eq_zero_iff _ criticalCoupling_pos).mpr
      sinh_two_mul_criticalCoupling
  · rw [onsagerDispersion, sinh_two_mul_criticalCoupling,
      show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    norm_num

/-- At twice the critical coupling the zero-momentum mode is gapped. -/
example : onsagerDispersion (2 * criticalCoupling) 0 ≠ 0 := by
  intro he
  have hc := criticalCoupling_pos
  have hs := (onsagerDispersion_zeroMomentum_eq_zero_iff _ (by positivity)).mp he
  rw [← sinh_two_mul_criticalCoupling] at hs
  linarith [Real.sinh_injective hs]

end Coelestis.CriticalPhenomena
