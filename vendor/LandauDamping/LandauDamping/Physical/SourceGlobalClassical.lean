import LandauDamping.Physical.SourceClassicalEndpoint
import LandauDamping.Limit.EpsilonLimit.GlobalSolution

/-! # Endpoint regularity of the single global physical solution -/

namespace LandauDamping.Limit

open FieldTrace Geometry
open scoped ContDiff

variable {d : ℕ} {P : LDParameters d}

/-- The same global solution is jointly `C¹` on every closed forward slab. -/
theorem GlobalEquationFamily.contDiffOn_one_globalClassicalSolution_closed
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ 1 (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      H.globalClassicalSolution p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
  let n := Nat.ceil T + 1
  have hTn : T ∈ Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T :=
    H.mem_Icc_horizonCeil hT.le
  have hlocal := (H.horizon n).contDiffOn_one_classicalSolution_closed (hT.trans_le hTn.2)
  have hsub : Set.Icc (0 : ℝ) T ×ˢ
      (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d))) ⊆
      Set.Icc (0 : ℝ) (H.horizon n).toEpsilonLimitSetup.T ×ˢ Set.univ := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans hTn.2⟩, hp.2⟩
  apply (hlocal.mono hsub).congr
  intro p hp
  exact H.globalClassicalSolution_eq_horizon hq hq0 n hp.1.1
    ⟨hp.1.1, hp.1.2.trans hTn.2⟩ p.2.1 p.2.2

/-- The half-open forward slab required by the independent physical competitor. -/
theorem GlobalEquationFamily.contDiffOn_one_globalClassicalSolution_Ico
    (H : GlobalEquationFamily P) {q : ℕ} (hq : d < 2 * q)
    (hq0 : q ≤ Nat.floor P.m) {T : ℝ} (hT : 0 < T) :
    ContDiffOn ℝ 1 (fun p : ℝ × X d × EuclideanSpace ℝ (Fin d) =>
      H.globalClassicalSolution p.1 p.2.1 p.2.2)
      (Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) :=
  (H.contDiffOn_one_globalClassicalSolution_closed hq hq0 hT).mono
    (Set.prod_mono Set.Ico_subset_Icc_self Set.Subset.rfl)

end LandauDamping.Limit
