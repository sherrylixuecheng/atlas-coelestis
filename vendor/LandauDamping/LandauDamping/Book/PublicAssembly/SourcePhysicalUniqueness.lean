import LandauDamping.Book.PublicAssembly.PhysicalUniquenessSchwartz
import LandauDamping.Physical.SourcePhysicalCompetitor
import LandauDamping.Book.Independent.PhysicalCompetitorBridge

/-! # Uniqueness of the source construction on arbitrary competitor lifetimes

For each tested time we compare on a slightly larger closed interval inside the competitor's
lifetime, using a construction horizon that contains that interval.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ}

/-- Any physical competitor with the same initial datum equals the source construction on
its entire nonnegative half-open lifetime. All internal horizon parameters are discharged. -/
theorem SourceConstruction.eq_of_physicalCompetitor
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (hm : d + 4 ≤ Nat.floor P.m) (hq0 : q0Admissible P ((d : ℝ) + 1))
    {M0 : ℕ} {lam0 : ℝ} (hM0 : d + 3 ≤ M0) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hf0real : ∀ v, conj (f0 v) = f0 v)
    (hCW : 0 < C_W)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ k, W (-k) = conj (W k))
    {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hK : physClassFloorK d ≤ K) (hL : physClassFloorL d ≤ L)
    (H : PhysicalCompetitor W T K L n0 f0 F)
    (hF0 : ∀ x v, F 0 x v = R.sourcePhysicalSolution 0 x v) :
    ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x v, F t x v = R.sourcePhysicalSolution t x v := by
  classical
  have hd : 1 ≤ d := P.hd
  let q := momentTraceOrder d
  have hq : d < 2 * q := lt_two_mul_momentTraceOrder d
  have hqr : (d : ℝ) / 2 < (q : ℝ) := by
    have hh : (d : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hq
    linarith
  have hnr : (d : ℝ) / 2 < ((2 * q : ℕ) : ℝ) := by
    push_cast
    linarith
  have hqdef : q = d / 2 + 1 := rfl
  have hbudget : q + 2 + q ≤ Nat.floor P.m := momentTraceOrder_double_add_two_le hm
  have hfin' : AnalyticProfileL2 (2 * q + 1) lam0
      (schwartzProfile (velocityDilate f0)) := by
    intro alpha halpha
    exact hfin alpha (halpha.trans (by rw [hqdef]; omega))
  have hfinq : AnalyticProfileL2 (q + 1) lam0
      (schwartzProfile (velocityDilate f0)) := by
    intro alpha halpha
    exact hfin' alpha (by omega)
  let AD := analyticMomentDatum_of_schwartz (2 * q) (by linarith : 0 ≤ lam0 / 2)
    (by linarith : lam0 / 2 < lam0) (velocityDilate f0) hfin'
  intro t ht x v
  let j := Nat.ceil T + 1
  let Tc := (t + T) / 2
  have hTc0 : 0 ≤ Tc := by dsimp [Tc]; linarith [ht.1, ht.2]
  have hTcT : Tc < T := by dsimp [Tc]; linarith [ht.2]
  have htTc : t ≤ Tc := by dsimp [Tc]; linarith [ht.2]
  have hTD : T ≤ (R.H.horizon j).toEpsilonLimitSetup.T := (R.H.lt_horizonCeil T).le
  have hTcD : Tc ≤ (R.H.horizon j).toEpsilonLimitSetup.T := hTcT.le.trans hTD
  have hzeroD : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (R.H.horizon j).toEpsilonLimitSetup.T :=
    ⟨le_rfl, hTc0.trans hTcD⟩
  have hinit : ∀ x v, F 0 x v = (R.H.horizon j).classicalSolution 0 x v := by
    intro y w
    rw [hF0, R.sourcePhysicalSolution_of_nonneg le_rfl]
    exact R.H.globalClassicalSolution_eq_horizon hq (by omega) j le_rfl hzeroD y w
  have hKn : 5 * d + 6 ≤ K := hK
  have hLn : 2 * d + 4 ≤ L := hL
  have heq := (R.H.horizon j).classicalSolution_eq_of_physicalCompetitor_subhorizon
    (T := Tc) (T1 := T) (lam := lam0 / 2) (lam0 := lam0) (n := 2 * q) (nq := q)
    hqr hq hnr (by omega) hbudget (by omega) hK hL
    (by rw [hqdef]; omega) (by rw [hqdef]; omega) hCW hW hWconj hq0
    hTc0 hTcT (by linarith) AD hf0real H
    ((R.H.kernel_eq j).trans R.kernel) hTcD (R.sobolevOrder j)
    ((R.H.potentialConst_eq j).trans R.potentialConst)
    (R.potentialOrder j) (R.commutatorOrder j) (by linarith) hfinq
    ((R.H.equilibrium_eq j).trans R.equilibrium) (R.H.hconj j) hinit
  rw [R.sourcePhysicalSolution_of_nonneg ht.1]
  exact (heq t ⟨ht.1, htTc⟩ x v).trans
    (R.H.globalClassicalSolution_eq_horizon hq (by omega) j ht.1
      ⟨ht.1, htTc.trans hTcD⟩ x v).symm

end
end LandauDamping.Limit
