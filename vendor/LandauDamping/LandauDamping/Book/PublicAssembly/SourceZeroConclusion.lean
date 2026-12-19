import LandauDamping.Book.PublicAssembly.SourcePhysicalUniqueness
import LandauDamping.Physical.StationaryCompetitor
import LandauDamping.Book.Independent.SourcePhysicalClassAllTime
import LandauDamping.Book.Independent.Statement

/-! # Exact-zero source conclusion

The witness is the stationary equilibrium, with zero transport profile and scattering data.
The source construction is used only to discharge class membership and same-data uniqueness.
-/

namespace LandauDamping.Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ComplexConjugate
noncomputable section
variable {d : ℕ}

/-- The full independent conclusion for a zero perturbation, with exact zero bounds.
No positive perturbation budget is substituted into the displayed estimates. -/
theorem SourceConstruction.mvConclusion_zero
    {P : LDParameters d} {W : LatticeVec d → ℂ} {C_W : ℝ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {EC : EquilibriumClass P W C_W (analyticMomentFamilyOfSchwartz (velocityDilate f0))}
    {KF epsStar : ℝ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (R : SourceConstruction P W (velocityDilate f0) EC KF epsStar u)
    (D : IndepMV.SourceDatum (Nat.floor P.m) P.lam1 P.s u a)
    (hu : ∀ x v, u x v = 0)
    (hm : d + 4 ≤ Nat.floor P.m) (hq0 : q0Admissible P ((d : ℝ) + 1))
    (hs : P.s < 1) (hsstar : P.sstar < 1)
    {M0 q : ℕ} {lam0 : ℝ} (hM0 : d + 3 ≤ M0) (hlam0 : 0 < lam0)
    (hfin : AnalyticProfileL2 M0 lam0 (schwartzProfile (velocityDilate f0)))
    (hq : d < 2 * q) {K L : ℕ} (hLM : L ≤ M0)
    (hbudget : L + q ≤ Nat.floor P.m)
    (hf0real : ∀ v, conj (f0 v) = f0 v)
    (hCW : 0 < C_W)
    (hW : ∀ k, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ k, W (-k) = conj (W k))
    (hK : physClassFloorK d ≤ K) (hL : physClassFloorL d ≤ L) (C : ℝ) :
    IndepMV.MVConclusion d (-W) P.s P.lam1 P.lam2 (Nat.floor P.m) K L C 0 f0 u := by
  classical
  have heq0 : ∀ x v, R.sourcePhysicalSolution 0 x v = f0 v := by
    intro x v
    rw [R.sourcePhysicalSolution_of_nonneg le_rfl,
      R.globalClassicalSolution_zero_velocityDilate_source D hs x v, hu, add_zero]
  have hmem :=
    IndepMV.Limit.SourceConstruction.memPhysicalHkEll_stationarySchwartz
      R K L hq hsstar hlam0 hfin hLM hbudget
  have hstationary (T : ℝ) := IndepMV.isPhysicalCompetitor_stationary f0 hf0real hmem (-W) T
  refine ⟨(fun _ _ v => f0 v), IndepMV.stationaryDensityCoeff f0,
    (fun _ _ _ => 0), (fun _ _ => 0), (fun _ _ _ _ => 0), (fun _ _ _ => 0),
    fun T _ => hstationary T, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x v
    rw [hu, add_zero]
  · intro T hT F rho E H hF0 t ht x v
    have hFR := R.eq_of_physicalCompetitor hm hq0 hM0 hlam0 hfin hf0real
      hCW hW hWconj hK hL
      (by simpa only [neg_neg] using H.toLimit (f0 := f0)) (fun y w => by
        rw [hF0, hu, add_zero, heq0]) t ht x v
    have hSR := R.eq_of_physicalCompetitor hm hq0 hM0 hlam0 hfin hf0real
      hCW hW hWconj hK hL
      (by simpa only [neg_neg] using (hstationary T).toLimit (f0 := f0))
      (fun y w => (heq0 y w).symm) t ht x v
    exact hFR.trans hSR.symm
  · exact contDiff_const
  · intro t ht alpha halpha x v
    simp [IndepMV.transportProfile]
  · intro alpha halpha x v
    simp
  · intro t ht alpha halpha
    exact ⟨aestronglyMeasurable_const, by simp⟩
  · intro alpha halpha
    exact ⟨aestronglyMeasurable_const, by simp⟩
  · intro t ht
    simp
  · intro t ht
    simp [IndepMV.fieldGevNormVec]
  · intro t ht
    simp [IndepMV.gevMixedNorm]

end
end LandauDamping.Limit
