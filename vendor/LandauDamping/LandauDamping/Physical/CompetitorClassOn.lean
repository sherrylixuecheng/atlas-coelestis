import LandauDamping.Physical.ClassFieldSize
import LandauDamping.Physical.CompetitorTimeField
import LandauDamping.Physical.CompetitorEquation
import LandauDamping.Physical.CompetitorConj
import LandauDamping.Physical.ClassNormHorizon
import LandauDamping.Limit.EpsilonLimit.HkmClass.SchwartzEquilibrium

/-!
# Blueprint item 19.32 — an arbitrary physical competitor **is** a horizon class member

This is item 19's headline: from `Limit.PhysicalCompetitor` — the source's own classical-solution
hypotheses, with no coefficient vocabulary in them — build a genuine
`Limit.UnregProfileSolutionOn` together with a `Limit.UnregClassOn` for it.

Every field is a landed Layer C/D item:

| field | source |
|---|---|
| `hvel` | item 19.29, `Limit.isVelocityMomentFamilyOn_physCompetitorFamily` |
| `hmeas` | item 19.17, `Limit.aestronglyMeasurable_physMomentCoeff` |
| `heqn` | item 19.30, `Limit.PhysicalCompetitor.hasDerivAt_physCompetitorFamily` |
| `hbconj` | item 19.18, `Limit.PhysicalCompetitor.physCompetitorFamily_conj` |
| `hareg` | item 19.19, `Limit.contDiff_physMomentCoeff_fibre` |
| `hS3`, `hS3mid` | item 19.20, `Limit.s3RegX_physCompetitorFamily` |
| `hL2`, `hfin` | items 19.21/19.22 |
| `hbound` | item 19.23, with `Limit.PhysicalCompetitor.exists_bound_physHkEllNorm_physProfile` |
| `htime` | `Limit.PhysicalCompetitor.continuousOn_physCompetitorFamily_time` |
| the `f0` fields | the equilibrium's own `Limit.AnalyticMomentDatum` |

## Three recorded departures from the blueprint's displayed signature

1. **The horizon is `T' < T`, not `T`.**  `Limit.UnregClassOn.htime` asks for coefficient
   continuity on the *closed* horizon, and nothing connects the competitor at `T` to its values
   before `T` — `cleanLD.tex` asserts `C¹` on the half-open `[t₁, t₂)`.  Concluding on `[0, T']`
   for every `T' < T`, hence on `[0, T)`, is exactly what the source states
   (`MATH-R10-competitor-htime-endpoints`).
2. **The equilibrium family is `analyticMomentFamilyOfSchwartz (velocityDilate f⁰)`, not
   `analyticMomentFamilyOfSchwartz f⁰`.**  That is the dilation `MATH-R10-competitor-coefficient-
   convention` pins, and it is what `Limit.PhysicalCompetitor.hasDerivAt_physCompetitorFamily`
   already carries.
3. **The coefficient family is `Limit.physCompetitorFamily`, not `Limit.physMomentCoeff`.**  They
   differ by the fixed scalar `ν_d·(−1)^{|α|}`; the family is what carries the naming equations
   and the equation, and the `ν_d` is what makes its Plancherel constant `1`.

Beyond those, the added binders `hnL`/`hnslack` (the `L`-floor budget that item 19.19 forces —
Finding M1 row 3), `hq0` (admissibility of `q₀ = d + 1` for `P`), and the equilibrium's
`AnalyticMomentDatum` are hypotheses the blueprint's display elides.  **None of them narrows the
class of competitors**: they constrain the parameters and the equilibrium, not `F`.

## Regime

Every `d`, `K`, `L`, `n`, `T`, `T' < T` with the stated floors.  No smallness, no Gevrey radius
on the competitor side.

## Fidelity

Item 19.32 of `_formalization/r10_physical_uniqueness.blueprint.md`; the three departures above
are recorded on the module page and in the register.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- **Blueprint item 19.32.**  An arbitrary physical competitor gives a horizon-indexed
unregularized profile solution together with a size class for it, at every horizon `T' < T`. -/
theorem exists_unregClassOn_of_physicalCompetitor {P : LDParameters d} {W : LatticeVec d → ℂ}
    {T T' C_W lam : ℝ} {K L n : ℕ} {n0 : ℂ}
    {g0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hn : (d : ℝ) / 2 < (n : ℝ))
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L)
    (hnL : n + 2 ≤ L) (hnslack : d < 2 * (L - (n + 2)))
    (hCW : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (hq0 : q0Admissible P ((d : ℝ) + 1))
    (hT0 : 0 ≤ T) (hT' : T' < T)
    (hlam : 0 < lam)
    (AD : AnalyticMomentDatum n lam (analyticMomentFamilyOfSchwartz (velocityDilate g0)))
    (hg0real : ∀ v : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (g0 v) = g0 v)
    (H : PhysicalCompetitor W T K L n0 g0 F) :
    ∃ (V : UnregProfileSolutionOn (momentOrderParameters P n hn) W T') (M : ℝ),
      0 ≤ M
        ∧ V.f0 = analyticMomentFamilyOfSchwartz (velocityDilate g0)
        ∧ V.a = (fun t => physCompetitorFamily (physProfile g0 F t))
        ∧ Nonempty (UnregClassOn (momentOrderParameters P n hn) W ((d : ℝ) + 1) T'
            M C_W 1 (d + 2) V) := by
  classical
  set fam : (Fin d → ℕ) → MixedCoeffField d d :=
    analyticMomentFamilyOfSchwartz (velocityDilate g0) with hfam
  set nD : ℕ := physClassFloorK d with hnD
  have hnDK : nD ≤ K := hKf
  have hLd : d < 2 * L := by
    have := hLf
    rw [physClassFloorL] at this
    omega
  have hT'T : Set.Icc (0 : ℝ) T' ⊆ Set.Icc (0 : ℝ) T := fun t ht => ⟨ht.1, ht.2.trans hT'.le⟩
  have hfloor : Nat.floor (momentOrderParameters P n hn).m = n := floor_momentOrderParameters_m ..
  -- the moment budget
  have hβL : ∀ β : Fin d → ℕ, (∑ i, β i) ≤ n → (∑ i, β i) ≤ L := by
    intro β hβ; omega
  have hβslack : ∀ β : Fin d → ℕ, (∑ i, β i) ≤ n → d < 2 * (L - ∑ i, β i) := by
    intro β hβ; omega
  -- the competitor's class data along the horizon
  have hclass : ∀ t ∈ Set.Icc (0 : ℝ) T',
      MemPhysHkEll K L (physProfile g0 F t) := fun t ht => H.memPhysHkEll_physProfile (hT'T ht)
  have hperP : ∀ (t : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      PeriodicX2pi fun z : X d => physProfile g0 F t z v :=
    fun t v => periodicX2pi_physProfile H.hper g0 t v
  -- the uniform class-norm bound on the horizon
  obtain ⟨Mn, hMn0, hMn⟩ := H.exists_bound_physHkEllNorm_physProfile hT0
  -- the size constants
  set Csz : ℝ := Real.sqrt (physFamilySizeConst d nD) with hCsz
  have hCsz0 : 0 ≤ Csz := Real.sqrt_nonneg _
  set Bcard : ℝ := ((multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m)).card : ℝ)
    with hBcard
  have hBcard0 : 0 ≤ Bcard := Nat.cast_nonneg _
  set Bcomp : ℝ := Bcard * (Csz * Mn) with hBcomp
  have hBcomp0 : 0 ≤ Bcomp := by rw [hBcomp]; positivity
  set Bf0 : ℝ := xmidNorm (momentOrderParameters P n hn) ((d : ℝ) + 1)
    (fun α => mixedCoeffUncurry (fam α)) with hBf0
  have hBf00 : 0 ≤ Bf0 := xmidNorm_nonneg _ _ _
  set M : ℝ := max Bcomp Bf0 with hM
  have hM0 : 0 ≤ M := le_trans hBcomp0 (le_max_left _ _)
  -- the weight orders
  have hsig : pmidOf (uniqSigma ((d : ℝ) + 1) d) d ≤ (nD : ℝ) := by
    rw [hnD, physClassFloorK_eq_pmid]
  have hsigq0 : pmidOf ((d : ℝ) + 1) d ≤ (nD : ℝ) := by
    rw [hnD, physClassFloorK_eq_pmid, pmidOf, pmidOf, uniqSigma]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  have hsigmid : pmidOf (pmidOf ((d : ℝ) + 1) d) d ≤ (nD : ℝ) := by
    rw [hnD, physClassFloorK_eq_pmid, pmidOf, pmidOf, pmidOf, uniqSigma]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  -- the solution itself
  refine ⟨{ a := fun t => physCompetitorFamily (physProfile g0 F t)
            f0 := fam
            hf0vel := AD.hvelFamily
            hf0hom := AD.hhom
            hvel := ?_
            hmeas := ?_
            heqn := ?_ }, M, hM0, rfl, rfl, ⟨?_⟩⟩
  · intro t ht
    simp only [hfloor]
    exact isVelocityMomentFamilyOn_physCompetitorFamily (hclass t ht) (by omega) (by omega)
  · intro t ht α hα
    simp only [hfloor] at hα
    have hαn : (∑ i, α i) ≤ n := mem_multiIndexLeDeg.mp hα
    have hbase := aestronglyMeasurable_physMomentCoeff (hβL α hαn) (hβslack α hαn)
      (hclass t ht)
    have hfun : mixedCoeffUncurry (physCompetitorFamily (physProfile g0 F t) α)
        = physFamilyScale d α • mixedCoeffUncurry (physMomentCoeff (physProfile g0 F t) α) :=
      mixedCoeffUncurry_physCompetitorFamily _ α
    rw [hfun]
    exact hbase.const_smul _
  · intro t ht α hα
    simp only [hfloor] at hα
    have hαn : (∑ i, α i) ≤ n := mem_multiIndexLeDeg.mp hα
    intro k eta
    exact H.hasDerivAt_physCompetitorFamily hK hKf hLf hCW.le hW (hβL α hαn) (hβslack α hαn)
      ⟨ht.1, lt_trans ht.2 hT'⟩ k eta
  · -- the class
    refine
      { hq := ?_
        hq0 := (q0Admissible_momentOrderParameters P n hn ((d : ℝ) + 1)).mpr hq0
        hN := ?_
        hCW := hCW
        hgam := le_rfl
        hW := ?_
        hWconj := hWconj
        hbconj := ?_
        hareg := ?_
        hS3 := ?_
        hS3mid := ?_
        hL2 := ?_
        hfin := ?_
        hbound := ?_
        hf0meas := ?_
        hf0fin := ?_
        hf0bound := ?_
        hf0areg := ?_
        hf0L2 := ?_
        htime := ?_ }
    · simp only [hfloor]
      have hdn : (d : ℝ) < 2 * (n : ℝ) := by linarith
      exact_mod_cast hdn
    · push_cast
      ring
    · intro k hk
      have h := hW k hk
      have hcast : -(1 + (1 : ℝ)) = -(2 : ℝ) := by ring
      rw [hcast]
      exact h
    · intro t _ k eta
      exact H.physCompetitorFamily_conj hg0real t k eta
    · intro t ht k
      simp only [hfloor]
      have hbase := contDiff_physMomentCoeff_fibre (N := n + 2) (by omega) (by omega)
        (hclass t ht) k
      have hfun : (fun z : X d => physCompetitorFamily (physProfile g0 F t) 0 k (xToEuclidean z))
          = fun z : X d => physFamilyScale d (0 : Fin d → ℕ)
              * physMomentCoeff (physProfile g0 F t) 0 k (xToEuclidean z) := by
        funext z
        rw [physCompetitorFamily, physFamilyScale]
      rw [hfun]
      exact contDiff_const.mul hbase
    · intro t ht k
      simp only [hfloor]
      have hareg : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞)
          (fun ζ : X d => physCompetitorFamily (physProfile g0 F t) 0 k (xToEuclidean ζ)) := by
        have hbase := contDiff_physMomentCoeff_fibre (N := n + 2) (by omega) (by omega)
          (hclass t ht) k
        have hfun : (fun z : X d =>
              physCompetitorFamily (physProfile g0 F t) 0 k (xToEuclidean z))
            = fun z : X d => physFamilyScale d (0 : Fin d → ℕ)
                * physMomentCoeff (physProfile g0 F t) 0 k (xToEuclidean z) := by
          funext z
          rw [physCompetitorFamily, physFamilyScale]
        rw [hfun]
        exact contDiff_const.mul hbase
      have hmain := s3RegX_physCompetitorFamily (K := K) (L := L) (n := nD) (q := n)
        (σ := pmidOf ((d : ℝ) + 1) d) hnDK hsigq0 (hclass t ht) (hperP t) (by omega) (by omega)
        k hareg (fun β hβ => hβL β (mem_multiIndexLeDeg.mp hβ))
        (fun β hβ => hβslack β (mem_multiIndexLeDeg.mp hβ))
      rwa [pmidOf_sub_succ] at hmain
    · intro t ht k
      simp only [hfloor]
      have hareg : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞)
          (fun ζ : X d => physCompetitorFamily (physProfile g0 F t) 0 k (xToEuclidean ζ)) := by
        have hbase := contDiff_physMomentCoeff_fibre (N := n + 2) (by omega) (by omega)
          (hclass t ht) k
        have hfun : (fun z : X d =>
              physCompetitorFamily (physProfile g0 F t) 0 k (xToEuclidean z))
            = fun z : X d => physFamilyScale d (0 : Fin d → ℕ)
                * physMomentCoeff (physProfile g0 F t) 0 k (xToEuclidean z) := by
          funext z
          rw [physCompetitorFamily, physFamilyScale]
        rw [hfun]
        exact contDiff_const.mul hbase
      have hmain := s3RegX_physCompetitorFamily (K := K) (L := L) (n := nD) (q := n)
        (σ := pmidOf (pmidOf ((d : ℝ) + 1) d) d) hnDK hsigmid (hclass t ht) (hperP t)
        (by omega) (by omega)
        k hareg (fun β hβ => hβL β (mem_multiIndexLeDeg.mp hβ))
        (fun β hβ => hβslack β (mem_multiIndexLeDeg.mp hβ))
      rwa [pmidOf_sub_succ] at hmain
    · intro t ht k α hα
      simp only [hfloor] at hα
      have hαn : (∑ i, α i) ≤ n := mem_multiIndexLeDeg.mp hα
      exact integrable_sq_weighted_physCompetitorFamily hnDK hsig (hclass t ht) (hperP t)
        (hβL α hαn) (hβslack α hαn) k
    · intro t ht α hα
      simp only [hfloor] at hα
      have hαn : (∑ i, α i) ≤ n := mem_multiIndexLeDeg.mp hα
      exact weightedCoeffSq_physCompetitorFamily_ne_top hnDK hsig (hclass t ht) (hperP t)
        (hβL α hαn) (hβslack α hαn)
    · intro t ht
      refine le_trans ?_ (le_max_left Bcomp Bf0)
      have hmain := xmidNorm_physCompetitorFamily_le (K := K) (L := L) (n := nD)
        hnDK (momentOrderParameters P n hn) (q0 := uniqSigma ((d : ℝ) + 1) d) hsig
        (hclass t ht) (hperP t)
        (fun β hβ => hβL β (by simp only [hfloor] at hβ; exact mem_multiIndexLeDeg.mp hβ))
        (fun β hβ => hβslack β (by simp only [hfloor] at hβ; exact mem_multiIndexLeDeg.mp hβ))
      refine hmain.trans ?_
      rw [hBcomp, hBcard]
      refine mul_le_mul_of_nonneg_left ?_ hBcard0
      exact mul_le_mul_of_nonneg_left (hMn t (hT'T ht)) hCsz0
    · intro α
      have hslice : ∀ k : LatticeVec d,
          AEStronglyMeasurable (fam α k) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
        intro k
        by_cases hk : k = 0
        · subst hk
          exact (AD.continuousMoment α).aestronglyMeasurable
        · have hz : fam α k = fun _ => (0 : ℂ) := funext fun η => AD.hhom α k hk η
          rw [hz]
          exact aestronglyMeasurable_const
      exact CylinderFourier.aestronglyMeasurable_coeffMeasure_of_forall_slice hslice
    · intro α hα
      simp only [hfloor] at hα
      exact AD.weightedCoeffSq_polynomial_ne_top hlam (pmidOf_nonneg hq0.pos.le)
        (by rw [mem_multiIndexLeDeg] at hα ⊢; omega)
    · exact le_max_right Bcomp Bf0
    · intro k
      simp only [hfloor]
      exact AD.contDiff_f0_zero_fibre_of_nat (n + 2) k
    · intro k α hα
      simp only [hfloor] at hα
      exact AD.integrable_polynomial_fibre_sq hlam (pmidOf_nonneg (by linarith [hq0.pos.le]))
        (by rw [mem_multiIndexLeDeg] at hα ⊢; omega) k
    · intro α hα k eta
      simp only [hfloor] at hα
      have hαn : (∑ i, α i) ≤ n := mem_multiIndexLeDeg.mp hα
      exact H.continuousOn_physCompetitorFamily_time hK hKf hLf hCW.le hW hT0 hT'
        (hβL α hαn) (hβslack α hαn) k eta

end

end Limit

end LandauDamping
