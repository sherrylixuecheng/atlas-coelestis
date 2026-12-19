import LandauDamping.Book.PublicAssembly.UniquenessOn
import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentEquationSchwartz
import LandauDamping.Physical.CompetitorClassOn
import LandauDamping.Physical.CompetitorInitialData
import LandauDamping.Physical.CompetitorInversion
import LandauDamping.Physical.PeriodicDetermination

/-!
# Item 20.4 — a physical competitor equals the `ε`-limit's classical solution

This is the internal face of the physical uniqueness clause: **any** classical solution of the
literal Vlasov equation in the physical class `H^K_L`, on a horizon strictly larger than the
comparison horizon, that agrees with the constructed solution at time zero, agrees with it at
every point of the comparison horizon.

    ∀ t ∈ [0,T], ∀ x v,  F(t,x,v) = D.classicalSolution(t,x,v) .

`Limit.EpsilonLimitEquationSetup` appears in the statement, so this theorem is internal;
the public face is item 20.5, which eliminates `D` by an existential.

## The chain

1. **Item 19.32** turns the competitor into a horizon class member `V` at the horizon `T < T₁`.
2. **Item 20.3** turns `F(0) = D.classicalSolution(0)` into the coefficient identity at time zero.
3. **Item 20.2** (`Limit.EpsilonLimitEquationSetup.unique_against_unregClassOn_reduced`) then
   gives `coeffMeasure`-a.e. equality of the retained moment coefficients at every `t ∈ [0,T]`.
4. **Item 19.11** (`Limit.profileReconstruction_congr_of_ae`) turns the a.e. coefficient equality
   into an *everywhere* equality of the two reconstructions, both fibres being continuous.
5. **Item 19.9** (`Limit.ae_profileReconstruction_physCoeff_of_floors`) identifies the
   competitor's own reconstruction with its profile — at almost every position.
6. **The null set of positions is recovered by continuity**
   (`Limit.eq_of_ae_boxMeasure_of_continuous_of_periodic`): both sides are continuous and
   `2π`-periodic in the position, the constructed one by
   `Limit.continuous_profileReconstruction_position` and the competitor's by its own smoothness.
7. Undoing the shear at `z = x − t·v` and cancelling the equilibrium summand — which carries
   exactly the `ν_d` that `Limit.EpsilonLimitEquationSetup.classicalSolution`'s `ν_d⁻¹` undoes —
   leaves `F = D.classicalSolution`.

## The two horizons

The competitor lives on `[0, T₁)` and the conclusion is on `[0, T]` with `T < T₁`.  That is
`MATH-R10-competitor-htime-endpoints`'s resolution, and it is the source's own interval:
`cleanLD.tex` states the classical-solution property on a half-open `[t₁, t₂)`, and `[0,T]` for
every `T < T₁` exhausts `[0, T₁)`.

## Interval and regime

`t ∈ Set.Icc 0 T` with `0 ≤ T < T₁`; the class floors `physClassFloorK d ≤ K`,
`physClassFloorL d ≤ L`; the moment budget `d/2 < n_q`, `d < 2n_q`, `2n_q ≤ n`,
`n_q + 2 + n_q ≤ ⌊P.m⌋`, and item 19.19's `L`-floor budget `n + 2 ≤ L`, `d < 2(L − (n+2))`.
No smallness and no Gevrey radius on the competitor side.

## Fidelity

Blueprint item 20.4.  Inherits item 19.32's recorded divergences and
`MATH-P15a-uniqueness-assembly`'s open residuals through item 20.2.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- **Item 20.4 — the competitor is the constructed solution.**

Regime: as the module docstring.  The statement mentions `Limit.EpsilonLimitEquationSetup`, so it
is internal; item 20.5 is the public face. -/
theorem EpsilonLimitEquationSetup.classicalSolution_eq_of_physicalCompetitor
    {P : LDParameters d} (D : EpsilonLimitEquationSetup P)
    {W : LatticeVec d → ℂ} {T T1 C_W lam : ℝ} {K L n nq : ℕ} {n0 : ℂ}
    {g0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hnq : (d : ℝ) / 2 < (nq : ℝ)) (hqnat : d < 2 * nq)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hnsum : nq + nq ≤ n)
    (hbudget : nq + 2 + nq ≤ Nat.floor P.m)
    (hK2 : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L)
    (hnL : n + 2 ≤ L) (hnslack : d < 2 * (L - (n + 2)))
    (hCW : 0 < C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k))
    (hq0 : q0Admissible P ((d : ℝ) + 1))
    (hT0 : 0 ≤ T) (hTlt : T < T1) (hlam : 0 < lam)
    (AD : AnalyticMomentDatum n lam (analyticMomentFamilyOfSchwartz (velocityDilate g0)))
    (hg0real : ∀ v : EuclideanSpace ℝ (Fin d), (starRingEnd ℂ) (g0 v) = g0 v)
    (H : PhysicalCompetitor W T1 K L n0 g0 F)
    (hDW : D.toEpsilonLimitSetup.W = W) (hDT : D.toEpsilonLimitSetup.T = T)
    (hDf0 : D.toEpsilonLimitSetup.f0 = analyticMomentFamilyOfSchwartz (velocityDilate g0))
    (hconj : ∀ eps : ℝ, 0 < eps → ∀ (t : ℝ) (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)),
      (D.toEpsilonLimitSetup.S eps).a t 0 (-k) (-eta) =
        (starRingEnd ℂ) ((D.toEpsilonLimitSetup.S eps).a t 0 k eta))
    {Cf0 : ℝ}
    (hf0bd : ∀ gam : Fin d → ℕ, (∑ x, gam x) ≤ nq + 1 →
      ∀ zeta : EuclideanSpace ℝ (Fin d), ‖D.toEpsilonLimitSetup.f0 gam 0 zeta‖ ≤ Cf0)
    (hf0line : ∀ gam : Fin d → ℕ, (∑ x, gam x) < nq + 1 → ∀ (i : Fin d)
      (mm : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) (tau : ℝ),
      HasDerivAt (fun r : ℝ => D.toEpsilonLimitSetup.f0 gam mm
          (xi + r • EuclideanSpace.single i (1 : ℝ)))
        (Complex.I * D.toEpsilonLimitSetup.f0 (gam + Pi.single i 1) mm
          (xi + tau • EuclideanSpace.single i (1 : ℝ))) tau)
    (hF0 : ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)), F 0 x v = D.classicalSolution 0 x v) :
    ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
      F t x v = D.classicalSolution t x v := by
  classical
  have hT10 : (0 : ℝ) ≤ T1 := le_trans hT0 hTlt.le
  have hnu : (fourierModeNormalization d : ℂ) ≠ 0 := fourierModeNormalization_ne_zero_complex d
  have ht0D : (0 : ℝ) ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := by
    rw [hDT]; exact ⟨le_rfl, hT0⟩
  -- (1) item 19.32
  obtain ⟨V, M, hM0, hVf0, hVa, hCVne⟩ :=
    exists_unregClassOn_of_physicalCompetitor (P := P) (W := W) (T := T1) (T' := T)
      (C_W := C_W) (lam := lam) (K := K) (L := L) (n := n) (n0 := n0) (g0 := g0) (F := F)
      hn hK2 hKf hLf hnL hnslack hCW hW hWconj hq0 hT10 hTlt hlam AD hg0real H
  obtain ⟨CV⟩ := hCVne
  have hDVf0 : D.toEpsilonLimitSetup.f0 = V.f0 := by rw [hDf0, hVf0]
  -- (2) the two velocity-moment naming identities at the conclusion range
  obtain ⟨U, hUa, hUf0⟩ := D.unregProfileSolutionOn_limit_of_schwartz (q := nq) (n := nq)
    hqnat hnq (by omega) (velocityDilate g0) hDf0
  have hvelD : IsVelocityMomentFamilyOn (multiIndexLeDeg d nq)
      (fun alpha => D.toEpsilonLimitSetup.limitMomentRep alpha 0) := by
    have h := U.hvel 0 ht0D
    rw [floor_momentOrderParameters_m, hUa] at h
    exact h
  have hvelV : IsVelocityMomentFamilyOn (multiIndexLeDeg d nq)
      (physCompetitorFamily (physProfile g0 F 0)) := by
    have h := V.hvel 0 ⟨le_rfl, hT0⟩
    rw [floor_momentOrderParameters_m, hVa] at h
    intro alpha halpha k
    refine h alpha ?_ k
    rw [mem_multiIndexLeDeg] at halpha ⊢
    omega
  -- (3) item 20.3
  have h0 : ∀ alpha ∈ multiIndexLeDeg d nq,
      D.toEpsilonLimitSetup.limitMomentRep alpha 0 = V.a 0 alpha := by
    have h := H.initial_coefficients_eq_of_physical_eq D (n := nq) (q := nq) hKf hLf hT10
      ht0D.2 hDf0 hF0 hqnat (by omega) hvelD hvelV
    intro alpha halpha
    rw [hVa]
    exact h alpha halpha
  -- (4) item 20.2
  have huniq := D.unique_against_unregClassOn_reduced (n := nq) (q := nq) (Q := n)
    hnq hn V CV hDW hDT hDVf0 hqnat (by omega) hbudget hT0 hconj hf0bd hf0line h0
  -- the pointwise conclusion
  intro t ht x v
  have htIccD : t ∈ Set.Icc (0 : ℝ) D.toEpsilonLimitSetup.T := by rw [hDT]; exact ht
  have htIcc1 : t ∈ Set.Icc (0 : ℝ) T1 := ⟨ht.1, le_trans ht.2 hTlt.le⟩
  have halpha0 : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d nq := by
    rw [mem_multiIndexLeDeg]; simp
  have hae := huniq t ht 0 halpha0
  rw [D.toEpsilonLimitSetup.limitMomentRep_zero hqnat (by omega) htIccD, hVa] at hae
  -- the two coefficient fields have continuous fibres
  have hgev := D.toEpsilonLimitSetup.hasMixedGevreyDecay_limitCoeffRep htIccD
  have hclasst : MemPhysHkEll K L (physProfile g0 F t) := H.memPhysHkEll_physProfile htIcc1
  have hpert : ∀ w : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun z : X d => physProfile g0 F t z w := H.periodicX2pi_physProfile t
  have hmon : ∀ w : EuclideanSpace ℝ (Fin d),
      CylinderFourier.velMonomial (0 : Fin d → ℕ) w = 1 := by
    intro w
    rw [CylinderFourier.velMonomial]
    exact Finset.prod_eq_one fun i _ => by simp
  have hLnat : 2 * d + 4 ≤ L := by rwa [physClassFloorL] at hLf
  have hL2 : d < 2 * L := by omega
  have hjointInt : Integrable
      (fun p : X d × EuclideanSpace ℝ (Fin d) => physProfile g0 F t p.1 p.2)
      (physProdMeasure d) := by
    have h := integrable_physMoment_of_memPhysHkEll (β := (0 : Fin d → ℕ))
      (by simp) (by simpa using hL2) hclasst
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    rw [physMoment_apply, hmon p.2, one_mul]
  have hcont2 : ∀ k : LatticeVec d,
      Continuous (physCompetitorFamily (physProfile g0 F t) 0 k) := by
    intro k
    have hfun : physCompetitorFamily (physProfile g0 F t) 0 k
        = fun eta : EuclideanSpace ℝ (Fin d) =>
            ((fourierModeNormalization d : ℝ) : ℂ) * physCoeff (physProfile g0 F t) k eta := by
      rw [physCompetitorFamily_zero]
    rw [hfun]
    exact continuous_const.mul (continuous_physCoeff_of_integrable hjointInt k)
  -- (5) item 19.11 — everywhere equality of the two reconstructions
  have hrec : ∀ (z : X d) (w : EuclideanSpace ℝ (Fin d)),
      profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep t) z w
        = profileReconstruction (physCompetitorFamily (physProfile g0 F t) 0) z w := fun z w =>
    profileReconstruction_congr_of_ae hgev.fiber_cont hcont2 hae z w
  -- (6) item 19.9 at almost every position, then continuity
  have hinv := ae_profileReconstruction_physCoeff_of_floors hKf hLf hpert hclasst
  have hae2 : ∀ᵐ z ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      (fun z : X d => profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep t) z v) z
        = (fun z : X d =>
            ((fourierModeNormalization d : ℝ) : ℂ) * physProfile g0 F t z v) z := by
    filter_upwards [hinv] with z hz
    have hscal : profileReconstruction (physCompetitorFamily (physProfile g0 F t) 0) z v
        = ((fourierModeNormalization d : ℝ) : ℂ)
            * profileReconstruction (physCoeff (physProfile g0 F t)) z v := by
      rw [physCompetitorFamily_zero]
      exact profileReconstruction_const_mul _ _ z v
    rw [hrec z v, hscal, hz v]
  have hcontPhi : Continuous
      fun z : X d => profileReconstruction (D.toEpsilonLimitSetup.limitCoeffRep t) z v :=
    continuous_profileReconstruction_position hgev v
  have hcontPsi : Continuous
      fun z : X d => ((fourierModeNormalization d : ℝ) : ℂ) * physProfile g0 F t z v := by
    refine continuous_const.mul ?_
    exact (hclasst.contDiff.comp (contDiff_id.prodMk contDiff_const)).continuous
  have hall := eq_of_ae_boxMeasure_of_continuous_of_periodic hcontPhi hcontPsi
    (periodicX2pi_profileReconstruction _ v)
    (fun m z => by
      have hp : physProfile g0 F t (z + twoPiShift m) v = physProfile g0 F t z v := hpert v m z
      show ((fourierModeNormalization d : ℝ) : ℂ) * physProfile g0 F t (z + twoPiShift m) v
          = ((fourierModeNormalization d : ℝ) : ℂ) * physProfile g0 F t z v
      rw [hp]) hae2 (x - t • euclideanToX v)
  -- (7) undo the shear and cancel the equilibrium summand
  have hequil : profileReconstruction (D.toEpsilonLimitSetup.f0 0) (0 : X d) v
      = ((fourierModeNormalization d : ℝ) : ℂ) * g0 v := by
    rw [hDf0]
    exact profileReconstruction_velocityDilate g0 (0 : X d) v
  have hshear : physProfile g0 F t (x - t • euclideanToX v) v = F t x v - g0 v := by
    rw [physProfile_def, sub_add_cancel]
  rw [EpsilonLimitEquationSetup.classicalSolution, hequil, hall, hshear, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hnu, one_mul, ← mul_assoc, inv_mul_cancel₀ hnu, one_mul]
  ring

end

end Limit

end LandauDamping
