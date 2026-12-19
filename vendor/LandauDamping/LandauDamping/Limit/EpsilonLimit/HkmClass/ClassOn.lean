import LandauDamping.Limit.EpsilonLimit.HkmClass.PairCancel
import LandauDamping.Limit.EpsilonLimit.HkmClass.SolutionOnLimit

/-!
# Horizon-indexed uniqueness size data

The regularity fields are the existing `UnregClass` fields restricted to the closed horizon.
The equation belongs to `UnregProfileSolutionOn` and is asserted only in the interior. Every
advertised global class member restricts to this class; no competitor is excluded by the change.
Polynomial envelopes are a separate single-solution size predicate, not pair-level licenses.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-- The existing size and regularity class, restricted to its actual horizon. Coefficient time
continuity includes both endpoints and is obtained from the equation for every global member. -/
structure UnregClassOn (P : LDParameters d) (W : LatticeVec d → ℂ) (q0 T M C_W gamma : ℝ)
    (N : ℕ) (U : UnregProfileSolutionOn P W T) where
  hq : d < 2 * Nat.floor P.m
  hq0 : q0Admissible P q0
  hN : (N : ℝ) = q0 + 1
  hCW : 0 < C_W
  hgam : 1 ≤ gamma
  hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(1 + gamma))
  hWconj : ∀ k : LatticeVec d, W (-k) = (starRingEnd ℂ) (W k)
  hbconj : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (k : LatticeVec d)
      (eta : EuclideanSpace ℝ (Fin d)), U.a t 0 (-k) (-eta) = (starRingEnd ℂ) (U.a t 0 k eta)
  hareg : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
    ContDiff ℝ ((Nat.floor P.m + 2 : ℕ) : WithTop ℕ∞)
      (fun z : X d => U.a t 0 k (xToEuclidean z))
  hS3 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
    S3RegX (Nat.floor P.m) (fun z : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean z) : ℝ) : ℂ) * U.a t 0 k (xToEuclidean z))
  hS3mid : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
    S3RegX (Nat.floor P.m) (fun z : X d =>
      ((sobolevGevreyWeight (pmidOf q0 d) 0 0 k (xToEuclidean z) : ℝ) : ℂ)
        * U.a t 0 k (xToEuclidean z))
  hL2 : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ k : LatticeVec d,
    ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf (uniqSigma q0 d) d) 0 0 k xi * ‖U.a t alpha k xi‖) ^ 2)
  hfin : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevWeight (pmidOf (uniqSigma q0 d) d))
      (mixedCoeffUncurry (U.a t alpha)) ≠ ⊤
  hbound : ∀ t ∈ Set.Icc (0 : ℝ) T,
    xmidNorm P (uniqSigma q0 d) (fun alpha => mixedCoeffUncurry (U.a t alpha)) ≤ M
  hf0meas : ∀ alpha : Fin d → ℕ,
    AEStronglyMeasurable (mixedCoeffUncurry (U.f0 alpha)) (coeffMeasure d d)
  hf0fin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevWeight (pmidOf q0 d)) (mixedCoeffUncurry (U.f0 alpha)) ≠ ⊤
  hf0bound : xmidNorm P q0 (fun alpha => mixedCoeffUncurry (U.f0 alpha)) ≤ M
  hf0areg : ∀ k : LatticeVec d,
    ContDiff ℝ ((Nat.floor P.m + 2 : ℕ) : WithTop ℕ∞)
      (fun z : X d => U.f0 0 k (xToEuclidean z))
  hf0L2 : ∀ k : LatticeVec d, ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (sobolevGevreyWeight (pmidOf (q0 + 1) d) 0 0 k xi * ‖U.f0 alpha k xi‖) ^ 2)
  htime : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ (k : LatticeVec d)
    (eta : EuclideanSpace ℝ (Fin d)), ContinuousOn (fun t => U.a t alpha k eta) (Set.Icc 0 T)

/-- Every original global class member restricts to the horizon class. In particular, the
closed-horizon continuity field imposes no new condition on the advertised competitors. -/
def UnregClass.restrictOn {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T M C_W gamma : ℝ} {N : ℕ} {U : UnregProfileSolution P W}
    (CU : UnregClass P W q0 T M C_W gamma N U) :
    UnregClassOn P W q0 T M C_W gamma N (U.restrictOn T) where
  hq := CU.hq
  hq0 := CU.hq0
  hN := CU.hN
  hCW := CU.hCW
  hgam := CU.hgam
  hW := CU.hW
  hWconj := CU.hWconj
  hbconj := fun t _ => CU.hbconj t
  hareg := fun t _ => CU.hareg t
  hS3 := fun t _ => CU.hS3 t
  hS3mid := fun t _ => CU.hS3mid t
  hL2 := fun t _ => CU.hL2 t
  hfin := fun t _ => CU.hfin t
  hbound := CU.hbound
  hf0meas := CU.hf0meas
  hf0fin := CU.hf0fin
  hf0bound := CU.hf0bound
  hf0areg := CU.hf0areg
  hf0L2 := CU.hf0L2
  htime := fun alpha _ k eta t ht => (U.heqn t ht.1 alpha k eta).continuousAt.continuousWithinAt

/-- Restrict an existing horizon solution to a smaller closed horizon. -/
def UnregProfileSolutionOn.restrictHorizon {P : LDParameters d} {W : LatticeVec d → ℂ}
    {T T' : ℝ} (U : UnregProfileSolutionOn P W T) (_hT' : 0 ≤ T') (hTT' : T' ≤ T) :
    UnregProfileSolutionOn P W T' where
  a := U.a
  f0 := U.f0
  hf0vel := U.hf0vel
  hf0hom := U.hf0hom
  hvel := fun t ht => U.hvel t ⟨ht.1, ht.2.trans hTT'⟩
  hmeas := fun t ht => U.hmeas t ⟨ht.1, ht.2.trans hTT'⟩
  heqn := fun t ht => U.heqn t ⟨ht.1, ht.2.trans_le hTT'⟩

/-- Restrict a horizon solution to a smaller admissible moment range. The equation and all
coefficient values remain unchanged. -/
def UnregProfileSolutionOn.reduceMoments {P : LDParameters d} {W : LatticeVec d → ℂ} {T : ℝ}
    (U : UnregProfileSolutionOn P W T) (n : ℕ) (hn : (d : ℝ) / 2 < (n : ℝ))
    (hle : n ≤ Nat.floor P.m) : UnregProfileSolutionOn (momentOrderParameters P n hn) W T := by
  have hmem : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m),
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    intro alpha ha
    rw [floor_momentOrderParameters_m, mem_multiIndexLeDeg] at ha
    exact mem_multiIndexLeDeg.mpr (by omega)
  exact {
    a := U.a
    f0 := U.f0
    hf0vel := U.hf0vel
    hf0hom := U.hf0hom
    hvel := fun t ht alpha ha => U.hvel t ht alpha (hmem alpha ha)
    hmeas := fun t ht alpha ha => U.hmeas t ht alpha (hmem alpha ha)
    heqn := fun t ht alpha ha => U.heqn t ht alpha (hmem alpha ha) }

/-- Decreasing the S3 differentiation order only restricts its two integrability ranges and
decreases its finite differentiability requirement. -/
theorem s3RegX_mono_order {n m : ℕ} {g : X d → ℂ} (hg : S3RegX m g) (hnm : n ≤ m) :
    S3RegX n g := by
  refine ⟨contDiff_of_natLe hg.1 (by omega), ?_, ?_⟩
  · intro beta hb
    exact hg.2.1 beta (by omega)
  · intro beta hb
    exact hg.2.2 beta (by omega)

/-- The horizon class can be restricted to any smaller admissible moment range. This proves
preservation of the advertised class when uniqueness is tested only at the minimal trace order. -/
def UnregClassOn.reduceMoments {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T M C_W gamma : ℝ} {N : ℕ} {U : UnregProfileSolutionOn P W T}
    (CU : UnregClassOn P W q0 T M C_W gamma N U) (n : ℕ)
    (hn : (d : ℝ) / 2 < (n : ℝ)) (hle : n ≤ Nat.floor P.m) :
    UnregClassOn (momentOrderParameters P n hn) W q0 T M C_W gamma N
      (U.reduceMoments n hn hle) := by
  have hmem : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor (momentOrderParameters P n hn).m),
      alpha ∈ multiIndexLeDeg d (Nat.floor P.m) := by
    intro alpha ha
    rw [floor_momentOrderParameters_m, mem_multiIndexLeDeg] at ha
    exact mem_multiIndexLeDeg.mpr (by omega)
  refine {
    hq := ?_
    hq0 := (q0Admissible_momentOrderParameters P n hn q0).mpr CU.hq0
    hN := CU.hN
    hCW := CU.hCW
    hgam := CU.hgam
    hW := CU.hW
    hWconj := CU.hWconj
    hbconj := CU.hbconj
    hareg := ?_
    hS3 := ?_
    hS3mid := ?_
    hL2 := fun t ht k alpha ha => CU.hL2 t ht k alpha (hmem alpha ha)
    hfin := fun t ht alpha ha => CU.hfin t ht alpha (hmem alpha ha)
    hbound := fun t ht =>
      (xmidNorm_momentOrderParameters_le P n hn hle (uniqSigma q0 d)
        (fun alpha => mixedCoeffUncurry (U.a t alpha))).trans (CU.hbound t ht)
    hf0meas := CU.hf0meas
    hf0fin := fun alpha ha => CU.hf0fin alpha (hmem alpha ha)
    hf0bound := (xmidNorm_momentOrderParameters_le P n hn hle q0
      (fun alpha => mixedCoeffUncurry (U.f0 alpha))).trans CU.hf0bound
    hf0areg := ?_
    hf0L2 := fun k alpha ha => CU.hf0L2 k alpha (hmem alpha ha)
    htime := fun alpha ha => CU.htime alpha (hmem alpha ha) }
  · rw [floor_momentOrderParameters_m]
    have : (d : ℝ) < 2 * (n : ℝ) := by linarith
    exact_mod_cast this
  · intro t ht k
    simpa only [floor_momentOrderParameters_m, UnregProfileSolutionOn.reduceMoments] using
      (contDiff_of_natLe (CU.hareg t ht k) (show n + 2 ≤ Nat.floor P.m + 2 by omega))
  · intro t ht k
    simpa only [floor_momentOrderParameters_m, UnregProfileSolutionOn.reduceMoments] using s3RegX_mono_order (CU.hS3 t ht k) hle
  · intro t ht k
    simpa only [floor_momentOrderParameters_m, UnregProfileSolutionOn.reduceMoments] using s3RegX_mono_order (CU.hS3mid t ht k) hle
  · intro k
    simpa only [floor_momentOrderParameters_m, UnregProfileSolutionOn.reduceMoments] using
      (contDiff_of_natLe (CU.hf0areg k) (show n + 2 ≤ Nat.floor P.m + 2 by omega))

/-- A polynomial envelope through a chosen retained moment order, with one constant outside
the time, moment, mode and frequency quantifiers. It is only single-solution size data. -/
def HasPolynomialEnvelopeOn (a : ℝ → (Fin d → ℕ) → MixedCoeffField d d)
    (T sigma S : ℝ) (n : ℕ) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ alpha ∈ multiIndexLeDeg d n,
    ∀ (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)),
      mixedBracket k eta ^ sigma * ‖a t alpha k eta‖ ≤ S

/-- Enlarging the common envelope constant preserves a horizon envelope. -/
theorem HasPolynomialEnvelopeOn.mono {a : ℝ → (Fin d → ℕ) → MixedCoeffField d d}
    {T sigma S S' : ℝ} {n : ℕ} (h : HasPolynomialEnvelopeOn a T sigma S n)
    (hSS' : S ≤ S') : HasPolynomialEnvelopeOn a T sigma S' n := by
  intro t ht alpha halpha k eta
  exact (h t ht alpha halpha k eta).trans hSS'

/-- Enlarging the common class-size constant preserves every horizon-class field. -/
def UnregClassOn.monoSize {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T M M' C_W gamma : ℝ} {N : ℕ} {U : UnregProfileSolutionOn P W T}
    (CU : UnregClassOn P W q0 T M C_W gamma N U) (hMM' : M ≤ M') :
    UnregClassOn P W q0 T M' C_W gamma N U :=
  { CU with
    hbound := fun t ht => (CU.hbound t ht).trans hMM'
    hf0bound := CU.hf0bound.trans hMM' }

/-- The advertised global class supplies the enlarged polynomial envelope on every reduced
range `n+q<=floor P.m`. Hence reading that envelope directly does not restrict competitors.
Only membership conversion uses the trace; downstream comparison estimates need not repeat it. -/
theorem UnregClass.hasPolynomialEnvelopeOn {P : LDParameters d} {W : LatticeVec d → ℂ}
    {q0 T M C_W gamma : ℝ} {N : ℕ} {U : UnregProfileSolution P W}
    (CU : UnregClass P W q0 T M C_W gamma N U) {n q : ℕ} (hq : d < 2 * q)
    (hbudget : n + q ≤ Nat.floor P.m) :
    HasPolynomialEnvelopeOn U.a T (uniqSigma q0 d)
      (Csup d q 0 0 (uniqSigma q0 d) * M) n := by
  intro t ht alpha halpha k eta
  have hdeg := mem_multiIndexLeDeg.mp halpha
  exact CU.atOrder_uniqSigma.envBound_moment CU hq (by omega) ht k eta

end
end Limit
end LandauDamping
