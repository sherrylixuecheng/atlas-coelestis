import LandauDamping.Limit.EpsilonLimit.HkmClass.HorizonLicense

/-!
# Uniform flat RHS bound on the horizon

The existing flat product bound consumes separate polynomial envelopes, without tracing
the shortened class again. The equilibrium envelope is also explicit single-datum data.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ} {P : LDParameters d} {W : LatticeVec d → ℂ}
  {q0 T M C_W gamma : ℝ} {N : ℕ} {U U' : UnregProfileSolutionOn P W T}

/-- `d/2 < q₀ + γ_W`: the finiteness side condition of the **unweighted** (`N = 0`) mode sum, at
the estimates' data order. It is a theorem at every admissible `q₀`, since `q₀ > d ≥ d/2` and
`γ_W ≥ 1`. -/
theorem UnregClassOn.hside_zero (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    (d : ℝ) / 2 < q0 + gamma - ((0 : ℕ) : ℝ) := by
  have h1 : (d : ℝ) < q0 := CU.hq0.lt_of_dim
  have h2 : (1 : ℝ) ≤ gamma := CU.hgam
  have h3 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  push_cast
  linarith

/-- The nonnegativity of the mode-sum constant a class member supplies. -/
theorem UnregClassOn.fieldSumConst_nonneg' (CU : UnregClassOn P W q0 T M C_W gamma N U) :
    0 ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
  (fieldSumConst_pos CU.hq CU.hCW CU.hside_zero).le

/-- **The total `ℓ¹` lattice mass of a class member's bare field, uniformly on the horizon.**

`Limit.bareField_modeSums` per component, summed over the `d` components. This is the one factor of
the flat shear bound that depends on the *field* rather than on the datum, and it is bounded by
class data alone. -/
theorem UnregClassOn.tsum_shearRowMass_le (CU : UnregClassOn P W q0 T M C_W gamma N U)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W (U.a t 0) t) l)
      ≤ (d : ℝ) * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M) := by
  have hmode := fun (j : Fin d) => bareField_modeSums P CU.hq CU.hq0 CU.hCW CU.hgam W CU.hW
    (U.a t) (U.hvel t ht) (CU.hS3 t ht) (CU.hL2low t ht)
    (CU.hfin0 t ht) t j
  refine Limit.tsum_shearRowMass_le (fun j => (hmode j).1) fun j => ?_
  exact le_trans (hmode j).2.1
    (mul_le_mul_of_nonneg_left (CU.hbound0 t ht) CU.fieldSumConst_nonneg')

/-- **The difference field's total `ℓ¹` lattice mass**, by the triangle inequality on the two
members' masses — the field of a difference is the difference of the fields
(`Limit.bareFieldCoeff_sub_fun`), so nothing is re-estimated. -/
theorem UnregClassOn.tsum_shearRowMass_diff_le (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t) l)
      ≤ 2 * ((d : ℝ) * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M)) := by
  classical
  have hsub : bareFieldCoeff W ((U.a t - U'.a t) 0) t
      = bareFieldCoeff W (U.a t 0) t - bareFieldCoeff W (U'.a t 0) t :=
    bareFieldCoeff_sub_fun W (U.a t 0) (U'.a t 0) t
  have hSD : Summable (shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t)) :=
    summable_shearRowMass fun j => CU.summable_bareFieldCoeff_diff CU' t ht j
  have hSU : Summable (shearRowMass (bareFieldCoeff W (U.a t 0) t)) :=
    summable_shearRowMass fun j => CU.summable_bareFieldCoeff t ht j
  have hSU' : Summable (shearRowMass (bareFieldCoeff W (U'.a t 0) t)) :=
    summable_shearRowMass fun j => CU'.summable_bareFieldCoeff t ht j
  have hpt : ∀ l : LatticeVec d,
      shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t) l
        ≤ shearRowMass (bareFieldCoeff W (U.a t 0) t) l
          + shearRowMass (bareFieldCoeff W (U'.a t 0) t) l := by
    intro l
    rw [shearRowMass, shearRowMass, shearRowMass, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have : bareFieldCoeff W ((U.a t - U'.a t) 0) t l j
        = bareFieldCoeff W (U.a t 0) t l j - bareFieldCoeff W (U'.a t 0) t l j := by
      rw [hsub]; rfl
    rw [this]
    exact norm_sub_le _ _
  calc (∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t) l)
      ≤ ∑' l : LatticeVec d, (shearRowMass (bareFieldCoeff W (U.a t 0) t) l
          + shearRowMass (bareFieldCoeff W (U'.a t 0) t) l) :=
        Summable.tsum_le_tsum hpt hSD (hSU.add hSU')
    _ = (∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W (U.a t 0) t) l)
          + ∑' l : LatticeVec d, shearRowMass (bareFieldCoeff W (U'.a t 0) t) l :=
        Summable.tsum_add hSU hSU'
    _ ≤ 2 * ((d : ℝ) * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M)) := by
        have h1 := CU.tsum_shearRowMass_le ht
        have h2 := CU'.tsum_shearRowMass_le ht
        linarith

/-- Uniform flat RHS bound from class size and single-solution envelopes; no further moment loss. -/
theorem exists_flat_bound_unregOnDiffRhs
    (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') (hT0 : 0 ≤ T)
    {Sc Fc : ℝ} (hSc0 : 0 ≤ Sc) (hFc0 : 0 ≤ Fc)
    (hU : HasPolynomialEnvelopeOn U.a T (uniqSigma q0 d) Sc (Nat.floor P.m))
    (hU' : HasPolynomialEnvelopeOn U'.a T (uniqSigma q0 d) Sc (Nat.floor P.m))
    (hf0env : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k eta,
      mixedBracket k eta ^ (q0 + 1) * ‖U.f0 alpha k eta‖ ≤ Fc) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k eta,
        ‖unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha k eta‖ ≤ B := by
  classical
  have hM0 : (0 : ℝ) ≤ M := CU.M_nonneg hT0
  have hq00 : (0 : ℝ) ≤ q0 := CU.hq0.pos.le
  have hsig1 : (1 : ℝ) ≤ uniqSigma q0 d := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    rw [uniqSigma]; linarith
  set mm : ℝ := (Nat.floor P.m : ℝ) with hmmdef
  have hmm0 : (0 : ℝ) ≤ mm := Nat.cast_nonneg _
  set Am : ℝ := (d : ℝ) * (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M) with hAmdef
  have hAm0 : (0 : ℝ) ≤ Am := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hf : (0 : ℝ) ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
      CU.fieldSumConst_nonneg'
    rw [hAmdef]
    exact mul_nonneg hd (mul_nonneg hf hM0)
  have hD : HasPolynomialEnvelopeOn (fun t => U.a t - U'.a t) T
      (uniqSigma q0 d) (2 * Sc) (Nat.floor P.m) := by
    simpa only [two_mul] using hU.sub hU'

  refine ⟨2 * Am * ((1 + mm) * Fc + 2 * ((1 + T + mm) * Sc)), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ (1 + mm) * Fc := mul_nonneg (by linarith) hFc0
    have h2 : (0 : ℝ) ≤ (1 + T + mm) * Sc := mul_nonneg (by linarith) hSc0
    nlinarith
  intro t ht alpha halpha k eta
  obtain ⟨ht0, htT⟩ := ht
  have htmem : t ∈ Set.Icc (0 : ℝ) T := ⟨ht0, htT⟩
  have habst : |t| = t := abs_of_nonneg ht0
  have hsubj : ∀ j : Fin d,
      alpha - Pi.single j 1 ∈ multiIndexLeDeg d (Nat.floor P.m) :=
    fun j => mem_multiIndexLeDeg_sub_single halpha j
  have halphaj : ∀ j : Fin d, (alpha j : ℝ) ≤ mm := by
    intro j
    have h1 : alpha j ≤ ∑ i, alpha i :=
      Finset.single_le_sum (f := fun i => alpha i) (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : (∑ i, alpha i) ≤ Nat.floor P.m := mem_multiIndexLeDeg.mp halpha
    rw [hmmdef]
    exact_mod_cast le_trans h1 h2
  -- the equilibrium slot
  have hgrad : ∀ (j : Fin d) (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      ‖gradVCoeff U.f0 alpha j k' eta'‖ ≤ (1 + mm) * Fc := by
    intro j k' eta'
    exact norm_gradVCoeff_le_of_envelope (mm := Nat.floor P.m) hFc0 (halphaj j)
      (fun k'' eta'' => bracket_mul_norm_le_of_envelope (by linarith)
        (fun a b => hf0env alpha halpha a b) k'' eta'')
      (fun k'' eta'' => norm_le_of_envelope (by linarith)
        (fun a b => hf0env _ (hsubj j) a b) k'' eta'') k' eta'
  -- the two streaming slots
  have hmomU : ∀ (j : Fin d) (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      ‖dtMoment t (U.a t) alpha j k' eta'‖ ≤ (1 + T + mm) * Sc := by
    intro j k' eta'
    have hbase := norm_dtMoment_le_of_envelope (t := t) (c := U.a t) (mm := Nat.floor P.m)
      (alpha := alpha) (j := j) hSc0 (halphaj j)
      (fun k'' eta'' => bracket_mul_norm_le_of_envelope hsig1
        (fun a b => hU t htmem alpha halpha a b)
        k'' eta'')
      (fun k'' eta'' => norm_le_of_envelope (by linarith)
        (fun a b =>
          hU t htmem _ (hsubj j) a b)
        k'' eta'') k' eta'
    refine hbase.trans ?_
    rw [habst]
    exact mul_le_mul_of_nonneg_right (by linarith) hSc0
  have hmomD : ∀ (j : Fin d) (k' : LatticeVec d) (eta' : EuclideanSpace ℝ (Fin d)),
      ‖dtMoment t (U.a t - U'.a t) alpha j k' eta'‖ ≤ (1 + T + mm) * (2 * Sc) := by
    intro j k' eta'
    have hbase := norm_dtMoment_le_of_envelope (t := t) (c := U.a t - U'.a t)
      (mm := Nat.floor P.m) (alpha := alpha) (j := j) (by linarith) (halphaj j)
      (fun k'' eta'' => bracket_mul_norm_le_of_envelope hsig1
        (fun a b => hD t htmem alpha halpha a b) k'' eta'')
      (fun k'' eta'' => norm_le_of_envelope (by linarith)
        (fun a b => hD t htmem _ (hsubj j) a b) k'' eta'') k' eta'
    refine hbase.trans ?_
    rw [habst]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  -- the three shears
  have hED : Summable (shearRowMass (bareFieldCoeff W ((U.a t - U'.a t) 0) t)) :=
    summable_shearRowMass fun j => CU.summable_bareFieldCoeff_diff CU' t htmem j
  have hEU' : Summable (shearRowMass (bareFieldCoeff W (U'.a t 0) t)) :=
    summable_shearRowMass fun j => CU'.summable_bareFieldCoeff t htmem j
  have hmassD := CU.tsum_shearRowMass_diff_le CU' htmem
  have hmassU' := CU'.tsum_shearRowMass_le htmem
  have hT1 : ‖shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
        (gradVCoeff U.f0 alpha) k eta‖ ≤ 2 * Am * ((1 + mm) * Fc) := by
    refine le_trans (norm_shearDot_le_of_flat (mul_nonneg (by linarith) hFc0) hED hgrad k eta) ?_
    exact mul_le_mul_of_nonneg_right hmassD (mul_nonneg (by linarith) hFc0)
  have hT2 : ‖shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
        (dtMoment t (U.a t) alpha) k eta‖ ≤ 2 * Am * ((1 + T + mm) * Sc) := by
    refine le_trans (norm_shearDot_le_of_flat
      (mul_nonneg (by linarith) hSc0) hED hmomU k eta) ?_
    exact mul_le_mul_of_nonneg_right hmassD (mul_nonneg (by linarith) hSc0)
  have hT3 : ‖shearDot t (bareFieldCoeff W (U'.a t 0) t)
        (dtMoment t (U.a t - U'.a t) alpha) k eta‖ ≤ Am * ((1 + T + mm) * (2 * Sc)) := by
    refine le_trans (norm_shearDot_le_of_flat
      (mul_nonneg (by linarith) (by linarith)) hEU' hmomD k eta) ?_
    exact mul_le_mul_of_nonneg_right hmassU'
      (mul_nonneg (by linarith) (by linarith))
  have hsplit : unregDiffRhs W t (U.a t) (U'.a t) U.f0 alpha k eta
      = -(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 alpha) k eta)
        - shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) alpha) k eta
        - shearDot t (bareFieldCoeff W (U'.a t 0) t)
            (dtMoment t (U.a t - U'.a t) alpha) k eta := rfl
  rw [hsplit]
  have hn1 := norm_sub_le
    (-(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 alpha) k eta)
      - shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) alpha) k eta)
    (shearDot t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U.a t - U'.a t) alpha) k eta)
  have hn2 := norm_sub_le
    (-(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 alpha) k eta))
    (shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) alpha) k eta)
  have hneg : ‖-(shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
      (gradVCoeff U.f0 alpha) k eta)‖
      = ‖shearDot t (bareFieldCoeff W ((U.a t - U'.a t) 0) t)
          (gradVCoeff U.f0 alpha) k eta‖ := norm_neg _
  rw [hneg] at hn2
  nlinarith [hT1, hT2, hT3, hn1, hn2]

end
end Limit
end LandauDamping
