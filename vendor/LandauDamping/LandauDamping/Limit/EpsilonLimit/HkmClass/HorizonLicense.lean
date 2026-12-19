import LandauDamping.Limit.EpsilonLimit.HkmClass.ClassOnData
import LandauDamping.Limit.EpsilonLimit.HkmClass.FlatEnvelope

/-!
# Horizon pair licenses from single-solution envelopes

The existing eleven fields are horizon-indexed. Their construction consumes separate
single-solution polynomial envelopes at the retained range, with no second Sobolev trace.
Those envelopes are derived for original competitors and the limit separately.
Source implementation; Lean validation deferred.
-/

namespace LandauDamping
namespace Limit
open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}

/-- The existing pair-license fields on the horizon carrier. -/
structure UnregDiffLicenseOn (P : LDParameters d) (W : LatticeVec d → ℂ) (q0 T : ℝ)
    (U U' : UnregProfileSolutionOn P W T) where
  /-- `Ê[â_0]·(∇_v f̂⁰)_α` — `unreg_diff_hasDerivAt`'s `r₁`. -/
  hgradU : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U.a t 0) t) (gradVCoeff U.f0 α)
  /-- `Ê[â'_0]·(∇_v f̂⁰)_α` — `unreg_diff_hasDerivAt`'s `r₂`. -/
  hgradU' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t) (gradVCoeff U.f0 α)
  /-- `Ê[â_0 − â'_0]·(∇_v f̂⁰)_α` — the difference field, group (i) of the estimate. -/
  hgradDiff : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (gradVCoeff U.f0 α)
  /-- `Ê[â_0]·(𝒟ₜâ)_α` — `unreg_diff_hasDerivAt`'s `q₁`. -/
  hmomUU : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U.a t 0) t) (dtMoment t (U.a t) α)
  /-- `Ê[â'_0]·(𝒟ₜâ)_α` — `unreg_diff_hasDerivAt`'s `q₂`. -/
  hmomU'U : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U.a t) α)
  /-- `Ê[â'_0]·(𝒟ₜâ')_α` — `unreg_diff_hasDerivAt`'s `q₃`. -/
  hmomU'U' : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U'.a t) α)
  /-- `Ê[â_0 − â'_0]·(𝒟ₜâ)_α` — group (ii) of the estimate. -/
  hmomDiff : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W ((U.a t - U'.a t) 0) t) (dtMoment t (U.a t) α)
  /-- `Ê[â'_0]·(𝒟ₜ(â − â'))_α` — the term the moment split acts on. -/
  hmomTail : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t) (dtMoment t (U.a t - U'.a t) α)
  /-- `Ê[â'_0]·𝒟ₜ(â_α − â'_α)` — group (iii), the top-order transport shear. -/
  hmomTop : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t)
      (dtMul t ((U.a t - U'.a t) α))
  /-- `Ê[â'_0]·(α_j(â_{α−e_j} − â'_{α−e_j}))_j` — group (iv), the lower-moment remainder. -/
  hmomLow : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    ShearSummable t (bareFieldCoeff W (U'.a t 0) t)
      (fun (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) =>
        ((α j : ℕ) : ℂ) * (U.a t - U'.a t) (α - Pi.single j 1) k η)
  /-- `eq:P15a-exact-cancel`'s eight licences, at the difference field and the difference datum. -/
  hcancel : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
    CancelLicense q0 t (bareFieldCoeff W (U'.a t 0) t) (U.a t α - U'.a t α)

variable {P : LDParameters d} {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ}
  {N : ℕ} {U U' : UnregProfileSolutionOn P W T}

/-- The horizon class supplies the field's summable lattice mass. -/
theorem UnregClassOn.summable_bareFieldCoeff (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin d) :
    Summable fun l : LatticeVec d => ‖bareFieldCoeff W (U.a t 0) t l j‖ :=
  (bareField_modeSums P CU.hq CU.hq0 CU.hCW CU.hgam W CU.hW (U.a t)
    (U.hvel t ht) (CU.hS3 t ht) (CU.hL2low t ht) (CU.hfin0 t ht) t j).1

/-- Difference-field summability uses the same retained-range trace once. -/
theorem UnregClassOn.summable_bareFieldCoeff_diff (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U')
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) T) (j : Fin d) :
    Summable fun l : LatticeVec d => ‖bareFieldCoeff W ((U.a t - U'.a t) 0) t l j‖ :=
  (bareField_modeSums P CU.hq CU.hq0 CU.hCW CU.hgam W CU.hW (U.a t - U'.a t)
    (CU.diff_isVelocityMomentFamilyOn CU' t ht) (CU.diff_S3RegX CU' t ht)
    (CU.diff_integrable CU' t ht) (CU.diff_fin0 CU' t ht) t j).1

/-- Subtraction adds the two uniform single-solution envelope constants. -/
theorem HasPolynomialEnvelopeOn.sub {a b : ℝ → (Fin d → ℕ) → MixedCoeffField d d}
    {T sigma S S' : ℝ} {n : ℕ}
    (ha : HasPolynomialEnvelopeOn a T sigma S n)
    (hb : HasPolynomialEnvelopeOn b T sigma S' n) :
    HasPolynomialEnvelopeOn (fun t => a t - b t) T sigma (S + S') n := by
  intro t ht alpha halpha k eta
  have hw := Real.rpow_nonneg (mixedBracket_nonneg k eta) sigma
  have htri := mul_le_mul_of_nonneg_left (norm_sub_le (a t alpha k eta) (b t alpha k eta)) hw
  have h1 := ha t ht alpha halpha k eta
  have h2 := hb t ht alpha halpha k eta
  change mixedBracket k eta ^ sigma * ‖a t alpha k eta - b t alpha k eta‖ ≤ _
  nlinarith

/-- Every pair license follows from the two horizon classes and their separate polynomial
envelopes. No moment loss is charged here: envelopes are consumed at the retained range. -/
theorem unregDiffLicenseOn_of_envelopes
    (CU : UnregClassOn P W q0 T M C_W gamma N U)
    (CU' : UnregClassOn P W q0 T M C_W gamma N U') {S S' : ℝ}
    (hU : HasPolynomialEnvelopeOn U.a T (uniqSigma q0 d) S (Nat.floor P.m))
    (hU' : HasPolynomialEnvelopeOn U'.a T (uniqSigma q0 d) S' (Nat.floor P.m)) :
    UnregDiffLicenseOn P W q0 T U U' := by
  have hsig : 0 ≤ uniqSigma q0 d := by
    have := CU.hq0.pos
    have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    unfold uniqSigma
    linarith
  have hD := hU.sub hU'
  have hflatU := fun t ht alpha halpha k eta =>
    norm_le_of_envelope hsig (hU t ht alpha halpha) k eta
  have hflatU' := fun t ht alpha halpha k eta =>
    norm_le_of_envelope hsig (hU' t ht alpha halpha) k eta
  have hflatD := fun t ht alpha halpha k eta =>
    norm_le_of_envelope hsig (hD t ht alpha halpha) k eta
  have hgrad : ∀ (E : LatticeVec d → Fin d → ℂ) (t : ℝ) (alpha : Fin d → ℕ),
      ShearSummable t E (gradVCoeff U.f0 alpha) := fun E t alpha =>
    shearSummable_gradVCoeff_of_zeroMode t E U.f0 alpha U.hf0hom
  refine
    { hgradU := fun t _ alpha _ => hgrad _ t alpha
      hgradU' := fun t _ alpha _ => hgrad _ t alpha
      hgradDiff := fun t _ alpha _ => hgrad _ t alpha
      hmomUU := ?_, hmomU'U := ?_, hmomU'U' := ?_, hmomDiff := ?_, hmomTail := ?_
      hmomTop := ?_, hmomLow := ?_, hcancel := ?_ }
  · intro t ht alpha halpha
    exact shearSummable_dtMoment (B := S) (CU.summable_bareFieldCoeff t ht)
      (hflatU t ht alpha halpha)
      (fun j => hflatU t ht _ (mem_multiIndexLeDeg_sub_single halpha j))
  · intro t ht alpha halpha
    exact shearSummable_dtMoment (B := S) (CU'.summable_bareFieldCoeff t ht)
      (hflatU t ht alpha halpha)
      (fun j => hflatU t ht _ (mem_multiIndexLeDeg_sub_single halpha j))
  · intro t ht alpha halpha
    exact shearSummable_dtMoment (B := S') (CU'.summable_bareFieldCoeff t ht)
      (hflatU' t ht alpha halpha)
      (fun j => hflatU' t ht _ (mem_multiIndexLeDeg_sub_single halpha j))
  · intro t ht alpha halpha
    exact shearSummable_dtMoment (B := S) (CU.summable_bareFieldCoeff_diff CU' t ht)
      (hflatU t ht alpha halpha)
      (fun j => hflatU t ht _ (mem_multiIndexLeDeg_sub_single halpha j))
  · intro t ht alpha halpha
    exact shearSummable_dtMoment (B := S + S') (CU'.summable_bareFieldCoeff t ht)
      (hflatD t ht alpha halpha)
      (fun j => hflatD t ht _ (mem_multiIndexLeDeg_sub_single halpha j))
  · intro t ht alpha halpha
    exact shearSummable_dtMul (B := S + S') (CU'.summable_bareFieldCoeff t ht)
      (hflatD t ht alpha halpha)
  · intro t ht alpha halpha
    exact shearSummable_lowerMoment (B := S + S') (CU'.summable_bareFieldCoeff t ht)
      (fun j => hflatD t ht _ (mem_multiIndexLeDeg_sub_single halpha j))
  · intro t ht alpha halpha
    apply cancelLicense_of_envBound (S := S + S') (rho := (d : ℝ) + 1)
      CU.hq0.pos.le (by linarith) (CU'.summable_bareFieldCoeff t ht)
      (fun k => UnregClassOn.diff_measFibre t ht alpha halpha k U U')
    simpa only [← uniqSigma_eq_rho q0 d] using hD t ht alpha halpha

end
end Limit
end LandauDamping
