import LandauDamping.Limit.RegCauchy.Lin
import LandauDamping.Limit.RegCauchy.CrossScaleMoment
import LandauDamping.Limit.CauchyRepair.PairingAlgebra

/-!
# P15D item 22 — four-term remainder assembly

This module packages the exact four summands of `diffRemMoment`, proves their retained Sobolev
licences and quantitative bounds, and then supplies the combined linear-plus-remainder pairing
seam used by the regularized Cauchy estimate.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- The three facts carried together through the finite remainder assembly. -/
structure XlowEstimate (P : LDParameters d) (q : ℝ)
    (F : (Fin d → ℕ) → MixedCoeffField d d) (R : ℝ) : Prop where
  meas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    AEStronglyMeasurable (mixedCoeffUncurry (F alpha)) (coeffMeasure d d)
  fin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry (F alpha)) ≠ ⊤
  norm_le : xlowNorm P q (fun alpha => mixedCoeffUncurry (F alpha)) ≤ R

/-- The combined linear-plus-remainder pairing bridge consumed by regularized stability. -/
def RegRemainderInput (P : LDParameters d) (W : LatticeVec d → ℂ)
    (q0 T M CRem : ℝ) {eps eps' : ℝ}
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) T,
    (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        2 * (coeffPairing
          (sobolevMulCoeff q0 ((S.a t - S'.a t) alpha))
          (sobolevMulCoeff q0
            (diffLinMoment eps W t (S.a t) (S'.a t)
                (gradVCoeff S.f0 alpha) alpha
              + diffRemMoment eps eps' W t (S'.a t)
                (gradVCoeff S.f0 alpha) alpha))).re)
      ≤ (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing
            (sobolevMulCoeff q0 ((S.a t - S'.a t) alpha))
            (sobolevMulCoeff q0
              (diffLinMoment eps W t (S.a t) (S'.a t)
                (gradVCoeff S.f0 alpha) alpha))).re)
        + 2 * xlowNorm P q0
            (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
          * (CRem * (1 + T) ^ (q0 + 2)
            * regRemModulus d P q0 eps eps' * M)

/-- A bookkeeping copy of the parameters with only the unused upper Sobolev ceiling raised.
This lets lower-threshold product estimates be read at `q0 + 1`; all norms and moment ranges are
definitionally unchanged. -/
noncomputable def raiseSigmaFor (P : LDParameters d) (q : ℝ) : LDParameters d where
  hd := P.hd
  s := P.s
  sstar := P.sstar
  m := P.m
  b := P.b
  sigma := max P.sigma q
  lam1 := P.lam1
  lamInf := P.lamInf
  lam2 := P.lam2
  a := P.a
  delta := P.delta
  hs_lo := P.hs_lo
  hs := P.hs
  hsstar := P.hsstar
  hm := P.hm
  hb := P.hb
  hsigma := lt_of_lt_of_le P.hsigma (le_max_left _ _)
  hlam2 := P.hlam2
  hlam2inf := P.hlam2inf
  hlaminf1 := P.hlaminf1
  ha_lo := P.ha_lo
  ha_hi := P.ha_hi
  hdelta := P.hdelta
  hdelta_top := P.hdelta_top

theorem q0Admissible_raiseSigmaFor_add_one (P : LDParameters d) {q0 : ℝ}
    (hq0 : q0Admissible P q0) :
    q0Admissible (raiseSigmaFor P (q0 + 1)) (q0 + 1) := by
  refine ⟨by linarith [hq0.lt_of_dim], ?_⟩
  change q0 + 1 < max P.sigma (q0 + 1) + 1
  linarith [le_max_right P.sigma (q0 + 1)]

theorem XlowEstimate.neg {P : LDParameters d} {q R : ℝ}
    {F : (Fin d → ℕ) → MixedCoeffField d d}
    (h : XlowEstimate P q F R) : XlowEstimate P q (-F) R := by
  refine ⟨fun alpha halpha => by simpa only [Pi.neg_apply, mixedCoeffUncurry_neg] using (h.meas alpha halpha).neg,
    fun alpha halpha => by
      rw [Pi.neg_apply, mixedCoeffUncurry_neg, weightedCoeffSq_neg]
      exact h.fin alpha halpha, ?_⟩
  rw [xlowNorm_def]
  calc
    _ = ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        sobolevNormQ q (mixedCoeffUncurry (F alpha)) := by
      exact Finset.sum_congr rfl fun alpha _ => by
        rw [Pi.neg_apply, mixedCoeffUncurry_neg, sobolevNormQ_neg]
    _ ≤ R := h.norm_le

theorem XlowEstimate.add {P : LDParameters d} {q R S : ℝ}
    {F G : (Fin d → ℕ) → MixedCoeffField d d}
    (hF : XlowEstimate P q F R) (hG : XlowEstimate P q G S) :
    XlowEstimate P q (F + G) (R + S) := by
  refine ⟨fun alpha halpha => by
      simpa only [Pi.add_apply, mixedCoeffUncurry_add] using (hF.meas alpha halpha).add (hG.meas alpha halpha),
    fun alpha halpha => by
      simpa only [Pi.add_apply, mixedCoeffUncurry_add] using weightedCoeffSq_add_ne_top
        (measurable_sobolevWeight q) (hF.meas alpha halpha) (hG.meas alpha halpha)
        (hF.fin alpha halpha) (hG.fin alpha halpha), ?_⟩
  rw [xlowNorm_def]
  calc
    _ ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        (sobolevNormQ q (mixedCoeffUncurry (F alpha))
          + sobolevNormQ q (mixedCoeffUncurry (G alpha))) :=
      Finset.sum_le_sum fun alpha halpha => by
        rw [Pi.add_apply]
        have heq : mixedCoeffUncurry (F alpha + G alpha) =
            mixedCoeffUncurry (F alpha) + mixedCoeffUncurry (G alpha) := by
          funext p
          rfl
        rw [heq]
        exact sobolevNormQ_add_le q (hF.meas alpha halpha) (hG.meas alpha halpha)
          (hF.fin alpha halpha) (hG.fin alpha halpha)
    _ = xlowNorm P q (fun alpha => mixedCoeffUncurry (F alpha))
          + xlowNorm P q (fun alpha => mixedCoeffUncurry (G alpha)) := by
      simp only [xlowNorm_def, Finset.sum_add_distrib]
    _ ≤ R + S := add_le_add hF.norm_le hG.norm_le

theorem XlowEstimate.sub {P : LDParameters d} {q R S : ℝ}
    {F G : (Fin d → ℕ) → MixedCoeffField d d}
    (hF : XlowEstimate P q F R) (hG : XlowEstimate P q G S) :
    XlowEstimate P q (F - G) (R + S) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg

/-- The four exact families occurring in `diffRemMoment`, named once for the analytic proof. -/
def diffRemOne (eps eps' : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b' : (Fin d → ℕ) → MixedCoeffField d d) (g : Fin d → MixedCoeffField d d)
    (_alpha : Fin d → ℕ) : MixedCoeffField d d :=
  -shearDot t (fieldCoeff eps W (b' 0) t - fieldCoeff eps' W (b' 0) t) g

def diffRemTwo (eps eps' : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b' : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  -sepsMoment eps (fun beta => shearDot t
    (fieldCoeff eps W (b' 0) t - fieldCoeff eps' W (b' 0) t)
    (dtMoment t (sepsMoment eps' b') beta)) alpha

def diffRemThree (eps eps' : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b' : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  -(sepsMoment eps (fun beta => shearDot t (fieldCoeff eps' W (b' 0) t)
      (dtMoment t (sepsMoment eps' b') beta)) alpha
    - sepsMoment eps' (fun beta => shearDot t (fieldCoeff eps' W (b' 0) t)
      (dtMoment t (sepsMoment eps' b') beta)) alpha)

def diffRemFour (eps eps' : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b' : (Fin d → ℕ) → MixedCoeffField d d) (alpha : Fin d → ℕ) : MixedCoeffField d d :=
  -sepsMoment eps (fun beta => shearDot t (fieldCoeff eps W (b' 0) t)
    (dtMoment t (sepsMoment eps b' - sepsMoment eps' b') beta)) alpha

theorem diffRemMoment_eq_four (eps eps' : ℝ) (W : LatticeVec d → ℂ) (t : ℝ)
    (b' : (Fin d → ℕ) → MixedCoeffField d d) (g : Fin d → MixedCoeffField d d) :
    diffRemMoment eps eps' W t b' g =
      diffRemOne eps eps' W t b' g + diffRemTwo eps eps' W t b'
        + diffRemThree eps eps' W t b' + diffRemFour eps eps' W t b' := by
  funext alpha k eta
  rfl

/-! ## First family: the differentiated equilibrium against the field difference -/

theorem regFieldDiffAmp_nonneg (P : LDParameters d) {q0 C_W gamma eps eps' : ℝ}
    (hq : d < 2 * Nat.floor P.m) (hCW : 0 ≤ C_W)
    (heps : 0 < eps) (heps' : 0 < eps') :
    0 ≤ regFieldDiffAmp d P q0 C_W gamma eps eps' := by
  have hqd : d < 2 * (d / 2 + 1) := by omega
  rw [regFieldDiffAmp]
  exact mul_nonneg (mul_nonneg hCW (Real.rpow_nonneg (by norm_num) _))
    (add_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (FunctionSpaces.heatMomentConst_pos d 0).le
                (add_nonneg heps.le heps'.le))
              (Csup_pos d (d / 2 + 1) hqd 0 0 0).le)
            (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
        (Real.sqrt_nonneg _))
      (mul_nonneg
        (mul_nonneg
          (add_nonneg (Real.rpow_nonneg heps.le _) (Real.rpow_nonneg heps'.le _))
          (Csup_pos d (d / 2 + 1) hqd 0 0 (pmidOf q0 d)).le)
        (Real.sqrt_nonneg _)))

noncomputable def diffRemOneBound (d : ℕ) (P : LDParameters d)
    (q0 T M C_W gamma eps eps' : ℝ) : ℝ :=
  peetreConst q0
    * (latticeBracketConst d q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
      + (Real.sqrt 2 * jbr T) ^ q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
        * latticeBracketConst d q0)
    * (uniqMomentCount d P * M)

theorem diffRemOne_estimate (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hmax : max eps eps' ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    XlowEstimate P q0
      (fun alpha => diffRemOne eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha)
      (diffRemOneBound d P q0 T M C_W gamma eps eps') := by
  classical
  let E := fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t
  let u := fun alpha => gradVCoeff S.f0 alpha
  let A := latticeBracketConst d q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
  let B := regFieldDiffAmp d P q0 C_W gamma eps eps' * M
  have ht0 : 0 ≤ t := ht.1
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hamp0 := regFieldDiffAmp_nonneg P (q0 := q0) (C_W := C_W) (gamma := gamma)
    (eps := eps) (eps' := eps') C.hq C.hCW.le C.heps C'.heps
  have hM0 : 0 ≤ M := le_trans (xlowNorm_nonneg P (q0 + 1)
    (fun alpha => mixedCoeffUncurry (S.f0 alpha))) C.hf0boundOne
  have hB0 : 0 ≤ B := mul_nonneg hamp0 hM0
  have hmode := fun j => regFieldDiff_modeBounds_M P C' C.heps hmax ht j
  have hsum : ∀ v : Fin d → MixedCoeffField d d, ShearSummable t E v := by
    intro v k eta j
    have h1 := (shearSummable_reg C.heps W (S'.a t 0) t v) k eta j
    have h2 := (shearSummable_reg C'.heps W (S'.a t 0) t v) k eta j
    simpa only [E, Pi.sub_apply, sub_mul] using h1.sub h2
  have hufib : ∀ alpha j k, AEStronglyMeasurable (u alpha j k) volume :=
    fun alpha j k => aestronglyMeasurable_gradVCoeff_fibre S.f0 alpha j k
      (C.hf0measFibre alpha k) (C.hf0measFibre _ k)
  have hufin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u alpha j)) ≠ ⊤ := by
    intro alpha halpha j
    have hsub := mem_multiIndexLeDeg_sub_single halpha j
    exact (sobolevNormQ_gradVCoeff_le q0 S.f0 alpha j (C.hf0meas alpha) (C.hf0meas _)
      (C.hf0 alpha halpha).2
      (weightedCoeffSq_ne_top_of_exponent_le (by linarith) _ (C.hf0 _ hsub).2)).1
  have hraw := xlowNorm_shearDot_le_of_field_bounds P C.hq0 ht0 E u
    (fun j => (hmode j).1) (fun j => (hmode j).2.2.1) hufib hufin
    (fun alpha _ => hsum (u alpha)) hB0 (fun j => (hmode j).2.1)
    (fun j => (hmode j).2.2.2)
  have hgrad := sum_sobolevNormQ_gradVCoeff_le P S.f0 C.hf0meas
    (fun alpha halpha => (C.hf0 alpha halpha).2) C.hf0boundOne hM0
  have hnorm : xlowNorm P q0 (fun alpha => mixedCoeffUncurry (shearDot t E (u alpha)))
      ≤ diffRemOneBound d P q0 T M C_W gamma eps eps' := by
    refine hraw.trans ?_
    have habs : |t| ≤ T := by rw [abs_of_nonneg ht0]; exact ht.2
    have hj : jbr t ≤ jbr T := jbr_le_jbr_of_abs_le habs
    have hjpow : (Real.sqrt 2 * jbr t) ^ q0 ≤ (Real.sqrt 2 * jbr T) ^ q0 := by
      exact Real.rpow_le_rpow (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos t).le)
        (mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg _)) C.hq0.pos.le
    have hsum0 : 0 ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (u alpha j)) :=
      Finset.sum_nonneg fun alpha _ => Finset.sum_nonneg fun j _ => sobolevNormQ_nonneg _ _
    have hp0 := peetreConst_nonneg q0
    have hhalf : (d : ℝ) / 2 < q0 := by linarith [C.hq0.lt_of_dim]
    have hl0 := (latticeBracketConst_pos (d := d) (q := q0) hhalf).le
    have hjT0 : 0 ≤ (Real.sqrt 2 * jbr T) ^ q0 :=
      Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos T).le) _
    have hphi : latticeBracketConst d q0 * B
          + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0
        ≤ latticeBracketConst d q0 * B
          + (Real.sqrt 2 * jbr T) ^ q0 * B * latticeBracketConst d q0 := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hjpow hB0) hl0)
    have hphi0 : 0 ≤ peetreConst q0
        * (latticeBracketConst d q0 * B
          + (Real.sqrt 2 * jbr T) ^ q0 * B * latticeBracketConst d q0) :=
      mul_nonneg hp0 (add_nonneg (mul_nonneg hl0 hB0)
        (mul_nonneg (mul_nonneg hjT0 hB0) hl0))
    dsimp only [A, B, diffRemOneBound]
    calc
      _ ≤ peetreConst q0
          * (latticeBracketConst d q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
            + (Real.sqrt 2 * jbr T) ^ q0
              * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
              * latticeBracketConst d q0)
          * (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
              sobolevNormQ q0 (mixedCoeffUncurry (u alpha j))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi hp0) hsum0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa only [u] using hgrad) hphi0
  have hbase : XlowEstimate P q0 (fun alpha => shearDot t E (u alpha))
      (diffRemOneBound d P q0 T M C_W gamma eps eps') := by
    refine ⟨fun alpha _ => aestronglyMeasurable_shearDot_coeffMeasure t E _
        (hufib alpha) (hsum _), fun alpha halpha =>
      weightedCoeffSq_shearDot_vector_ne_top P C.hq0 ht0 E _
        (fun j => (hmode j).1) (fun j => (hmode j).2.2.1)
        (hufib alpha) (hufin alpha halpha) (hsum _), hnorm⟩
  have hneg : (fun alpha => diffRemOne eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha) =
      -(fun alpha => shearDot t E (u alpha)) := by
    funext alpha k eta
    rfl
  rw [hneg]
  exact hbase.neg

/-! ## Second family: the field difference against the epsilon-prime transport -/

noncomputable def diffRemTwoBound (d : ℕ) (P : LDParameters d)
    (q0 t M C_W gamma eps eps' : ℝ) : ℝ :=
  let A := latticeBracketConst d q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
  let B := regFieldDiffAmp d P q0 C_W gamma eps eps' * M
  let K := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  K * (peetreConst q0 * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
    * ((1 + t) * uniqMomentCount d P * (K * M)))

theorem diffRemTwo_estimate (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hmax : max eps eps' ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    XlowEstimate P q0 (diffRemTwo eps eps' W t (S'.a t))
      (diffRemTwoBound d P q0 t M C_W gamma eps eps') := by
  classical
  let E := fieldCoeff eps W (S'.a t 0) t - fieldCoeff eps' W (S'.a t 0) t
  let F : (Fin d → ℕ) → MixedCoeffField d d := fun alpha =>
    sepsMoment eps (fun beta => shearDot t E
      (dtMoment t (sepsMoment eps' (S'.a t)) beta)) alpha
  let c := sepsMoment eps' (S'.a t)
  let u := fun alpha => dtMoment t c alpha
  let G := fun alpha => shearDot t E (u alpha)
  let A := latticeBracketConst d q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
  let B := regFieldDiffAmp d P q0 C_W gamma eps eps' * M
  let K : ℝ := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  have ht0 : 0 ≤ t := ht.1
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hamp0 := regFieldDiffAmp_nonneg P (q0 := q0) (C_W := C_W) (gamma := gamma)
    (eps := eps) (eps' := eps') C.hq C.hCW.le C.heps C'.heps
  have hM0 : 0 ≤ M := le_trans (xlowNorm_nonneg P (q0 + 1)
    (fun alpha => mixedCoeffUncurry (S'.a t alpha))) (C'.hbound t ht)
  have hB0 : 0 ≤ B := mul_nonneg hamp0 hM0
  have hmode := fun j => regFieldDiff_modeBounds_M P C' C.heps hmax ht j
  have hsum : ∀ v : Fin d → MixedCoeffField d d, ShearSummable t E v := by
    intro v k eta j
    have h1 := (shearSummable_reg C.heps W (S'.a t 0) t v) k eta j
    have h2 := (shearSummable_reg C'.heps W (S'.a t 0) t v) k eta j
    simpa only [E, Pi.sub_apply, sub_mul] using h1.sub h2
  have hfin0 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0)
        (mixedCoeffUncurry (S'.a t alpha)) ≠ ⊤ := fun alpha halpha =>
    weightedCoeffSq_ne_top_of_exponent_le (q0_lt_pmidOf q0 d).le _
      (C'.hfin t htI alpha halpha).1
  have hfin1 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (S'.a t alpha)) ≠ ⊤ := fun alpha halpha =>
    weightedCoeffSq_ne_top_of_exponent_le (q0_add_one_le_pmidOf q0 d) _
      (C'.hfin t htI alpha halpha).1
  have hcmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (c alpha)) (coeffMeasure d d) :=
    fun alpha => aestronglyMeasurable_sepsMoment eps' (S'.a t) alpha (S'.hmeas t)
  have hcfib : ∀ alpha k, AEStronglyMeasurable (c alpha k) volume :=
    fun alpha k => aestronglyMeasurable_sepsMoment_fibre eps' (S'.a t) alpha k
      (fun beta => C'.hmeasfib t htI beta k)
  have hufib : ∀ alpha j k, AEStronglyMeasurable (u alpha j k) volume :=
    fun alpha j k => aestronglyMeasurable_dtMoment_fibre t c alpha j k
      (hcfib alpha k) (hcfib _ k)
  have hufin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u alpha j)) ≠ ⊤ := by
    intro alpha halpha j
    exact (sobolevNormQ_dtMoment_sepsMoment_le P C'.heps q0 t (S'.a t)
      (mem_multiIndexLeDeg.mp halpha) j (S'.hmeas t) hfin0).1
  have hGmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (G alpha)) (coeffMeasure d d) :=
    fun alpha => aestronglyMeasurable_shearDot_coeffMeasure t E _
      (hufib alpha) (hsum _)
  have hGfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (G alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_shearDot_vector_ne_top P C.hq0 ht0 E _
      (fun j => (hmode j).1) (fun j => (hmode j).2.2.1)
      (hufib alpha) (hufin alpha halpha) (hsum _)
  have hmf : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (F alpha)) (coeffMeasure d d) := by
    intro alpha halpha
    exact aestronglyMeasurable_sepsMoment eps G alpha hGmeas
  have hff : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (F alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact (sobolevNormQ_sepsMoment_le C.heps q0 G alpha hGmeas
      (fun delta _ => hGfin _ (Nonlinear.mem_multiIndexLeDeg_sub delta halpha))).1
  have hinner := xlowNorm_shearDot_dtMoment_sepsMoment_le P C.hq0 C'.heps ht0 E
    (S'.a t) (fun j => (hmode j).1) (fun j => (hmode j).2.2.1)
    (S'.hmeas t) (C'.hmeasfib t htI) hfin1 (C'.hbound t ht) hsum hB0
    (fun j => (hmode j).2.1) (fun j => (hmode j).2.2.2) hM0
  have houter := xlowNorm_sepsMoment_le P C.heps q0 G hGmeas hGfin
  have hnorm : xlowNorm P q0 (fun alpha => mixedCoeffUncurry (F alpha))
      ≤ diffRemTwoBound d P q0 t M C_W gamma eps eps' := by
    have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _)
      (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
    calc
      _ ≤ K * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (G alpha)) := by
        simpa only [F, K] using houter
      _ ≤ K * (peetreConst q0
          * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * ((1 + t) * uniqMomentCount d P * (K * M))) :=
        mul_le_mul_of_nonneg_left (by simpa only [G, u, c, A, B, K] using hinner) hK0
      _ = _ := by simp only [diffRemTwoBound, A, B, K]
  have hbase : XlowEstimate P q0 F
      (diffRemTwoBound d P q0 t M C_W gamma eps eps') := ⟨hmf, hff, hnorm⟩
  have hneg : diffRemTwo eps eps' W t (S'.a t) = -F := by
    funext alpha k eta
    rfl
  rw [hneg]
  exact hbase.neg

/-! ## Third family: the outer cross-scale moment multiplier -/

noncomputable def diffRemThreeBound (d : ℕ) (P : LDParameters d)
    (q0 t M C_W gamma eps eps' : ℝ) : ℝ :=
  let q1 := q0 + 1
  let A := fieldSumConst d (Nat.floor P.m) 0 (pmidOf q0 d) C_W gamma * M
  let B := fieldL2Const d (Nat.floor P.m) (pmidOf q0 d) C_W gamma * M
  let K := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  crossScaleMomentOneConst d (Nat.floor P.m) * max eps eps'
    * (peetreConst q1
      * (A + (Real.sqrt 2 * jbr t) ^ q1 * B * latticeBracketConst d q1)
      * ((1 + t) * uniqMomentCount d P * (K * M)))

theorem diffRemThree_estimate (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hmax : max eps eps' ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    XlowEstimate P q0 (diffRemThree eps eps' W t (S'.a t))
      (diffRemThreeBound d P q0 t M C_W gamma eps eps') := by
  classical
  let q1 : ℝ := q0 + 1
  let Q : LDParameters d := raiseSigmaFor P q1
  let E := fieldCoeff eps' W (S'.a t 0) t
  let G := fun alpha => shearDot t E
    (dtMoment t (sepsMoment eps' (S'.a t)) alpha)
  let A := fieldSumConst d (Nat.floor P.m) 0 (pmidOf q0 d) C_W gamma * M
  let B := fieldL2Const d (Nat.floor P.m) (pmidOf q0 d) C_W gamma * M
  let K : ℝ := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  have ht0 : 0 ≤ t := ht.1
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hq1 : q0Admissible Q q1 := by
    simpa only [Q, q1] using q0Admissible_raiseSigmaFor_add_one P C.hq0
  have hq12 : q1 + 1 ≤ pmidOf q0 d := by
    dsimp [q1, pmidOf]
    have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
    linarith
  have hfin2 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q1 + 1))
        (mixedCoeffUncurry (S'.a t alpha)) ≠ ⊤ := fun alpha halpha =>
    weightedCoeffSq_ne_top_of_exponent_le hq12 _ (C'.hfin t htI alpha halpha).1
  have hbound2 : xlowNorm P (q1 + 1)
      (fun alpha => mixedCoeffUncurry (S'.a t alpha)) ≤ M := by
    have hm := xlowNorm_mono_exponent P hq12
      (fun alpha => mixedCoeffUncurry (S'.a t alpha))
      (fun alpha halpha => (C'.hfin t htI alpha halpha).1)
    exact hm.trans (by simpa only [xmidNorm_def] using C'.hboundMid t ht)
  have hM0 : 0 ≤ M := le_trans (xlowNorm_nonneg P (q1 + 1)
    (fun alpha => mixedCoeffUncurry (S'.a t alpha))) hbound2
  have hside0 : (d : ℝ) / 2 < pmidOf q0 d + gamma - ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero, pmidOf]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith [C'.hq0.lt_of_dim, C'.hgam]
  have hmode0 : ∀ j : Fin d,
      Summable (fun l : LatticeVec d => ‖E l j‖)
        ∧ (∑' l : LatticeVec d, ‖E l j‖) ≤ A := by
    intro j
    have h := bareFieldCoeff_mode_sum_le_of_trace (q := Nat.floor P.m) (N := 0)
      C'.hq C'.hCW C'.hgam hside0 W C'.hW (S'.a t) (Jeps eps' (S'.a t 0))
      (C'.hL2 t htI) (fun alpha halpha => (C'.hfin t htI alpha halpha).1) t j
      (fun k => trace_bound_Jeps C'.heps (pmidOf_nonneg C'.hq0.pos.le) C'.hq
        (S'.a t) (fun alpha halpha => S'.hvel t alpha halpha) (C'.hS3mid t htI)
        (C'.hL2 t htI) (C'.hint_zero_at C'.heps t htI) t k)
    have hnorm : xlowNorm P (pmidOf q0 d)
        (fun alpha => mixedCoeffUncurry (S'.a t alpha)) ≤ M := by
      simpa only [xmidNorm_def] using C'.hboundMid t ht
    have hs : Summable (fun l : LatticeVec d => ‖E l j‖) := by
      simpa [E, fieldCoeff_eq_bareFieldCoeff] using h.1
    have hb : (∑' l : LatticeVec d, ‖E l j‖) ≤ A := by
      calc
        _ = ∑' l : LatticeVec d, latticeBracket l ^ (((0 : ℕ) : ℝ))
              * ‖bareFieldCoeff W (Jeps eps' (S'.a t 0)) t l j‖ := by
            congr 1
            funext l
            simp only [E, fieldCoeff_eq_bareFieldCoeff, Nat.cast_zero, Real.rpow_zero, one_mul]
        _ ≤ fieldSumConst d (Nat.floor P.m) 0 (pmidOf q0 d) C_W gamma
              * xlowNorm P (pmidOf q0 d)
                (fun alpha => mixedCoeffUncurry (S'.a t alpha)) := by
            simpa only [xlowNorm_def] using h.2
        _ ≤ A := mul_le_mul_of_nonneg_left hnorm
          (fieldSumConst_nonneg C'.hq C'.hCW hside0)
    exact ⟨hs, hb⟩
  have hmodeMid : ∀ j : Fin d,
      Summable (fun l : LatticeVec d =>
        (latticeBracket l ^ (pmidOf q0 d) * ‖E l j‖) ^ 2)
        ∧ Real.sqrt (∑' l : LatticeVec d,
          (latticeBracket l ^ (pmidOf q0 d) * ‖E l j‖) ^ 2) ≤ B := by
    intro j
    have h := bareFieldCoeff_l2_weighted_le_xlowNorm_of_trace P C'.hq C'.hCW C'.hgam
      W C'.hW (S'.a t) (Jeps eps' (S'.a t 0)) (C'.hL2 t htI)
      (fun alpha halpha => (C'.hfin t htI alpha halpha).1) t j
      (fun k => trace_bound_Jeps C'.heps (pmidOf_nonneg C'.hq0.pos.le) C'.hq
        (S'.a t) (fun alpha halpha => S'.hvel t alpha halpha) (C'.hS3mid t htI)
        (C'.hL2 t htI) (C'.hint_zero_at C'.heps t htI) t k)
    have hnorm : xlowNorm P (pmidOf q0 d)
        (fun alpha => mixedCoeffUncurry (S'.a t alpha)) ≤ M := by
      simpa only [xmidNorm_def] using C'.hboundMid t ht
    simpa only [E, fieldCoeff_eq_bareFieldCoeff, B] using
      And.intro h.1 (h.2.trans (mul_le_mul_of_nonneg_left hnorm
        (fieldL2Const_nonneg (Pw := pmidOf q0 d) (gamma := gamma)
          d (Nat.floor P.m) C'.hq C'.hCW)))
  have hmode1 : ∀ j : Fin d,
      Summable (fun l : LatticeVec d => (latticeBracket l ^ q1 * ‖E l j‖) ^ 2)
        ∧ Real.sqrt (∑' l : LatticeVec d,
          (latticeBracket l ^ q1 * ‖E l j‖) ^ 2) ≤ B := by
    intro j
    have hterm : ∀ l : LatticeVec d,
        (latticeBracket l ^ q1 * ‖E l j‖) ^ 2
          ≤ (latticeBracket l ^ (pmidOf q0 d) * ‖E l j‖) ^ 2 := by
      intro l
      have hr := Real.rpow_le_rpow_of_exponent_le (one_le_latticeBracket l) (by
        simpa only [q1] using q0_add_one_le_pmidOf q0 d)
      have hp : latticeBracket l ^ q1 * ‖E l j‖
          ≤ latticeBracket l ^ (pmidOf q0 d) * ‖E l j‖ := by
        simpa only [q1] using mul_le_mul_of_nonneg_right hr (norm_nonneg (E l j))
      have hp0 : 0 ≤ latticeBracket l ^ q1 * ‖E l j‖ :=
        mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg l) q1) (norm_nonneg _)
      have hp0' : 0 ≤ latticeBracket l ^ (pmidOf q0 d) * ‖E l j‖ :=
        mul_nonneg (Real.rpow_nonneg (latticeBracket_nonneg l) _) (norm_nonneg _)
      nlinarith
    have hs := Summable.of_nonneg_of_le (fun l => sq_nonneg _) hterm (hmodeMid j).1
    refine ⟨hs, ?_⟩
    exact (Real.sqrt_le_sqrt (Summable.tsum_le_tsum hterm hs (hmodeMid j).1)).trans
      (hmodeMid j).2
  have hsum : ∀ v : Fin d → MixedCoeffField d d, ShearSummable t E v :=
    fun v => shearSummable_reg C'.heps W (S'.a t 0) t v
  have hinner := xlowNorm_shearDot_dtMoment_sepsMoment_le Q hq1 C'.heps ht0 E
    (S'.a t) (fun j => (hmode0 j).1) (fun j => (hmode1 j).1)
    (S'.hmeas t) (C'.hmeasfib t htI) hfin2 (by simpa only [xlowNorm_def, Q, raiseSigmaFor] using hbound2)
    hsum (mul_nonneg (fieldL2Const_nonneg d (Nat.floor P.m) C'.hq C'.hCW) hM0)
    (fun j => (hmode0 j).2) (fun j => (hmode1 j).2) hM0
  have hGmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (G alpha)) (coeffMeasure d d) := by
    intro alpha
    exact aestronglyMeasurable_shearDot_coeffMeasure t E _
      (fun j k => aestronglyMeasurable_dtMoment_fibre t (sepsMoment eps' (S'.a t)) alpha j k
        (aestronglyMeasurable_sepsMoment_fibre eps' (S'.a t) alpha k
          (fun beta => C'.hmeasfib t htI beta k))
        (aestronglyMeasurable_sepsMoment_fibre eps' (S'.a t) _ k
          (fun beta => C'.hmeasfib t htI beta k))) (hsum _)
  have hGfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q1) (mixedCoeffUncurry (G alpha)) ≠ ⊤ := by
    intro alpha halpha
    have hufin : ∀ j : Fin d, weightedCoeffSq (sobolevWeight q1)
        (mixedCoeffUncurry (dtMoment t (sepsMoment eps' (S'.a t)) alpha j)) ≠ ⊤ := by
      intro j
      exact (sobolevNormQ_dtMoment_sepsMoment_le P C'.heps q1 t (S'.a t)
        (mem_multiIndexLeDeg.mp halpha) j (S'.hmeas t)
        (fun beta hbeta => weightedCoeffSq_ne_top_of_exponent_le (by linarith) _
          (C'.hfin t htI beta hbeta).1)).1
    exact weightedCoeffSq_shearDot_vector_ne_top Q hq1 ht0 E _
      (fun j => (hmode0 j).1) (fun j => (hmode1 j).1)
      (fun j k => aestronglyMeasurable_dtMoment_fibre t (sepsMoment eps' (S'.a t)) alpha j k
        (aestronglyMeasurable_sepsMoment_fibre eps' (S'.a t) alpha k
          (fun beta => C'.hmeasfib t htI beta k))
        (aestronglyMeasurable_sepsMoment_fibre eps' (S'.a t) _ k
          (fun beta => C'.hmeasfib t htI beta k))) hufin (hsum _)
  have hinner' : xlowNorm P q1 (fun alpha => mixedCoeffUncurry (G alpha))
      ≤ peetreConst q1
          * (A + (Real.sqrt 2 * jbr t) ^ q1 * B * latticeBracketConst d q1)
          * ((1 + t) * uniqMomentCount d P * (K * M)) := by
    simpa only [xlowNorm_def, Q, q1, G, A, B, K, raiseSigmaFor, uniqMomentCount] using hinner
  have hout := sepsMoment_sub_meas_fin_norm_one P C.heps C'.heps hmax G hGmeas hGfin hinner'
  have hbase : XlowEstimate P q0
      (fun alpha => sepsMoment eps G alpha - sepsMoment eps' G alpha)
      (diffRemThreeBound d P q0 t M C_W gamma eps eps') := by
    refine ⟨fun alpha _ => hout.1 alpha, hout.2.1, ?_⟩
    simpa only [diffRemThreeBound, q1, A, B, K] using hout.2.2
  have hneg : diffRemThree eps eps' W t (S'.a t) =
      -(fun alpha => sepsMoment eps G alpha - sepsMoment eps' G alpha) := by
    funext alpha k eta
    rfl
  rw [hneg]
  exact hbase.neg

/-! ## Fourth family: the ordinary field against the differentiated cross-scale moment -/

noncomputable def diffRemFourBound (d : ℕ) (P : LDParameters d)
    (q0 t T M C_W gamma eps eps' : ℝ) : ℝ :=
  let A := fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M
  let B := fieldL2Const d (Nat.floor P.m) q0 C_W gamma * M
  let K := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  K * (peetreConst q0 * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
    * (crossScaleDtConst d P q0 * (1 + T) * regRemModulus d P q0 eps eps' * M))

theorem diffRemFour_estimate (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hmax : max eps eps' ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    XlowEstimate P q0 (diffRemFour eps eps' W t (S'.a t))
      (diffRemFourBound d P q0 t T M C_W gamma eps eps') := by
  classical
  let E := fieldCoeff eps W (S'.a t 0) t
  let c := sepsMoment eps (S'.a t) - sepsMoment eps' (S'.a t)
  let u := fun alpha => dtMoment t c alpha
  let G := fun alpha => shearDot t E (u alpha)
  let F := sepsMoment eps G
  let A := fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M
  let B := fieldL2Const d (Nat.floor P.m) q0 C_W gamma * M
  let K : ℝ := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  have ht0 : 0 ≤ t := ht.1
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  have hfin1 : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight (q0 + 1))
        (mixedCoeffUncurry (S'.a t alpha)) ≠ ⊤ := fun alpha halpha =>
    weightedCoeffSq_ne_top_of_exponent_le (q0_add_one_le_pmidOf q0 d) _
      (C'.hfin t htI alpha halpha).1
  have hS0 : xlowNorm P q0 (fun alpha => mixedCoeffUncurry (S'.a t alpha)) ≤ M :=
    le_trans (xlowNorm_mono_exponent P (by linarith) _ hfin1) (C'.hbound t ht)
  have hM0 : 0 ≤ M := le_trans (xlowNorm_nonneg P q0
    (fun alpha => mixedCoeffUncurry (S'.a t alpha))) hS0
  have hmode0 := fun j => reg_fieldModeBounds_at P C' C.heps t htI j
  have hfs0 : 0 ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
    fieldSumConst_nonneg (Pw := q0) (gamma := gamma) C.hq C.hCW (by
      rw [Nat.cast_zero]
      linarith [C.hq0.lt_of_dim, C.hgam])
  have hfl0 : 0 ≤ fieldL2Const d (Nat.floor P.m) q0 C_W gamma :=
    fieldL2Const_nonneg (Pw := q0) (gamma := gamma)
      d (Nat.floor P.m) C.hq C.hCW
  have hA0 : 0 ≤ A := mul_nonneg hfs0 hM0
  have hB0 : 0 ≤ B := mul_nonneg hfl0 hM0
  have hA : ∀ j : Fin d, (∑' l : LatticeVec d, ‖E l j‖) ≤ A := fun j =>
    (hmode0 j).2.1.trans (mul_le_mul_of_nonneg_left hS0 hfs0)
  have hB : ∀ j : Fin d,
      Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2) ≤ B :=
    fun j => (hmode0 j).2.2.2.trans (mul_le_mul_of_nonneg_left hS0 hfl0)
  have hsum : ∀ v : Fin d → MixedCoeffField d d, ShearSummable t E v :=
    fun v => shearSummable_reg C.heps W (S'.a t 0) t v
  have hdt := dtMoment_sepsMoment_sub_meas_fin_norm_of_class P C' C.heps hmax ht
  have hcmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (c alpha)) (coeffMeasure d d) := by
    intro alpha
    exact (aestronglyMeasurable_sepsMoment eps (S'.a t) alpha (S'.hmeas t)).sub
      (aestronglyMeasurable_sepsMoment eps' (S'.a t) alpha (S'.hmeas t))
  have hcfib : ∀ alpha k, AEStronglyMeasurable (c alpha k) volume := by
    intro alpha k
    exact (aestronglyMeasurable_sepsMoment_fibre eps (S'.a t) alpha k
      (fun beta => C'.hmeasfib t htI beta k)).sub
      (aestronglyMeasurable_sepsMoment_fibre eps' (S'.a t) alpha k
        (fun beta => C'.hmeasfib t htI beta k))
  have hufib : ∀ alpha j k, AEStronglyMeasurable (u alpha j k) volume :=
    fun alpha j k => aestronglyMeasurable_dtMoment_fibre t c alpha j k
      (hcfib alpha k) (hcfib _ k)
  have hufin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ j,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (u alpha j)) ≠ ⊤ :=
    fun alpha halpha j => (hdt.1 alpha halpha j).2.2
  have hGmeas : ∀ alpha,
      AEStronglyMeasurable (mixedCoeffUncurry (G alpha)) (coeffMeasure d d) :=
    fun alpha => aestronglyMeasurable_shearDot_coeffMeasure t E _
      (hufib alpha) (hsum _)
  have hGfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (G alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_shearDot_vector_ne_top P C.hq0 ht0 E _
      (fun j => (hmode0 j).1) (fun j => (hmode0 j).2.2.1)
      (hufib alpha) (hufin alpha halpha) (hsum _)
  have hFmeas : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry (F alpha)) (coeffMeasure d d) :=
    fun alpha _ => aestronglyMeasurable_sepsMoment eps G alpha hGmeas
  have hFfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (F alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact (sobolevNormQ_sepsMoment_le C.heps q0 G alpha hGmeas
      (fun delta _ => hGfin _ (Nonlinear.mem_multiIndexLeDeg_sub delta halpha))).1
  have hshear := xlowNorm_shearDot_le_of_field_bounds P C.hq0 ht0 E u
    (fun j => (hmode0 j).1) (fun j => (hmode0 j).2.2.1) hufib hufin
    (fun alpha _ => hsum (u alpha)) hB0 hA hB
  have houter := xlowNorm_sepsMoment_le P C.heps q0 G hGmeas hGfin
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _)
    (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have hhalf : (d : ℝ) / 2 < q0 := by linarith [C.hq0.lt_of_dim]
  have hphi0 : 0 ≤ peetreConst q0
      * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0) :=
    mul_nonneg (peetreConst_nonneg q0) (add_nonneg hA0 (mul_nonneg
      (mul_nonneg (Real.rpow_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (jbr_pos t).le) _) hB0)
      (latticeBracketConst_pos (d := d) (q := q0) hhalf).le))
  have huNorm : ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
        sobolevNormQ q0 (mixedCoeffUncurry (u alpha j))
      ≤ crossScaleDtConst d P q0 * (1 + T)
          * regRemModulus d P q0 eps eps' * M := by
    rw [Finset.sum_comm]
    simpa only [xlowNorm_def, u, c] using hdt.2
  have hGnorm : xlowNorm P q0 (fun alpha => mixedCoeffUncurry (G alpha))
      ≤ peetreConst q0 * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
        * (crossScaleDtConst d P q0 * (1 + T)
          * regRemModulus d P q0 eps eps' * M) := by
    calc
      _ ≤ peetreConst q0 * (A + (Real.sqrt 2 * jbr t) ^ q0 * B
          * latticeBracketConst d q0)
          * ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m), ∑ j : Fin d,
              sobolevNormQ q0 (mixedCoeffUncurry (u alpha j)) := by
        simpa only [G] using hshear
      _ ≤ _ := mul_le_mul_of_nonneg_left huNorm hphi0
  have hFnorm : xlowNorm P q0 (fun alpha => mixedCoeffUncurry (F alpha))
      ≤ diffRemFourBound d P q0 t T M C_W gamma eps eps' := by
    calc
      _ ≤ K * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (G alpha)) := by
        simpa only [F, K] using houter
      _ ≤ K * (peetreConst q0
          * (A + (Real.sqrt 2 * jbr t) ^ q0 * B * latticeBracketConst d q0)
          * (crossScaleDtConst d P q0 * (1 + T)
            * regRemModulus d P q0 eps eps' * M)) :=
        mul_le_mul_of_nonneg_left hGnorm hK0
      _ = _ := by simp only [diffRemFourBound, A, B, K]
  have hbase : XlowEstimate P q0 F
      (diffRemFourBound d P q0 t T M C_W gamma eps eps') := ⟨hFmeas, hFfin, hFnorm⟩
  have hneg : diffRemFour eps eps' W t (S'.a t) = -F := by
    funext alpha k eta
    rfl
  rw [hneg]
  exact hbase.neg

/-! ## Exact four-family assembly -/

noncomputable def diffRemRawBound (d : ℕ) (P : LDParameters d)
    (q0 t T M C_W gamma eps eps' : ℝ) : ℝ :=
  diffRemOneBound d P q0 T M C_W gamma eps eps'
    + diffRemTwoBound d P q0 t M C_W gamma eps eps'
    + diffRemThreeBound d P q0 t M C_W gamma eps eps'
    + diffRemFourBound d P q0 t T M C_W gamma eps eps'

/-- The time-free coefficient of a sheared product with field bounds `A` and `B`. -/
noncomputable def remFieldEnvelope (d : ℕ) (q A B : ℝ) : ℝ :=
  peetreConst q * (A + Real.sqrt 2 ^ q * B * latticeBracketConst d q)

theorem remFieldEnvelope_nonneg {q A B : ℝ} (hq : (d : ℝ) < q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ remFieldEnvelope d q A B := by
  rw [remFieldEnvelope]
  exact mul_nonneg (peetreConst_nonneg q) (add_nonneg hA
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hB)
      (latticeBracketConst_pos (by linarith)).le))

theorem remFieldPhi_le {q A B t : ℝ} (hq : (d : ℝ) < q)
    (ht : 0 ≤ t) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    peetreConst q * (A + (Real.sqrt 2 * jbr t) ^ q * B * latticeBracketConst d q)
      ≤ remFieldEnvelope d q A B * (1 + t) ^ q := by
  have hq0 : 0 ≤ q := le_trans (Nat.cast_nonneg d) hq.le
  have hp := sqrt_two_jbr_rpow_le (p := q) (r := q) ht hq0 le_rfl
  have hone := one_le_one_add_rpow ht hq0
  have hl := (latticeBracketConst_pos (by linarith : (d : ℝ) / 2 < q)).le
  have hinner :
    A + (Real.sqrt 2 * jbr t) ^ q * B * latticeBracketConst d q
        ≤ A * (1 + t) ^ q
          + (Real.sqrt 2 ^ q * B * latticeBracketConst d q) * (1 + t) ^ q := by
            exact add_le_add (by nlinarith) (by
              have := mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hp hB) hl
              nlinarith [Real.rpow_nonneg (Real.sqrt_nonneg 2) q])
  calc
    _ ≤ peetreConst q * (A * (1 + t) ^ q
          + (Real.sqrt 2 ^ q * B * latticeBracketConst d q) * (1 + t) ^ q) :=
      mul_le_mul_of_nonneg_left hinner (peetreConst_nonneg q)
    _ = remFieldEnvelope d q A B * (1 + t) ^ q := by
      rw [remFieldEnvelope]
      ring

theorem remFieldEnvelope_mul_right (d : ℕ) (q A B M : ℝ) :
    remFieldEnvelope d q (A * M) (B * M) = remFieldEnvelope d q A B * M := by
  rw [remFieldEnvelope, remFieldEnvelope]
  ring

/-- The scale-free field-difference amplitude, obtained by evaluating both scales at one. -/
noncomputable def regFieldDiffUnitAmp (d : ℕ) (P : LDParameters d)
    (q0 C_W gamma : ℝ) : ℝ := regFieldDiffAmp d P q0 C_W gamma 1 1

theorem regFieldDiffAmp_le_unit_mul_max (P : LDParameters d) {q0 C_W gamma eps eps' : ℝ}
    (hq : d < 2 * Nat.floor P.m) (hCW : 0 < C_W)
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1) :
    regFieldDiffAmp d P q0 C_W gamma eps eps'
      ≤ regFieldDiffUnitAmp d P q0 C_W gamma * max eps eps' := by
  have hqd : d < 2 * (d / 2 + 1) := by omega
  let x := max eps eps'
  have hx0 : 0 ≤ x := (lt_of_lt_of_le heps (le_max_left _ _)).le
  have he : eps ≤ x := le_max_left _ _
  have he' : eps' ≤ x := le_max_right _ _
  have he1 : eps ≤ 1 := he.trans hmax
  have he1' : eps' ≤ 1 := he'.trans hmax
  have ha : 1 ≤ pmidOf q0 d - q0 := by
    rw [pmidOf]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hpe : eps ^ (pmidOf q0 d - q0) ≤ x :=
    (Real.rpow_le_self_of_le_one heps.le he1 ha).trans he
  have hpe' : eps' ^ (pmidOf q0 d - q0) ≤ x :=
    (Real.rpow_le_self_of_le_one heps'.le he1' ha).trans he'
  have hheat := FunctionSpaces.heatMomentConst_pos d 0
  have hc0 := (Csup_pos d (d / 2 + 1) hqd 0 0 0).le
  have hcm := (Csup_pos d (d / 2 + 1) hqd 0 0 (pmidOf q0 d)).le
  have hcard0 : (0 : ℝ) ≤ ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ) := Nat.cast_nonneg _
  have hcard1 : (0 : ℝ) ≤ Real.sqrt
      ((multiIndexLeDeg d (d / 2 + 2)).card : ℝ) := Real.sqrt_nonneg _
  have hcard2 : (0 : ℝ) ≤ Real.sqrt
      ((multiIndexLeDeg d (d / 2 + 1)).card : ℝ) := Real.sqrt_nonneg _
  rw [regFieldDiffUnitAmp, regFieldDiffAmp, regFieldDiffAmp]
  have hfront : 0 ≤ C_W * 2 ^ (gamma / 2) :=
    mul_nonneg hCW.le (Real.rpow_nonneg (by norm_num) _)
  let c1 := FunctionSpaces.heatMomentConst d 0
      * Csup d (d / 2 + 1) 0 0 0
      * ↑(multiIndexLeDeg d (d / 2 + 1)).card * ↑d
      * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 2)).card
  let c2 := Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
      * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 1)).card
  have hc1 : 0 ≤ c1 := by dsimp [c1]; positivity
  have hc2 : 0 ≤ c2 := by dsimp [c2]; positivity
  have hfirst : FunctionSpaces.heatMomentConst d 0 * (eps + eps')
          * Csup d (d / 2 + 1) 0 0 0
          * ↑(multiIndexLeDeg d (d / 2 + 1)).card * ↑d
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 2)).card
      ≤ (FunctionSpaces.heatMomentConst d 0 * (1 + 1)
          * Csup d (d / 2 + 1) 0 0 0
          * ↑(multiIndexLeDeg d (d / 2 + 1)).card * ↑d
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 2)).card) * x := by
    have hes : eps + eps' ≤ (1 + 1) * x := by dsimp [x]; linarith
    calc
      _ = c1 * (eps + eps') := by dsimp [c1]; ring
      _ ≤ c1 * ((1 + 1) * x) := mul_le_mul_of_nonneg_left hes hc1
      _ = _ := by ring
  have hsecond : (eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0))
          * Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 1)).card
      ≤ ((1 ^ (pmidOf q0 d - q0) + 1 ^ (pmidOf q0 d - q0))
          * Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 1)).card) * x := by
    simp only [Real.one_rpow]
    have hs : eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0) ≤ 2 * x := by
      linarith
    calc
      _ = c2 * (eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0)) := by
        dsimp [c2]; ring
      _ ≤ c2 * (2 * x) := mul_le_mul_of_nonneg_left hs hc2
      _ = _ := by ring
  have hinner :
      FunctionSpaces.heatMomentConst d 0 * (eps + eps')
          * Csup d (d / 2 + 1) 0 0 0
          * ↑(multiIndexLeDeg d (d / 2 + 1)).card * ↑d
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 2)).card
        + (eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0))
          * Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 1)).card
      ≤ (FunctionSpaces.heatMomentConst d 0 * (1 + 1)
          * Csup d (d / 2 + 1) 0 0 0
          * ↑(multiIndexLeDeg d (d / 2 + 1)).card * ↑d
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 2)).card) * x
        + ((1 ^ (pmidOf q0 d - q0) + 1 ^ (pmidOf q0 d - q0))
          * Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 1)).card) * x :=
    add_le_add hfirst hsecond
  have hinner' :
      FunctionSpaces.heatMomentConst d 0 * (eps + eps')
          * Csup d (d / 2 + 1) 0 0 0
          * ↑(multiIndexLeDeg d (d / 2 + 1)).card * ↑d
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 2)).card
        + (eps ^ (pmidOf q0 d - q0) + eps' ^ (pmidOf q0 d - q0))
          * Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 1)).card
      ≤ (FunctionSpaces.heatMomentConst d 0 * (1 + 1)
          * Csup d (d / 2 + 1) 0 0 0
          * ↑(multiIndexLeDeg d (d / 2 + 1)).card * ↑d
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 2)).card
        + (1 ^ (pmidOf q0 d - q0) + 1 ^ (pmidOf q0 d - q0))
          * Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 1)).card) * x := by
    calc
      _ ≤ _ := hinner
      _ = _ := by ring
  calc
    _ ≤ (C_W * 2 ^ (gamma / 2)) *
        ((FunctionSpaces.heatMomentConst d 0 * (1 + 1)
          * Csup d (d / 2 + 1) 0 0 0 * ↑(multiIndexLeDeg d (d / 2 + 1)).card
          * ↑d * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 2)).card
        + (1 ^ (pmidOf q0 d - q0) + 1 ^ (pmidOf q0 d - q0))
          * Csup d (d / 2 + 1) 0 0 (pmidOf q0 d)
          * Real.sqrt ↑(multiIndexLeDeg d (d / 2 + 1)).card) * x) := by
      exact mul_le_mul_of_nonneg_left hinner' hfront
    _ = _ := by ring

/-- The final time- and scale-independent constant for item 22.  Its four summands correspond
exactly to `R1`--`R4`; `|M|` absorbs the second profile-size factor. -/
noncomputable def regRemConst (d : ℕ) (P : LDParameters d) (q0 M C_W gamma : ℝ)
    (_N : ℕ) : ℝ :=
  let K := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  let U := regFieldDiffUnitAmp d P q0 C_W gamma
  let EU := remFieldEnvelope d q0 (latticeBracketConst d q0 * U) U
  let E1 := remFieldEnvelope d (q0 + 1)
    (fieldSumConst d (Nat.floor P.m) 0 (pmidOf q0 d) C_W gamma)
    (fieldL2Const d (Nat.floor P.m) (pmidOf q0 d) C_W gamma)
  EU * uniqMomentCount d P * |M|
    + K * EU * uniqMomentCount d P * K * |M|
    + crossScaleMomentOneConst d (Nat.floor P.m) * E1 * uniqMomentCount d P * K * |M|
    + K * remFieldEnvelope d q0
        (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma)
        (fieldL2Const d (Nat.floor P.m) q0 C_W gamma)
      * crossScaleDtConst d P q0 * |M|

theorem regRemConst_nonneg (P : LDParameters d) {q0 M C_W gamma : ℝ} (N : ℕ)
    (hq : d < 2 * Nat.floor P.m) (hq0 : q0Admissible P q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma) :
    0 ≤ regRemConst d P q0 M C_W gamma N := by
  let K : ℝ := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  let U := regFieldDiffUnitAmp d P q0 C_W gamma
  have hK : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _)
    (Nonlinear.GammaConst_pos d (Nat.floor P.m)).le
  have hU : 0 ≤ U := regFieldDiffAmp_nonneg P hq hCW.le one_pos one_pos
  have hEU : 0 ≤ remFieldEnvelope d q0 (latticeBracketConst d q0 * U) U :=
    remFieldEnvelope_nonneg hq0.lt_of_dim
      (mul_nonneg (latticeBracketConst_pos (by linarith [hq0.lt_of_dim])).le hU) hU
  have hside : (d : ℝ) / 2 < pmidOf q0 d + gamma - ((0 : ℕ) : ℝ) := by
    rw [Nat.cast_zero, pmidOf]
    have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith [hq0.lt_of_dim]
  have hfsMid := fieldSumConst_nonneg hq hCW hside
  have hflMid := fieldL2Const_nonneg (Pw := pmidOf q0 d) (gamma := gamma)
    d (Nat.floor P.m) hq hCW
  have hE1 : 0 ≤ remFieldEnvelope d (q0 + 1)
      (fieldSumConst d (Nat.floor P.m) 0 (pmidOf q0 d) C_W gamma)
      (fieldL2Const d (Nat.floor P.m) (pmidOf q0 d) C_W gamma) :=
    remFieldEnvelope_nonneg (by linarith [hq0.lt_of_dim]) hfsMid hflMid
  have hfs0 : 0 ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
    fieldSumConst_nonneg hq hCW (by
      rw [Nat.cast_zero]
      linarith [hq0.lt_of_dim])
  have hfl0 := fieldL2Const_nonneg (Pw := q0) (gamma := gamma)
    d (Nat.floor P.m) hq hCW
  have hE0 : 0 ≤ remFieldEnvelope d q0
      (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma)
      (fieldL2Const d (Nat.floor P.m) q0 C_W gamma) :=
    remFieldEnvelope_nonneg hq0.lt_of_dim hfs0 hfl0
  rw [regRemConst]
  exact add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg hEU (uniqMomentCount_nonneg d P)) (abs_nonneg M))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hK hEU)
      (uniqMomentCount_nonneg d P)) hK) (abs_nonneg M)))
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (crossScaleMomentOneConst_nonneg d (Nat.floor P.m)) hE1)
      (uniqMomentCount_nonneg d P)) hK) (abs_nonneg M)))
    (mul_nonneg (mul_nonneg (mul_nonneg hK hE0)
      (crossScaleDtConst_nonneg d P q0)) (abs_nonneg M))

theorem diffRemRawBound_le (P : LDParameters d) {eps eps' : ℝ}
    {q0 T M C_W gamma : ℝ} {N : ℕ}
    (hq : d < 2 * Nat.floor P.m) (hq0 : q0Admissible P q0)
    (hCW : 0 < C_W) (hgam : 1 ≤ gamma)
    (heps : 0 < eps) (heps' : 0 < eps') (hmax : max eps eps' ≤ 1)
    (hM0 : 0 ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    diffRemRawBound d P q0 t T M C_W gamma eps eps'
      ≤ regRemConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2)
          * regRemModulus d P q0 eps eps' * M := by
  let x := max eps eps'
  let R := regRemModulus d P q0 eps eps'
  let TP := (1 + T) ^ (q0 + 2)
  let K : ℝ := ((Nonlinear.Nm d (Nat.floor P.m) : ℕ) : ℝ)
    * Nonlinear.GammaConst d (Nat.floor P.m)
  let U := regFieldDiffUnitAmp d P q0 C_W gamma
  let EU := remFieldEnvelope d q0 (latticeBracketConst d q0 * U) U
  let E1 := remFieldEnvelope d (q0 + 1)
    (fieldSumConst d (Nat.floor P.m) 0 (pmidOf q0 d) C_W gamma)
    (fieldL2Const d (Nat.floor P.m) (pmidOf q0 d) C_W gamma)
  let E0 := remFieldEnvelope d q0
    (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma)
    (fieldL2Const d (Nat.floor P.m) q0 C_W gamma)
  have ht0 := ht.1
  have hT0 : 0 ≤ T := ht0.trans ht.2
  have hMabs : M ≤ |M| := le_abs_self M
  have hR0 := (regRemModulus_pos d hq0 heps heps').le
  have hx0 : 0 ≤ x := by dsimp only [x]; exact (lt_of_lt_of_le heps (le_max_left _ _)).le
  have hxR : x ≤ R := by
    have hlin : max eps eps' ≤ jModulus P q0 (max eps eps') := by
      rw [jModulus]
      exact le_add_of_nonneg_right (Real.rpow_nonneg
        (lt_of_lt_of_le heps (le_max_left _ _)).le _)
    change max eps eps' ≤ regRemModulus d P q0 eps eps'
    rw [regRemModulus]
    have hv := varpi_nonneg d P (q0 := q0) (eps' := eps') heps
    have hs := sq_nonneg (max eps eps')
    linarith
  have hamp : regFieldDiffAmp d P q0 C_W gamma eps eps' ≤ U * R :=
    (regFieldDiffAmp_le_unit_mul_max P hq hCW heps heps' hmax).trans
      (mul_le_mul_of_nonneg_left hxR
        (regFieldDiffAmp_nonneg P hq hCW.le one_pos one_pos))
  have hq0n := hq0.pos.le
  have hq1n : 0 ≤ q0 + 1 := by linarith
  have hq2n : 0 ≤ q0 + 2 := by linarith
  have hq1d : (d : ℝ) < q0 + 1 := by linarith [hq0.lt_of_dim]
  have hK0 : 0 ≤ K := by
    dsimp only [K]
    exact mul_nonneg (Nat.cast_nonneg _) (Nonlinear.GammaConst_pos d _).le
  have hU0 : 0 ≤ U := regFieldDiffAmp_nonneg P hq hCW.le one_pos one_pos
  have hAmp0 : 0 ≤ regFieldDiffAmp d P q0 C_W gamma eps eps' :=
    regFieldDiffAmp_nonneg P hq hCW.le heps heps'
  have hEU0 : 0 ≤ EU := remFieldEnvelope_nonneg hq0.lt_of_dim
    (mul_nonneg (latticeBracketConst_pos (by linarith [hq0.lt_of_dim])).le hU0) hU0
  have hcount0 := uniqMomentCount_nonneg d P
  have htbase : 0 ≤ 1 + t := by linarith
  have hTbase : 0 ≤ 1 + T := by linarith
  have hbasele : 1 + t ≤ 1 + T := by linarith [ht.2]
  have hhalf : (d : ℝ) / 2 < q0 := by linarith [hq0.lt_of_dim]
  have htp0 : (1 + t) ^ q0 ≤ TP := by
    have hb := Real.rpow_le_rpow htbase hbasele hq0n
    exact hb.trans (by dsimp only [TP]; exact one_add_rpow_le_rpow hT0 (by linarith))
  have htp1 : (1 + t) ^ (q0 + 1) ≤ TP := by
    have hb := Real.rpow_le_rpow htbase hbasele hq1n
    exact hb.trans (by dsimp only [TP]; exact one_add_rpow_le_rpow hT0 (by linarith))
  have htp2 : (1 + t) ^ (q0 + 2) ≤ TP := by
    dsimp only [TP]
    exact Real.rpow_le_rpow htbase hbasele hq2n
  have htT1 : (1 + t) ^ q0 ≤ (1 + T) ^ (q0 + 1) := by
    have hb := Real.rpow_le_rpow htbase hbasele hq0n
    exact hb.trans (one_add_rpow_le_rpow hT0 (by linarith))
  have hTp0 : (1 + T) ^ q0 ≤ TP := by
    dsimp only [TP]
    exact one_add_rpow_le_rpow hT0 (by linarith)
  have hTp1 : (1 + T) ^ (q0 + 1) ≤ TP := by
    dsimp only [TP]
    exact one_add_rpow_le_rpow hT0 (by linarith)
  have hmul_t : (1 + t) ^ q0 * (1 + t) = (1 + t) ^ (q0 + 1) := by
    have hsp := Real.rpow_add (by linarith : 0 < 1 + t) q0 1
    rw [Real.rpow_one] at hsp
    exact hsp.symm
  have hmul_t1 : (1 + t) ^ (q0 + 1) * (1 + t) = (1 + t) ^ (q0 + 2) := by
    have hsp := Real.rpow_add (by linarith : 0 < 1 + t) (q0 + 1) 1
    rw [Real.rpow_one] at hsp
    have hadd : q0 + 1 + 1 = q0 + 2 := by ring
    rw [hadd] at hsp
    exact hsp.symm
  have hmul_T : (1 + T) ^ (q0 + 1) * (1 + T) = TP := by
    have hsp := Real.rpow_add (by linarith : 0 < 1 + T) (q0 + 1) 1
    rw [Real.rpow_one] at hsp
    have hadd : q0 + 1 + 1 = q0 + 2 := by ring
    rw [hadd] at hsp
    dsimp only [TP]
    exact hsp.symm
  have henvAmp :
      remFieldEnvelope d q0
          (latticeBracketConst d q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M))
          (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
        ≤ EU * R * M := by
    have hLM : regFieldDiffAmp d P q0 C_W gamma eps eps' * M ≤ U * R * M :=
      mul_le_mul_of_nonneg_right hamp hM0
    rw [remFieldEnvelope]
    calc
      _ ≤ peetreConst q0 *
          (latticeBracketConst d q0 * (U * R * M)
            + Real.sqrt 2 ^ q0 * (U * R * M) * latticeBracketConst d q0) := by
        exact mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hLM (latticeBracketConst_pos hhalf).le)
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hLM (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
            (latticeBracketConst_pos hhalf).le)) (peetreConst_nonneg q0)
      _ = EU * R * M := by
        dsimp only [EU, U]
        rw [remFieldEnvelope]
        ring
  have h1 : diffRemOneBound d P q0 T M C_W gamma eps eps'
      ≤ (EU * uniqMomentCount d P * |M|) * TP * R * M := by
    have hp := remFieldPhi_le hq0.lt_of_dim hT0
      (mul_nonneg (latticeBracketConst_pos hhalf).le
        (mul_nonneg hAmp0 hM0))
      (mul_nonneg hAmp0 hM0)
    rw [diffRemOneBound]
    calc
      _ ≤ remFieldEnvelope d q0
          (latticeBracketConst d q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M))
          (regFieldDiffAmp d P q0 C_W gamma eps eps' * M)
          * (1 + T) ^ q0 * (uniqMomentCount d P * M) := by
        exact mul_le_mul_of_nonneg_right hp
          (mul_nonneg (uniqMomentCount_nonneg d P) hM0)
      _ ≤ (EU * R * M) * TP * (uniqMomentCount d P * |M|) := by
        exact mul_le_mul (mul_le_mul henvAmp hTp0
          (Real.rpow_nonneg hTbase _) (mul_nonneg (mul_nonneg hEU0 hR0) hM0))
          (mul_le_mul_of_nonneg_left hMabs hcount0)
          (mul_nonneg hcount0 hM0)
          (mul_nonneg (mul_nonneg (mul_nonneg hEU0 hR0) hM0)
            (Real.rpow_nonneg hTbase _))
      _ = _ := by ring
  have h2 : diffRemTwoBound d P q0 t M C_W gamma eps eps'
      ≤ (K * EU * uniqMomentCount d P * K * |M|) * TP * R * M := by
    rw [diffRemTwoBound]
    have hp := remFieldPhi_le hq0.lt_of_dim ht0
      (mul_nonneg (latticeBracketConst_pos hhalf).le
        (mul_nonneg hAmp0 hM0))
      (mul_nonneg hAmp0 hM0)
    have hphi : peetreConst q0 *
          (latticeBracketConst d q0 * (regFieldDiffAmp d P q0 C_W gamma eps eps' * M) +
            (Real.sqrt 2 * jbr t) ^ q0 *
              (regFieldDiffAmp d P q0 C_W gamma eps eps' * M) * latticeBracketConst d q0)
        ≤ EU * R * M * (1 + t) ^ q0 := by
      exact hp.trans (mul_le_mul_of_nonneg_right henvAmp (Real.rpow_nonneg htbase _))
    have htail0 : 0 ≤ (1 + t) * uniqMomentCount d P * (K * M) :=
      mul_nonneg (mul_nonneg htbase hcount0) (mul_nonneg hK0 hM0)
    calc
      _ ≤ K * (EU * R * M * (1 + t) ^ q0)
          * ((1 + t) * uniqMomentCount d P * (K * M)) := by
        have hh := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hphi htail0) hK0
        simpa only [K, mul_assoc] using hh
      _ = K * EU * uniqMomentCount d P * K * M * (1 + t) ^ (q0 + 1) * R * M := by
        rw [← hmul_t]
        ring
      _ ≤ _ := by
        have hc0 : 0 ≤ K * EU * uniqMomentCount d P * K :=
          mul_nonneg (mul_nonneg (mul_nonneg hK0 hEU0) hcount0) hK0
        have hcM : K * EU * uniqMomentCount d P * K * M ≤
            K * EU * uniqMomentCount d P * K * |M| :=
          mul_le_mul_of_nonneg_left hMabs hc0
        have hct := mul_le_mul hcM htp1
          (Real.rpow_nonneg htbase _) (mul_nonneg hc0 (abs_nonneg M))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hct hR0) hM0
  have h3 : diffRemThreeBound d P q0 t M C_W gamma eps eps'
      ≤ (crossScaleMomentOneConst d (Nat.floor P.m) * E1
          * uniqMomentCount d P * K * |M|) * TP * R * M := by
    rw [diffRemThreeBound]
    have hfsMid : 0 ≤ fieldSumConst d (Nat.floor P.m) 0 (pmidOf q0 d) C_W gamma :=
      fieldSumConst_nonneg hq hCW (by
        rw [Nat.cast_zero, pmidOf]
        have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        linarith [hq0.lt_of_dim])
    have hflMid := fieldL2Const_nonneg (Pw := pmidOf q0 d) (gamma := gamma)
      d (Nat.floor P.m) hq hCW
    have hp := remFieldPhi_le hq1d ht0 (mul_nonneg hfsMid hM0) (mul_nonneg hflMid hM0)
    have hc0 := crossScaleMomentOneConst_nonneg d (Nat.floor P.m)
    have hE10 : 0 ≤ E1 := remFieldEnvelope_nonneg hq1d hfsMid hflMid
    calc
      _ ≤ crossScaleMomentOneConst d (Nat.floor P.m) * x
          * (E1 * M * (1 + t) ^ (q0 + 2))
          * (uniqMomentCount d P * K * M) := by
        have hp' : peetreConst (q0 + 1) *
              (fieldSumConst d (Nat.floor P.m) 0 (pmidOf q0 d) C_W gamma * M
                + (Real.sqrt 2 * jbr t) ^ (q0 + 1)
                  * (fieldL2Const d (Nat.floor P.m) (pmidOf q0 d) C_W gamma * M)
                  * latticeBracketConst d (q0 + 1))
            ≤ E1 * M * (1 + t) ^ (q0 + 1) := by
          rw [← remFieldEnvelope_mul_right]
          simpa only [E1, add_assoc] using hp
        have htail0 : 0 ≤ (1 + t) * uniqMomentCount d P * (K * M) :=
          mul_nonneg (mul_nonneg (by linarith) hcount0) (mul_nonneg hK0 hM0)
        have hh := mul_le_mul_of_nonneg_right hp' htail0
        have hhc := mul_le_mul_of_nonneg_left hh (mul_nonneg hc0 hx0)
        calc
          _ ≤ crossScaleMomentOneConst d (Nat.floor P.m) * x *
              ((E1 * M * (1 + t) ^ (q0 + 1)) *
                ((1 + t) * uniqMomentCount d P * (K * M))) := by
            simpa only [x, K, mul_assoc] using hhc
          _ = crossScaleMomentOneConst d (Nat.floor P.m) * x
              * (E1 * M * (1 + t) ^ (q0 + 2))
              * (uniqMomentCount d P * K * M) := by
            rw [← hmul_t1]
            ring
      _ ≤ crossScaleMomentOneConst d (Nat.floor P.m) * R
          * (E1 * M * TP) * (uniqMomentCount d P * K * |M|) := by gcongr
      _ = _ := by ring
  have h4 : diffRemFourBound d P q0 t T M C_W gamma eps eps'
      ≤ (K * E0 * crossScaleDtConst d P q0 * |M|) * TP * R * M := by
    rw [diffRemFourBound]
    have hfs0 : 0 ≤ fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma :=
      fieldSumConst_nonneg hq hCW (by rw [Nat.cast_zero]; linarith [hq0.lt_of_dim])
    have hfl0 := fieldL2Const_nonneg (Pw := q0) (gamma := gamma)
      d (Nat.floor P.m) hq hCW
    have hp := remFieldPhi_le hq0.lt_of_dim ht0 (mul_nonneg hfs0 hM0) (mul_nonneg hfl0 hM0)
    have hdt0 := crossScaleDtConst_nonneg d P q0
    have hE00 : 0 ≤ E0 := remFieldEnvelope_nonneg hq0.lt_of_dim hfs0 hfl0
    calc
      _ ≤ K * (E0 * M * (1 + t) ^ q0)
          * (crossScaleDtConst d P q0 * (1 + T) * R * M) := by
        have hp' : peetreConst q0 *
              (fieldSumConst d (Nat.floor P.m) 0 q0 C_W gamma * M
                + (Real.sqrt 2 * jbr t) ^ q0
                  * (fieldL2Const d (Nat.floor P.m) q0 C_W gamma * M)
                  * latticeBracketConst d q0)
            ≤ E0 * M * (1 + t) ^ q0 := by
          rw [← remFieldEnvelope_mul_right]
          simpa only [E0] using hp
        have htail0 : 0 ≤ crossScaleDtConst d P q0 * (1 + T) * R * M :=
          mul_nonneg (mul_nonneg (mul_nonneg hdt0 (by linarith)) hR0) hM0
        have hh := mul_le_mul_of_nonneg_right hp' htail0
        have hhc := mul_le_mul_of_nonneg_left hh hK0
        simpa only [K, R, mul_assoc] using hhc
      _ ≤ K * (E0 * M * (1 + T) ^ (q0 + 1))
          * (crossScaleDtConst d P q0 * (1 + T) * R * M) := by
        have htime := mul_le_mul_of_nonneg_left htT1 (mul_nonneg hE00 hM0)
        have htail0 : 0 ≤ crossScaleDtConst d P q0 * (1 + T) * R * M :=
          mul_nonneg (mul_nonneg (mul_nonneg hdt0 (by linarith)) hR0) hM0
        have hh := mul_le_mul_of_nonneg_right htime htail0
        have hhc := mul_le_mul_of_nonneg_left hh hK0
        simpa only [K, R, mul_assoc] using hhc
      _ = K * E0 * crossScaleDtConst d P q0 * M * TP * R * M := by
        rw [← hmul_T]
        ring
      _ ≤ _ := by gcongr
  rw [diffRemRawBound, regRemConst]
  change diffRemOneBound d P q0 T M C_W gamma eps eps' +
      diffRemTwoBound d P q0 t M C_W gamma eps eps' +
      diffRemThreeBound d P q0 t M C_W gamma eps eps' +
      diffRemFourBound d P q0 t T M C_W gamma eps eps' ≤
    ((EU * uniqMomentCount d P * |M| +
      K * EU * uniqMomentCount d P * K * |M| +
      crossScaleMomentOneConst d (Nat.floor P.m) * E1 *
        uniqMomentCount d P * K * |M| +
      K * E0 * crossScaleDtConst d P q0 * |M|) * TP * R * M)
  nlinarith [h1, h2, h3, h4]

theorem diffRemMoment_estimate_raw (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hmax : max eps eps' ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    XlowEstimate P q0
      (fun alpha => diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha)
      (diffRemRawBound d P q0 t T M C_W gamma eps eps') := by
  have h1 := diffRemOne_estimate P C C' hmax ht
  have h2 := diffRemTwo_estimate P C C' hmax ht
  have h3 := diffRemThree_estimate P C C' hmax ht
  have h4 := diffRemFour_estimate P C C' hmax ht
  have h := ((h1.add h2).add h3).add h4
  have heq : (fun alpha => diffRemMoment eps eps' W t (S'.a t)
      (gradVCoeff S.f0 alpha) alpha) =
      (fun alpha => diffRemOne eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha)
        + diffRemTwo eps eps' W t (S'.a t)
        + diffRemThree eps eps' W t (S'.a t) + diffRemFour eps eps' W t (S'.a t) := by
    funext alpha
    exact congrFun (diffRemMoment_eq_four eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha)) alpha
  rw [heq]
  exact h

theorem diffRemMoment_meas_fin (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hmax : max eps eps' ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    (∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      AEStronglyMeasurable (mixedCoeffUncurry
        (diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha))
        (coeffMeasure d d))
      ∧ ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
        weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry
          (diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha)) ≠ ⊤ := by
  have h := diffRemMoment_estimate_raw P C C' hmax ht
  exact ⟨h.meas, h.fin⟩

theorem xlowNorm_diffRemMoment_le (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hmax : max eps eps' ≤ 1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    xlowNorm P q0 (fun alpha => mixedCoeffUncurry
      (diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha))
      ≤ regRemConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2)
          * regRemModulus d P q0 eps eps' * M := by
  have hM0 : 0 ≤ M := le_trans
    (xlowNorm_nonneg P (q0 + 1) (fun alpha => mixedCoeffUncurry (S'.a t alpha)))
    (C'.hbound t ht)
  exact (diffRemMoment_estimate_raw P C C' hmax ht).norm_le.trans
    (diffRemRawBound_le P C.hq C.hq0 C.hCW C.hgam C.heps C'.heps hmax hM0 ht)

private theorem rem_memLp_sobolevMulCoeff (q : ℝ) (a : MixedCoeffField d d)
    (hm : AEStronglyMeasurable (mixedCoeffUncurry a) (coeffMeasure d d))
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry a) ≠ ⊤) :
    MemLp (mixedCoeffUncurry (sobolevMulCoeff q a)) 2 (coeffMeasure d d) := by
  have hofReal : AEStronglyMeasurable
      (fun p : CoeffIndex d d => ((mixedBracket p.1 p.2 ^ q : ℝ) : ℂ)) (coeffMeasure d d) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      (measurable_weight_uncurry (measurable_sobolevWeight q)).aestronglyMeasurable
  have hmul : AEStronglyMeasurable (mixedCoeffUncurry (sobolevMulCoeff q a))
      (coeffMeasure d d) := hofReal.mul hm
  refine memLp_coeffMeasure_of_tsum_lintegral_lt_top hmul ?_
  have heq : ∀ k : LatticeVec d,
      (∫⁻ η : EuclideanSpace ℝ (Fin d),
          ‖mixedCoeffUncurry (sobolevMulCoeff q a) (k, η)‖ₑ ^ 2)
        = ∫⁻ η : EuclideanSpace ℝ (Fin d),
            ENNReal.ofReal (sobolevWeight q k η) ^ 2 * ‖mixedCoeffUncurry a (k, η)‖ₑ ^ 2 := by
    intro k
    refine lintegral_congr fun η => ?_
    rw [mixedCoeffUncurry_apply, sobolevMulCoeff_apply, enorm_mul,
      Nonlinear.enorm_ofReal_of_nonneg (Real.rpow_nonneg (mixedBracket_nonneg k η) q),
      sobolevWeight_apply, mixedCoeffUncurry_apply, mul_pow]
  rw [tsum_congr heq]
  exact hfin

/-- Item 22's combined pairing seam follows from the four-term remainder estimate. -/
theorem regRemainderInput_of_class (P : LDParameters d) {eps eps' : ℝ}
    {W : LatticeVec d → ℂ} {q0 T M C_W gamma CRem : ℝ} {N : ℕ}
    {S : RegProfileSolution P eps W} {S' : RegProfileSolution P eps' W}
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (hmax : max eps eps' ≤ 1)
    (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem) :
    RegRemainderInput P W q0 T M CRem S S' := by
  classical
  intro t ht
  have htI : t ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ht.1
  let D : (Fin d → ℕ) → MixedCoeffField d d := S.a t - S'.a t
  let L : (Fin d → ℕ) → MixedCoeffField d d := fun alpha =>
    diffLinMoment eps W t (S.a t) (S'.a t) (gradVCoeff S.f0 alpha) alpha
  let Rm : (Fin d → ℕ) → MixedCoeffField d d := fun alpha =>
    diffRemMoment eps eps' W t (S'.a t) (gradVCoeff S.f0 alpha) alpha
  have hM0 : 0 ≤ M := le_trans
    (xlowNorm_nonneg P (q0 + 1) (fun alpha => mixedCoeffUncurry (S'.a t alpha)))
    (C'.hbound t ht)
  have hDmeas : ∀ alpha, AEStronglyMeasurable (mixedCoeffUncurry (D alpha))
      (coeffMeasure d d) := fun alpha => (S.hmeas t alpha).sub (S'.hmeas t alpha)
  have hDfin : ∀ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (D alpha)) ≠ ⊤ := by
    intro alpha halpha
    exact weightedCoeffSq_sub_ne_top (measurable_sobolevWeight q0)
      (S.hmeas t alpha) (S'.hmeas t alpha)
      (C.hfin_zero_lin htI halpha) (C'.hfin_zero_lin htI halpha)
  have hLin := diffLinMoment_meas_fin P C C' ht
  have hRem := diffRemMoment_meas_fin P C C' hmax ht
  have hsplit :
      (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing (sobolevMulCoeff q0 (D alpha))
            (sobolevMulCoeff q0 (L alpha + Rm alpha))).re)
        = (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            2 * (coeffPairing (sobolevMulCoeff q0 (D alpha))
              (sobolevMulCoeff q0 (L alpha))).re)
          + ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
            2 * (coeffPairing (sobolevMulCoeff q0 (D alpha))
              (sobolevMulCoeff q0 (Rm alpha))).re := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro alpha halpha
    have hMa := rem_memLp_sobolevMulCoeff q0 (D alpha) (hDmeas alpha) (hDfin alpha halpha)
    have hML := rem_memLp_sobolevMulCoeff q0 (L alpha) (hLin.1 alpha halpha)
      (hLin.2 alpha halpha)
    have hMR := rem_memLp_sobolevMulCoeff q0 (Rm alpha) (hRem.1 alpha halpha)
      (hRem.2 alpha halpha)
    rw [sobolevMulCoeff_add, coeffPairing_add_right_l2 hMa hML hMR, Complex.add_re]
    ring
  have hpair :
      (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing (sobolevMulCoeff q0 (D alpha))
            (sobolevMulCoeff q0 (Rm alpha))).re)
        ≤ 2 * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (D alpha))
            * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (Rm alpha)) := by
    have hs : (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (D alpha)) *
            sobolevNormQ q0 (mixedCoeffUncurry (Rm alpha)))
        ≤ xlowNorm P q0 (fun alpha => mixedCoeffUncurry (D alpha)) *
            xlowNorm P q0 (fun alpha => mixedCoeffUncurry (Rm alpha)) := by
      rw [xlowNorm_def, xlowNorm_def]
      exact sum_mul_le_sum_mul_sum _ _ _
        (fun alpha _ => sobolevNormQ_nonneg q0 (mixedCoeffUncurry (D alpha)))
        (fun alpha _ => sobolevNormQ_nonneg q0 (mixedCoeffUncurry (Rm alpha)))
    calc
      _ ≤ ∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (sobolevNormQ q0 (mixedCoeffUncurry (D alpha)) *
            sobolevNormQ q0 (mixedCoeffUncurry (Rm alpha))) := by
        apply Finset.sum_le_sum
        intro alpha halpha
        have hp := abs_re_coeffPairing_sobolev_le q0 (D alpha) (Rm alpha)
          (hDmeas alpha) (hRem.1 alpha halpha) (hDfin alpha halpha) (hRem.2 alpha halpha)
        nlinarith [le_abs_self ((coeffPairing (sobolevMulCoeff q0 (D alpha))
          (sobolevMulCoeff q0 (Rm alpha))).re)]
      _ = 2 * (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          sobolevNormQ q0 (mixedCoeffUncurry (D alpha)) *
            sobolevNormQ q0 (mixedCoeffUncurry (Rm alpha))) := by
        rw [Finset.mul_sum]
      _ ≤ 2 * (xlowNorm P q0 (fun alpha => mixedCoeffUncurry (D alpha)) *
            xlowNorm P q0 (fun alpha => mixedCoeffUncurry (Rm alpha))) :=
        mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  have hRemNorm := xlowNorm_diffRemMoment_le P C C' hmax ht
  have hpow0 : 0 ≤ (1 + T) ^ (q0 + 2) := Real.rpow_nonneg (by linarith [ht.1, ht.2]) _
  have hmod0 := (regRemModulus_pos d C.hq0 C.heps C'.heps).le
  have hfactor0 : 0 ≤ (1 + T) ^ (q0 + 2) * regRemModulus d P q0 eps eps' * M :=
    mul_nonneg (mul_nonneg hpow0 hmod0) hM0
  have hRemTarget : xlowNorm P q0 (fun alpha => mixedCoeffUncurry (Rm alpha)) ≤
      CRem * (1 + T) ^ (q0 + 2) * regRemModulus d P q0 eps eps' * M := by
    exact hRemNorm.trans (by
      have hh := mul_le_mul_of_nonneg_right hconst hfactor0
      simpa only [Rm, mul_assoc] using hh)
  have hX0 := xlowNorm_nonneg P q0 (fun alpha => mixedCoeffUncurry (D alpha))
  calc
    _ = (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing (sobolevMulCoeff q0 (D alpha))
            (sobolevMulCoeff q0 (L alpha))).re)
        + (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing (sobolevMulCoeff q0 (D alpha))
            (sobolevMulCoeff q0 (Rm alpha))).re) := by
      simpa only [D, L, Rm] using hsplit
    _ ≤ (∑ alpha ∈ multiIndexLeDeg d (Nat.floor P.m),
          2 * (coeffPairing (sobolevMulCoeff q0 (D alpha))
            (sobolevMulCoeff q0 (L alpha))).re)
        + 2 * xlowNorm P q0 (fun alpha => mixedCoeffUncurry (D alpha)) *
          (CRem * (1 + T) ^ (q0 + 2) * regRemModulus d P q0 eps eps' * M) := by
      have hb := hpair.trans
        (mul_le_mul_of_nonneg_left hRemTarget (mul_nonneg (by norm_num) hX0))
      nlinarith
    _ = _ := by rfl

end

end Limit

end LandauDamping
