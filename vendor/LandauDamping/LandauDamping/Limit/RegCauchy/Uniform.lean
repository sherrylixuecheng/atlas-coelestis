import LandauDamping.Limit.RegCauchy.Tendsto

/-!
# P15 Layer E — a horizon-uniform reading of regularized Cauchy stability

`reg_cauchy_stability` is already uniform except for the last scalar occurrence of time in
`gronwallBound`.  Coarsening that expression at the horizon produces one majorant valid for every
`t ∈ [0,T]`; this is the estimate the complete `C([0,T];X_low)` argument consumes.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-- The single scalar majorant for the regularized difference on a whole time horizon. -/
noncomputable def regCauchyUniformBound (P : LDParameters d) (q0 T M C_W gamma CRem : ℝ)
    (N : ℕ) {eps eps' : ℝ} {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W) : ℝ :=
  let card : ℝ := (multiIndexLeDeg d (Nat.floor P.m)).card
  let K : ℝ := cauchyGronRate P
    (regLinConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2))
  let R : ℝ := CRem * (1 + T) ^ (q0 + 2) * regRemModulus d P q0 eps eps' * M
  Real.sqrt card * Real.sqrt
    ((sqXlow P q0 (S.a 0 - S'.a 0) + card * R ^ 2 * T) * Real.exp (K * T))

/-- `reg_cauchy_stability`, made uniform over the full compact horizon. -/
theorem reg_cauchy_uniform (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {eps eps' : ℝ}
    {W : LatticeVec d → ℂ}
    (S : RegProfileSolution P eps W) (S' : RegProfileSolution P eps' W)
    (C : RegClass P eps W q0 T M C_W gamma N S)
    (C' : RegClass P eps' W q0 T M C_W gamma N S')
    (L : RegDiffLicense P W q0 T S S')
    (hf0 : S.f0 = S'.f0) (hT0 : 0 ≤ T) (hmax : max eps eps' ≤ 1)
    (hconst : regRemConst d P q0 M C_W gamma N ≤ CRem)
    (henergy : RegEnergyInput P W q0 T S S') :
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      xlowNorm P q0
          (fun alpha => mixedCoeffUncurry ((S.a t - S'.a t) alpha))
        ≤ regCauchyUniformBound P q0 T M C_W gamma CRem N S S' := by
  classical
  intro t ht
  let card : ℝ := (multiIndexLeDeg d (Nat.floor P.m)).card
  let K : ℝ := cauchyGronRate P
    (regLinConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2))
  let R : ℝ := CRem * (1 + T) ^ (q0 + 2) * regRemModulus d P q0 eps eps' * M
  let delta : ℝ := sqXlow P q0 (S.a 0 - S'.a 0)
  have hzero : (0 : ℝ) ∈ Set.Icc (0 : ℝ) T := ⟨le_rfl, hT0⟩
  have hM0 : 0 ≤ M :=
    (xlowNorm_nonneg P (q0 + 1)
      (fun alpha => mixedCoeffUncurry (S.a 0 alpha))).trans (C.hbound 0 hzero)
  have hCRem : 0 ≤ CRem :=
    (regRemConst_nonneg P N C.hq C.hq0 C.hCW C.hgam).trans hconst
  have hpow0 : 0 ≤ (1 + T) ^ (q0 + 2) := Real.rpow_nonneg (by linarith) _
  have hlin0 : 0 ≤ regLinConst d P q0 M C_W gamma N :=
    regLinConst_nonneg d P C.hq C.hq0 C.hN C.hCW C.hgam hM0
  have hK0 : 0 ≤ K := by
    dsimp [K]
    exact (cauchyGronRate_pos P (mul_nonneg hlin0 hpow0)).le
  have hmod0 : 0 ≤ regRemModulus d P q0 eps eps' :=
    (regRemModulus_pos d C.hq0 C.heps C'.heps).le
  have hR0 : 0 ≤ R := by
    dsimp [R]
    exact mul_nonneg (mul_nonneg (mul_nonneg hCRem hpow0) hmod0) hM0
  have hcard0 : 0 ≤ card := by
    dsimp [card]
    positivity
  have hdelta0 : 0 ≤ delta := sqXlow_nonneg P q0 _
  have hforce0 : 0 ≤ card * R ^ 2 := mul_nonneg hcard0 (sq_nonneg R)
  have hstable := reg_cauchy_stability P S S' C C' L hf0 hT0 hmax hconst henergy t ht
  have hgron : gronwallBound delta K (card * R ^ 2) t
      ≤ (delta + card * R ^ 2 * t) * Real.exp (K * t) :=
    gronwallBound_le_mul_exp hdelta0 hK0 hforce0 ht.1
  have hlin : delta + card * R ^ 2 * t ≤ delta + card * R ^ 2 * T := by
    nlinarith [mul_le_mul_of_nonneg_left ht.2 hforce0]
  have hexp : Real.exp (K * t) ≤ Real.exp (K * T) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK0)
  have hbase0 : 0 ≤ delta + card * R ^ 2 * t :=
    add_nonneg hdelta0 (mul_nonneg hforce0 ht.1)
  have hbaseT0 : 0 ≤ delta + card * R ^ 2 * T := hbase0.trans hlin
  have hunif : gronwallBound delta K (card * R ^ 2) t
      ≤ (delta + card * R ^ 2 * T) * Real.exp (K * T) := by
    exact hgron.trans (mul_le_mul hlin hexp (Real.exp_pos _).le hbaseT0)
  have hsqrt := Real.sqrt_le_sqrt hunif
  have hmul := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg card)
  simpa only [card, K, R, delta, regCauchyUniformBound] using hstable.trans hmul

/-- The horizon-uniform scalar majorant vanishes with the two positive scales. -/
theorem regCauchyUniformBound_tendsto (P : LDParameters d)
    {q0 T M C_W gamma CRem : ℝ} {N : ℕ} {W : LatticeVec d → ℂ}
    (S : ∀ eps : ℝ, RegProfileSolution P eps W)
    (C : ∀ eps : ℝ, 0 < eps → RegClass P eps W q0 T M C_W gamma N (S eps))
    (hdata : Filter.Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)))
      (nhdsWithin (0, 0) positiveScalePairs) (nhds 0)) :
    Filter.Tendsto
      (fun p : ℝ × ℝ =>
        regCauchyUniformBound P q0 T M C_W gamma CRem N (S p.1) (S p.2))
      (nhdsWithin (0, 0) positiveScalePairs) (nhds 0) := by
  let l : Filter (ℝ × ℝ) := nhdsWithin (0, 0) positiveScalePairs
  let card : ℝ := (multiIndexLeDeg d (Nat.floor P.m)).card
  let K : ℝ := cauchyGronRate P
    (regLinConst d P q0 M C_W gamma N * (1 + T) ^ (q0 + 2))
  let R : ℝ × ℝ → ℝ := fun p =>
    CRem * (1 + T) ^ (q0 + 2) * regRemModulus d P q0 p.1 p.2 * M
  let delta : ℝ × ℝ → ℝ := fun p => sqXlow P q0 ((S p.1).a 0 - (S p.2).a 0)
  have hsqdata : Filter.Tendsto
      (fun p : ℝ × ℝ => xlowNorm P q0
        (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)) ^ 2)
      l (nhds 0) := by
    simpa [l] using hdata.pow 2
  have hdelta : Filter.Tendsto delta l (nhds 0) := by
    refine squeeze_zero' (g := fun p : ℝ × ℝ => xlowNorm P q0
      (fun alpha => mixedCoeffUncurry ((S p.1).a 0 alpha - (S p.2).a 0 alpha)) ^ 2)
      (Filter.Eventually.of_forall fun p => sqXlow_nonneg P q0 ((S p.1).a 0 - (S p.2).a 0))
      (Filter.Eventually.of_forall fun p => ?_) ?_
    · exact sqXlow_le_sq_xlowNorm P q0 ((S p.1).a 0 - (S p.2).a 0)
    · exact hsqdata
  have hq0 : q0Admissible P q0 := (C 1 zero_lt_one).hq0
  have hmod : Filter.Tendsto
      (fun p : ℝ × ℝ => regRemModulus d P q0 p.1 p.2) l (nhds 0) := by
    simpa [l] using regRemModulus_tendsto d P hq0
  have hR : Filter.Tendsto R l (nhds 0) := by
    simpa [R, mul_assoc, mul_left_comm, mul_comm] using
      hmod.const_mul (CRem * (1 + T) ^ (q0 + 2) * M)
  have hinside : Filter.Tendsto
      (fun p => (delta p + card * (R p) ^ 2 * T) * Real.exp (K * T)) l (nhds 0) := by
    have hforce : Filter.Tendsto (fun p => card * (R p) ^ 2 * T) l (nhds 0) := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (hR.pow 2).const_mul card |>.const_mul T
    simpa [mul_comm] using (hdelta.add hforce).const_mul (Real.exp (K * T))
  have hsqrt : Filter.Tendsto
      (fun p => Real.sqrt ((delta p + card * (R p) ^ 2 * T) * Real.exp (K * T)))
      l (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hinside
  simpa [regCauchyUniformBound, card, K, R, delta, l] using
    hsqrt.const_mul (Real.sqrt card)

end

end Limit

end LandauDamping
