import LandauDamping.Physical.CoeffJointContinuity
import LandauDamping.Physical.ProfileDeriv
import LandauDamping.Limit.EpsilonLimit.PointwiseLinear

/-!
# The profile equation's right-hand side is continuous in time, at a competitor

`Limit.PhysicalCompetitor.physCompetitorFamily_sub_eq_intervalIntegral` writes the competitor's
coefficient as the integral of `ψ_α`.  Turning that into `HasDerivAt` — the second half of the
fundamental theorem of calculus — needs `ψ_α` continuous, and that is what this module proves.

The argument is the one the constructed side already uses
(`Limit.EpsilonLimitEquationSetup.continuousOn_rhsFamily_time`), re-run under **polynomial** decay
instead of Gevrey decay:

* the **background** term collapses to a finite `j`-sum, because the equilibrium's family is
  supported on the zero mode (`Limit.shearDot_gradVCoeff_of_homogeneous`);
* the **quadratic** term is a lattice series whose majorant is time-free — the field coefficient's
  termwise bound `C_W·A·⟨l⟩^{-2(d+1)}` is uniform in the shear parameter, and the streaming symbol
  is `l`-independent by `Nonlinear.dtSymbol_shift` — so `tendstoUniformlyOn_tsum` converts termwise
  continuity into continuity of the sum.

Every termwise continuity is an evaluation of the coefficient field at a moving point, and those
are exactly `Physical/CoeffJointContinuity.lean`'s three statements.

## Regime

Every `d`, `K`, `L`, `α` with `2 ≤ K`, the class floors `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L`,
`d < 2(L − |α|)` and the same for `α − e_j`; the open horizon `(0, T)`; every `k`, `η`.  The
kernel hypothesis is `cleanLD.tex`'s own `|Ŵ(k)| ≤ C_w|k|^{-2}`.  No smallness, no Gevrey,
no `ε`.

## Fidelity

Helpers; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The equilibrium family -/

/-- The Schwartz equilibrium's velocity-moment family is supported on the zero mode. -/
theorem analyticMomentFamilyOfSchwartz_eq_zero_of_ne
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (beta : Fin d → ℕ) {m : LatticeVec d}
    (hm : m ≠ 0) (xi : EuclideanSpace ℝ (Fin d)) :
    analyticMomentFamilyOfSchwartz g beta m xi = 0 := by
  rw [analyticMomentFamilyOfSchwartz, momentFamilyOfProfile_apply, zeroModeIndicator_of_ne hm]
  simp

/-- Every fibre of the Schwartz equilibrium's family is continuous in the velocity frequency. -/
theorem continuous_analyticMomentFamilyOfSchwartz_freq
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (beta : Fin d → ℕ) (m : LatticeVec d) :
    Continuous fun xi : EuclideanSpace ℝ (Fin d) =>
      analyticMomentFamilyOfSchwartz g beta m xi := by
  have hcomp : Continuous fun xi : EuclideanSpace ℝ (Fin d) =>
      analyticMomentFamilyOfSchwartz g beta m (xToEuclidean (euclideanToX xi)) :=
    (contDiff_analyticMomentFamilyOfSchwartz g beta m).continuous.comp (piLpCLE d).continuous
  have hfun : (fun xi : EuclideanSpace ℝ (Fin d) =>
        analyticMomentFamilyOfSchwartz g beta m (xToEuclidean (euclideanToX xi)))
      = fun xi : EuclideanSpace ℝ (Fin d) => analyticMomentFamilyOfSchwartz g beta m xi := by
    funext xi
    rw [xToEuclidean_euclideanToX]
  rwa [hfun] at hcomp

/-! ## A uniform sup bound on the competitor's coefficient -/

/-- **The competitor's coefficient is bounded uniformly on the horizon and in the frequency.**

`‖a(t, m, ξ)‖ ≤ ν_d·(2π)^{-d/2}·C_β·M`, the `L¹` bound of the moment against the class norm
composed with the horizon-uniform class-norm bound.  Bound **before** the time and the frequency.

Regime: every `d`, `K`, `L`, `β` with `|β| ≤ L`, `d < 2(L − |β|)`; every horizon `0 ≤ T`. -/
theorem PhysicalCompetitor.exists_bound_norm_physCompetitorFamily {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hT0 : 0 ≤ T) {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      ∀ (m : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)),
        ‖physCompetitorFamily (physProfile f0 F t) β m xi‖ ≤ A := by
  classical
  obtain ⟨M, hM0, hM⟩ := H.exists_bound_physHkEllNorm_physProfile hT0
  obtain ⟨C, hC0, hC⟩ := exists_bound_integral_physMoment (d := d) (K := K) (L := L)
    (β := β) hβ hslack
  have hnu0 : (0 : ℝ) ≤ fourierModeNormalization d := fourierModeNormalization_nonneg d
  have hbc0 : (0 : ℝ) ≤ boxCoeffConst d := boxCoeffConst_nonneg d
  refine ⟨fourierModeNormalization d * boxCoeffConst d * (C * M), by positivity, ?_⟩
  intro t ht m xi
  have hmem : MemPhysHkEll K L (physProfile f0 F t) := H.memPhysHkEll_physProfile ht
  have hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial β p.2 * physProfile f0 F t p.1 p.2) (physProdMeasure d) :=
    integrable_physMoment_of_memPhysHkEll hβ hslack hmem
  refine (norm_physCompetitorFamily_le β hint m xi).trans ?_
  have hL1 : (∫ p, ‖CylinderFourier.velMonomial β p.2 * physProfile f0 F t p.1 p.2‖
      ∂(physProdMeasure d)) ≤ C * M := by
    have hcongr : (∫ p, ‖CylinderFourier.velMonomial β p.2 * physProfile f0 F t p.1 p.2‖
        ∂(physProdMeasure d))
        = ∫ p, ‖physMoment β (physProfile f0 F t) p‖ ∂(physProdMeasure d) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only
      rw [physMoment_apply]
    rw [hcongr]
    exact (hC (physProfile f0 F t) hmem).trans (mul_le_mul_of_nonneg_left (hM t ht) hC0)
  calc fourierModeNormalization d * boxCoeffConst d
        * ∫ p, ‖CylinderFourier.velMonomial β p.2 * physProfile f0 F t p.1 p.2‖
            ∂(physProdMeasure d)
      ≤ fourierModeNormalization d * boxCoeffConst d * (C * M) :=
        mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ = fourierModeNormalization d * boxCoeffConst d * (C * M) := rfl

/-! ## The background term -/

/-- **The background term is continuous in the time.**  The equilibrium's family is supported on
the zero mode, so the lattice sum collapses to a finite `j`-sum of a continuous field coefficient
against the equilibrium's gradient evaluated at the moving point `η − t·k`.

Regime: every `d`, `K`, `L`, `α`, `k`, `η` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`; the open
horizon. -/
theorem PhysicalCompetitor.continuousOn_shearDot_gradVCoeff_time {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) (α : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun σ : ℝ =>
        shearDot σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
          (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α) k eta)
      (Set.Ioo (0 : ℝ) T) := by
  classical
  have hhom : ∀ (beta : Fin d → ℕ) (m : LatticeVec d), m ≠ 0 →
      ∀ xi : EuclideanSpace ℝ (Fin d),
        analyticMomentFamilyOfSchwartz (velocityDilate f0) beta m xi = 0 :=
    fun beta m hm xi => analyticMomentFamilyOfSchwartz_eq_zero_of_ne (velocityDilate f0) beta hm xi
  have hshift : Continuous (fun σ : ℝ =>
      eta - σ • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have heq : (fun σ : ℝ =>
        shearDot σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
          (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α) k eta)
      = fun σ : ℝ => ∑ j : Fin d,
          bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ k j
            * gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α j 0
                (eta - σ • latticeToEuclidean k) := by
    funext σ
    exact shearDot_gradVCoeff_of_homogeneous hhom σ _ α k eta
  rw [heq]
  refine continuousOn_finsetSum _ fun j _ => ?_
  refine (H.continuousOn_bareFieldCoeff_time hK hKf hLf hCW hW hT0 k j).mul ?_
  have hgrad : Continuous (fun σ : ℝ =>
      gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α j 0
        (eta - σ • latticeToEuclidean k)) := by
    have heq2 : (fun σ : ℝ =>
          gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α j 0
            (eta - σ • latticeToEuclidean k))
        = fun σ : ℝ =>
          Complex.I * ((((eta - σ • latticeToEuclidean k) j : ℝ)) : ℂ)
              * analyticMomentFamilyOfSchwartz (velocityDilate f0) α 0
                  (eta - σ • latticeToEuclidean k)
            + (α j : ℂ) * analyticMomentFamilyOfSchwartz (velocityDilate f0)
                (α - Pi.single j 1) 0 (eta - σ • latticeToEuclidean k) := rfl
    rw [heq2]
    have hproj : Continuous (fun σ : ℝ => ((((eta - σ • latticeToEuclidean k) j : ℝ)) : ℂ)) :=
      Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp hshift)
    exact ((continuous_const.mul hproj).mul
        ((continuous_analyticMomentFamilyOfSchwartz_freq (velocityDilate f0) α 0).comp
          hshift)).add
      (continuous_const.mul
        ((continuous_analyticMomentFamilyOfSchwartz_freq (velocityDilate f0)
          (α - Pi.single j 1) 0).comp hshift))
  exact hgrad.continuousOn

/-! ## The quadratic term -/

/-- **The quadratic term is continuous in the time.**

Uniform convergence of the internal-mode series, with a **time-free** majorant: the field
coefficient's termwise bound `C_W·A·⟨l⟩^{-2(d+1)}` does not see the shear parameter (that is what
the envelope's uniformity in the velocity frequency bought), and the streaming symbol is
`l`-independent by `Nonlinear.dtSymbol_shift`.  Each summand is continuous because the two
coefficient evaluations sit at the moving points handled by
`Physical/CoeffJointContinuity.lean`.

Regime: every `d`, `K`, `L`, `α`, `k`, `η` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L`
and `d < 2(L − |α|)`; the open horizon. -/
theorem PhysicalCompetitor.continuousOn_shearDot_dtMoment_time {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun σ : ℝ =>
        shearDot σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
          (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta)
      (Set.Ioo (0 : ℝ) T) := by
  classical
  have hαj : ∀ j : Fin d, (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ L := by
    intro j
    have hle : ∀ i : Fin d, (α - (Pi.single j 1 : Fin d → ℕ)) i ≤ α i := fun i => by
      simp only [Pi.sub_apply]
      omega
    exact le_trans (Finset.sum_le_sum fun i _ => hle i) hα
  have hslackj : ∀ j : Fin d, d < 2 * (L - ∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) := by
    intro j
    have hmono : (∑ i, (α - (Pi.single j 1 : Fin d → ℕ)) i) ≤ ∑ i, α i := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [Pi.sub_apply]
      omega
    omega
  obtain ⟨A0, hA00, hA0⟩ := H.exists_uniform_envelope hKf hLf hT0
  obtain ⟨Aa, hAa0, hAa⟩ := H.exists_bound_norm_physCompetitorFamily hT0 hα hslack
  choose Aj hAj0 hAj using fun j : Fin d =>
    H.exists_bound_norm_physCompetitorFamily hT0 (hαj j) (hslackj j)
  set Asup : ℝ := Aa + ∑ j : Fin d, Aj j with hAsup
  have hsumAj : (0 : ℝ) ≤ ∑ j : Fin d, Aj j := Finset.sum_nonneg fun j _ => hAj0 j
  have hAsup0 : (0 : ℝ) ≤ Asup := by rw [hAsup]; linarith
  have hAale : Aa ≤ Asup := by rw [hAsup]; linarith
  have hAjle : ∀ j : Fin d, Aj j ≤ Asup := by
    intro j
    have hmem : Aj j ≤ ∑ i : Fin d, Aj i :=
      Finset.single_le_sum (f := fun i : Fin d => Aj i) (fun i _ => hAj0 i) (Finset.mem_univ j)
    rw [hAsup]
    linarith
  -- the symbol's bound on the horizon
  set Bsym : ℝ := ‖eta‖ + T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ with hBsym
  have hBsym0 : (0 : ℝ) ≤ Bsym := by
    have h1 : (0 : ℝ) ≤ ‖eta‖ := norm_nonneg eta
    have h2 : (0 : ℝ) ≤ T * ‖(latticeToEuclidean k : EuclideanSpace ℝ (Fin d))‖ :=
      mul_nonneg hT0 (norm_nonneg _)
    rw [hBsym]
    linarith
  have hsym : ∀ σ ∈ Set.Ioo (0 : ℝ) T, ∀ j : Fin d,
      ‖Nonlinear.dtSymbol σ k eta j‖ ≤ Bsym := by
    intro σ hσ j
    have hnorm : ‖Nonlinear.dtSymbol σ k eta j‖
        = |((eta - σ • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) j : ℝ)| := by
      rw [Nonlinear.dtSymbol_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    rw [hnorm]
    refine (abs_coord_le_norm _ j).trans ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hσ.1.le, hBsym]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hσ.2.le (norm_nonneg _))
  -- the majorant
  set Bd : ℝ := (Bsym + ((∑ i, α i : ℕ) : ℝ)) * Asup with hBd
  have hsumα0 : (0 : ℝ) ≤ ((∑ i, α i : ℕ) : ℝ) := by positivity
  have hBd0 : (0 : ℝ) ≤ Bd := by
    rw [hBd]
    exact mul_nonneg (by linarith) hAsup0
  have hsummable : Summable (fun l : LatticeVec d =>
      ((d : ℝ) * (C_W * A0) * Bd) * (latticeBracket l ^ (2 * (d + 1) : ℕ))⁻¹) :=
    (summable_latticeBracket_npow_inv (d := d) (d + 1) (by omega)).mul_left _
  -- the termwise rewriting
  have hterm_eq : ∀ (σ : ℝ) (l : LatticeVec d),
      shearTerm σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
          (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta l
        = ∑ j : Fin d,
            bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j
              * (Nonlinear.dtSymbol σ k eta j
                  * physCompetitorFamily (physProfile f0 F σ) α (k - l)
                      (eta - σ • latticeToEuclidean l)
                + (α j : ℂ) * physCompetitorFamily (physProfile f0 F σ)
                    (α - Pi.single j 1) (k - l) (eta - σ • latticeToEuclidean l)) := by
    intro σ l
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dtMoment_apply, Nonlinear.dtSymbol_shift]
  -- the bound
  have hbnd : ∀ (l : LatticeVec d), ∀ σ ∈ Set.Ioo (0 : ℝ) T,
      ‖shearTerm σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
          (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta l‖
        ≤ ((d : ℝ) * (C_W * A0) * Bd) * (latticeBracket l ^ (2 * (d + 1) : ℕ))⁻¹ := by
    intro l σ hσ
    have hσIcc : σ ∈ Set.Icc (0 : ℝ) T := ⟨hσ.1.le, hσ.2.le⟩
    have hfield : ∀ j : Fin d,
        ‖bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j‖
          ≤ (C_W * A0) * (latticeBracket l ^ (2 * (d + 1) : ℕ))⁻¹ := fun j =>
      norm_bareFieldCoeff_le_of_envelope (d + 1) hCW hW hA00
        (fun m xi => hA0 σ hσIcc m xi) σ j l
    have hinv0 : (0 : ℝ) ≤ (latticeBracket l ^ (2 * (d + 1) : ℕ))⁻¹ := by
      have h1 : (0 : ℝ) < latticeBracket l := lt_of_lt_of_le zero_lt_one (one_le_latticeBracket l)
      positivity
    have hinner : ∀ j : Fin d,
        ‖Nonlinear.dtSymbol σ k eta j
            * physCompetitorFamily (physProfile f0 F σ) α (k - l)
                (eta - σ • latticeToEuclidean l)
          + (α j : ℂ) * physCompetitorFamily (physProfile f0 F σ)
              (α - Pi.single j 1) (k - l) (eta - σ • latticeToEuclidean l)‖ ≤ Bd := by
      intro j
      have hαjle : ((α j : ℕ) : ℝ) ≤ ((∑ i, α i : ℕ) : ℝ) := by
        have : α j ≤ ∑ i, α i :=
          Finset.single_le_sum (f := fun i : Fin d => α i) (fun i _ => Nat.zero_le _)
            (Finset.mem_univ j)
        exact_mod_cast this
      have h1 : ‖Nonlinear.dtSymbol σ k eta j
          * physCompetitorFamily (physProfile f0 F σ) α (k - l)
              (eta - σ • latticeToEuclidean l)‖ ≤ Bsym * Asup := by
        rw [norm_mul]
        exact mul_le_mul (hsym σ hσ j)
          ((hAa σ hσIcc _ _).trans hAale) (norm_nonneg _) hBsym0
      have h2 : ‖(α j : ℂ) * physCompetitorFamily (physProfile f0 F σ)
          (α - Pi.single j 1) (k - l) (eta - σ • latticeToEuclidean l)‖
          ≤ ((∑ i, α i : ℕ) : ℝ) * Asup := by
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul hαjle ((hAj j σ hσIcc _ _).trans (hAjle j)) (norm_nonneg _) hsumα0
      refine (norm_add_le _ _).trans ?_
      rw [hBd]
      nlinarith [h1, h2]
    rw [hterm_eq σ l]
    refine (norm_sum_le _ _).trans ?_
    have hstep : ∀ j : Fin d,
        ‖bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j
            * (Nonlinear.dtSymbol σ k eta j
                * physCompetitorFamily (physProfile f0 F σ) α (k - l)
                    (eta - σ • latticeToEuclidean l)
              + (α j : ℂ) * physCompetitorFamily (physProfile f0 F σ)
                  (α - Pi.single j 1) (k - l) (eta - σ • latticeToEuclidean l))‖
          ≤ ((C_W * A0) * (latticeBracket l ^ (2 * (d + 1) : ℕ))⁻¹) * Bd := by
      intro j
      rw [norm_mul]
      exact mul_le_mul (hfield j) (hinner j) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hCW hA00) hinv0)
    refine (Finset.sum_le_sum fun j _ => hstep j).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- termwise continuity
  have hcontterm : ∀ l : LatticeVec d, ContinuousOn (fun σ : ℝ =>
      shearTerm σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
          (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta l)
      (Set.Ioo (0 : ℝ) T) := by
    intro l
    have heq : (fun σ : ℝ =>
          shearTerm σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
            (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta l)
        = fun σ : ℝ => ∑ j : Fin d,
            bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j
              * (Nonlinear.dtSymbol σ k eta j
                  * physCompetitorFamily (physProfile f0 F σ) α (k - l)
                      (eta - σ • latticeToEuclidean l)
                + (α j : ℂ) * physCompetitorFamily (physProfile f0 F σ)
                    (α - Pi.single j 1) (k - l) (eta - σ • latticeToEuclidean l)) := by
      funext σ
      exact hterm_eq σ l
    rw [heq]
    refine continuousOn_finsetSum _ fun j _ => ?_
    refine (H.continuousOn_bareFieldCoeff_time hK hKf hLf hCW hW hT0 l j).mul ?_
    refine ContinuousOn.add ?_ ?_
    · exact ((continuous_dtSymbol_time k eta j).continuousOn).mul
        (H.continuousOn_physCompetitorFamily_shift hK hKf hLf hCW hW hT0 hα hslack (k - l) eta l)
    · exact continuousOn_const.mul
        (H.continuousOn_physCompetitorFamily_shift hK hKf hLf hCW hW hT0 (hαj j) (hslackj j)
          (k - l) eta l)
  -- uniform convergence
  have heqDot : (fun σ : ℝ =>
        shearDot σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
          (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta)
      = fun σ : ℝ => ∑' l : LatticeVec d,
          shearTerm σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
            (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta l := by
    funext σ
    exact shearDot_eq_tsum_shearTerm σ _ _ k eta
  rw [heqDot]
  have huc := tendstoUniformlyOn_tsum (f := fun (l : LatticeVec d) (σ : ℝ) =>
    shearTerm σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
      (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta l) hsummable hbnd
  refine huc.continuousOn ((Filter.Eventually.of_forall fun Lfin => ?_).frequently)
  exact continuousOn_finsetSum Lfin (fun l _ => hcontterm l)

/-! ## The right-hand side -/

/-- **The profile equation's right-hand side is continuous in the time, at a competitor.**

The two halves above, assembled — and, through
`Limit.physCompetitorFamily_dsProfile`, this *is* the continuity of
`σ ↦ physCompetitorFamily (dsProfile f⁰ F σ) α k η`, which is the integrand of the integral
representation.

Regime: every `d`, `K`, `L`, `α`, `k`, `η` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L`
and `d < 2(L − |α|)`; the open horizon. -/
theorem PhysicalCompetitor.continuousOn_physCompetitorFamily_dsProfile {W : LatticeVec d → ℂ}
    {T : ℝ} {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun σ : ℝ => physCompetitorFamily (dsProfile f0 F σ) α k eta)
      (Set.Ioo (0 : ℝ) T) := by
  have hLd : d < 2 * L := by
    have := hLf
    rw [physClassFloorL] at this
    omega
  have hcont : ContinuousOn (fun σ : ℝ =>
      -(shearDot σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
          (gradVCoeff (analyticMomentFamilyOfSchwartz (velocityDilate f0)) α) k eta)
        - shearDot σ (bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ)
            (dtMoment σ (physCompetitorFamily (physProfile f0 F σ)) α) k eta)
      (Set.Ioo (0 : ℝ) T) :=
    ((H.continuousOn_shearDot_gradVCoeff_time hK hKf hLf hCW hW hT0 α k eta).neg).sub
      (H.continuousOn_shearDot_dtMoment_time hK hKf hLf hCW hW hT0 hα hslack k eta)
  refine hcont.congr fun σ hσ => ?_
  have hσIcc : σ ∈ Set.Icc (0 : ℝ) T := ⟨hσ.1.le, hσ.2.le⟩
  exact physCompetitorFamily_dsProfile H hK hLd hσ hα hslack
    (fun j => H.summable_norm_bareFieldCoeff hKf hLf hCW hW hσIcc σ j) k eta

end

end Limit

end LandauDamping
