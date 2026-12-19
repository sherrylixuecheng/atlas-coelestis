import LandauDamping.Physical.CoeffVelocityMultiplier
import LandauDamping.Physical.CompetitorFieldSummable
import LandauDamping.Physical.PositionSup

/-!
# The fibrewise hypotheses of the inversion, at a member of the physical class

`Limit.profileReconstruction_physCoeff_at` (item 19.9) asks for six analytic facts.  Five of them
hold at **every** position; this module supplies four of those five — the three quantified over
every velocity frequency, and the one fibrewise fact that is available at every position.  (The
fifth, continuity of the fibre `u z`, is `Limit.contDiff_velocityFibre` and needs nothing new.)

* `exists_fibreDominating_of_memPhysHkEll` — a single integrable `G : ℝ^d → ℝ` with
  `‖u x v‖ ≤ G v` for every position `x`.  This is the position-Sobolev embedding
  `Limit.norm_le_positionSupConst_mul_fibre` integrated in the velocity variable, and **only pure
  position derivatives enter it**, which is what makes it affordable.
* `integrable_fibre_of_memPhysHkEll` — hypothesis 2 of item 19.9, at every position.
* `continuous_velocityAnalysis_position_of_memPhysHkEll` — hypothesis 4.
* `periodicX2pi_velocityAnalysis` — hypothesis 5.
* `summable_norm_physCoeff_of_memPhysHkEll` — hypothesis 6.

The one hypothesis *not* here is `Integrable (velocitySynthesis (u z))`, which needs velocity
decay and position localization at the same `z`; `LandauDamping/Physical/CompetitorInversion.lean`
supplies it at almost every `z` and explains why "almost every" is the honest quantifier.

## Regime

Every `d`, `K`, `L`, `N` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`, `d < 2L`; `u` `2π`-periodic in
position and in `H^K_L`.  No horizon, no time, no smallness, no Gevrey radius.

## Fidelity

Helpers; no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The position-uniform velocity majorant -/

/-- **A single integrable velocity profile dominates every position fibre.**

    ‖u x v‖ ≤ G v  for every `x`,  with `G ∈ L¹(ℝ^d)`.

`Limit.norm_le_positionSupConst_mul_fibre` bounds the value at `x` by the box averages of `u` and
of its pure position derivatives of order `2N`, both of which are functions of `v` alone; Fubini
makes them integrable in `v`.

The derivatives entering are **purely positional**: no mixed position–velocity derivative appears,
which is exactly why this costs `2N + 1 ≈ d + 2` orders rather than the class floor.

Regime: every `d`, `K`, `L`, `N` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`, `d < 2L`; `u` `2π`-periodic
in position and in `H^K_L`. -/
theorem exists_fibreDominating_of_memPhysHkEll {K L : ℕ} (N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) :
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ, (∀ v : EuclideanSpace ℝ (Fin d), 0 ≤ G v)
      ∧ Integrable G (volume : Measure (EuclideanSpace ℝ (Fin d)))
      ∧ ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)), ‖u x v‖ ≤ G v := by
  classical
  have hmon : ∀ v : EuclideanSpace ℝ (Fin d),
      CylinderFourier.velMonomial (0 : Fin d → ℕ) v = 1 := by
    intro v
    rw [CylinderFourier.velMonomial]
    exact Finset.prod_eq_one fun i _ => by simp
  -- fibrewise smoothness in position
  have hfib : ∀ v : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞) fun x : X d => u x v := by
    intro v
    have hjoint : ContDiff ℝ ((2 * N + 1 : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) :=
      hu.contDiff.of_le (by exact_mod_cast hNK)
    exact hjoint.comp (contDiff_id.prodMk contDiff_const)
  -- joint integrability of `u` and of its pure position derivatives of order `2N`
  have hu0 : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
      (physProdMeasure d) := by
    have h := integrable_physMoment_of_memPhysHkEll (β := (0 : Fin d → ℕ))
      (by simp) (by simpa using hL) hu
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    rw [physMoment_apply, hmon p.2, one_mul]
  have hdj : ∀ j : Fin d, Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j (2 * N) u p.1 p.2) (physProdMeasure d) := by
    intro j
    have h := integrable_iteratedPositionDeriv_physMoment (m := 2 * N) hu
      (by omega) (β := (0 : Fin d → ℕ)) (by simp) (by simpa using hL) j
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    have hfun : (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial (0 : Fin d → ℕ) v * u x v) = u := by
      funext x v
      rw [hmon v, one_mul]
    rw [hfun]
  -- the two velocity-side integrabilities, by Fubini
  have hintU : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ∫ x, ‖u x v‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have h : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := hu0
    exact h.integral_norm_prod_right
  have hintD : ∀ j : Fin d, Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ∫ x, ‖iteratedPositionDeriv j (2 * N) u x v‖
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro j
    have h : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedPositionDeriv j (2 * N) u p.1 p.2)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := hdj j
    exact h.integral_norm_prod_right
  refine ⟨fun v => positionSupConst d N *
    ((∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, ‖u y v‖)
      + ∑ j : Fin d, ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
          ‖iteratedPositionDeriv j (2 * N) u y v‖), ?_, ?_, ?_⟩
  · intro v
    have h1 : (0 : ℝ) ≤ ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d, ‖u y v‖ :=
      integral_nonneg fun y => norm_nonneg _
    have h2 : (0 : ℝ) ≤ ∑ j : Fin d, ∫ y in CylinderFourier.Internal.TorusBox.sourceBox d,
        ‖iteratedPositionDeriv j (2 * N) u y v‖ :=
      Finset.sum_nonneg fun j _ => integral_nonneg fun y => norm_nonneg _
    exact mul_nonneg (positionSupConst_nonneg d N) (by linarith)
  · exact (hintU.add (integrable_finsetSum _ fun j _ => hintD j)).const_mul _
  · intro x v
    exact norm_le_positionSupConst_mul_fibre N hN1 hNd hfib hper x v

/-! ## Hypothesis 2 of item 19.9, at every position -/

/-- **Every velocity fibre of a physical class member is integrable.**  Immediate from the
position-uniform majorant; the point is that it holds at *every* position, not almost every one,
because the position-Sobolev embedding is a pointwise statement.

Regime: as `Limit.exists_fibreDominating_of_memPhysHkEll`. -/
theorem integrable_fibre_of_memPhysHkEll {K L : ℕ} (N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) (x : X d) :
    Integrable (u x) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨G, _, hGint, hGb⟩ := exists_fibreDominating_of_memPhysHkEll N hN1 hNd hNK hL hper hu
  have hcontx : Continuous (u x) := by
    have hjoint : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := hu.contDiff
    exact (contDiff_velocityFibre hjoint x).continuous
  exact Integrable.mono' hGint hcontx.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => hGb x v)

/-! ## Hypothesis 4 of item 19.9 -/

/-- **The fibre transform is continuous in the position variable.**  Dominated convergence with
the position-uniform majorant: the character is unimodular, so the same `G` dominates the whole
integrand uniformly in the position.

Regime: as `Limit.exists_fibreDominating_of_memPhysHkEll`; every velocity frequency. -/
theorem continuous_velocityAnalysis_position_of_memPhysHkEll {K L : ℕ} (N : ℕ) (hN1 : 1 ≤ N)
    (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) (eta : EuclideanSpace ℝ (Fin d)) :
    Continuous fun x : X d => velocityAnalysis (u x) eta := by
  classical
  obtain ⟨G, _, hGint, hGb⟩ := exists_fibreDominating_of_memPhysHkEll N hN1 hNd hNK hL hper hu
  have hjoint : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := hu.contDiff
  have hmeas : ∀ y : X d, AEStronglyMeasurable (u y)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun y =>
    ((contDiff_velocityFibre hjoint y).continuous).aestronglyMeasurable
  have hcont0 : ∀ v : EuclideanSpace ℝ (Fin d), Continuous fun y : X d => u y v := by
    intro v
    exact (hjoint.comp (contDiff_id.prodMk contDiff_const)).continuous
  have hchr : Continuous fun v : EuclideanSpace ℝ (Fin d) =>
      Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) := continuous_velocityChar eta
  have heq : (fun y : X d => velocityAnalysis (u y) eta)
      = fun y : X d => ∫ v : EuclideanSpace ℝ (Fin d),
          u y v * Complex.exp (-(Complex.I * ((⟪eta, v⟫ : ℝ) : ℂ))) := rfl
  rw [heq]
  refine continuous_of_dominated (fun y => (hmeas y).mul hchr.aestronglyMeasurable)
    (fun y => Filter.Eventually.of_forall fun v => ?_) hGint
    (Filter.Eventually.of_forall fun v => (hcont0 v).mul continuous_const)
  rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
  exact hGb y v

/-! ## Hypothesis 5 of item 19.9 -/

/-- **The fibre transform inherits the position periodicity.**  `Limit.velocityAnalysis` is an
integral in the velocity variable only, so it sees the position variable as a parameter.

Regime: every `d`, every `u` `2π`-periodic in position, every velocity frequency. -/
theorem periodicX2pi_velocityAnalysis {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (eta : EuclideanSpace ℝ (Fin d)) :
    PeriodicX2pi fun x : X d => velocityAnalysis (u x) eta := by
  intro m y
  simp only [velocityAnalysis_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  rw [show u (y + twoPiShift m) v = u y v from hper v m y]

/-! ## Hypothesis 6 of item 19.9 -/

/-- **The mixed coefficients of a physical class member are `ℓ¹` in the mode, uniformly in the
velocity frequency.**  The lattice envelope `Limit.exists_latticeEnvelope_of_memPhysHkEll` against
the summable majorant `⟨k⟩^{-2N}`, which converges exactly at `d < 2N`.

Regime: as `Limit.exists_fibreDominating_of_memPhysHkEll`; every velocity frequency. -/
theorem summable_norm_physCoeff_of_memPhysHkEll {K L : ℕ} (N : ℕ) (hN1 : 1 ≤ N) (hNd : d < 2 * N)
    (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) (eta : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : LatticeVec d => ‖physCoeff u k eta‖ := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_latticeEnvelope_of_memPhysHkEll N hN1 hNK hL hper hu
  have hmaj : Summable fun k : LatticeVec d => C * (latticeBracket k ^ (2 * N : ℕ))⁻¹ :=
    (summable_latticeBracket_npow_inv N hNd).mul_left _
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hmaj
  have hpos : (0 : ℝ) < latticeBracket k ^ (2 * N : ℕ) := by
    have h1 : (0 : ℝ) < latticeBracket k :=
      lt_of_lt_of_le zero_lt_one (one_le_latticeBracket k)
    positivity
  rw [le_mul_inv_iff₀ hpos]
  linarith [hC k eta]

end

end Limit

end LandauDamping
