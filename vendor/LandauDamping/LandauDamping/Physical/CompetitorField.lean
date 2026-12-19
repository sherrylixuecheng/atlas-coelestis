import LandauDamping.Physical.LatticeEnvelope
import LandauDamping.Physical.MomentDeriv
import LandauDamping.Physical.Profile
import LandauDamping.Physical.Shear
import LandauDamping.Physical.CompetitorEquilibrium

/-!
# The competitor's electric field

`Limit.PhysicalCompetitor.hpde` states the Vlasov equation with the field spelled
`Limit.physFieldOfDensity W ρ`, the lattice synthesis of `−i k_j Ŵ(k)·ρ̂(k)` against the
competitor's **own** physical density.  The coefficient machinery states it as
`Limit.physicalField W b t`, the synthesis of `Limit.bareFieldCoeff` against the coefficient
field's free-transport trace.  This module identifies the two at the competitor.

## The density identity

`Limit.physFieldOfDensity_eq_physicalField_of_ne` asks `massOneCoeff ρ k = bareTrace b t k` **off
the zero mode** — the field symbol's factor `k_j` kills the zero mode in both series.  Off the zero
mode the competitor's density is the profile's velocity integral: `F(t,y,w) − f⁰(w)` *is*
`Limit.physProfile f⁰ F t (y − t·w) w`, so `Limit.boxCoeff_velocityIntegral_shear` (blueprint item
19.15) reads its box coefficient on the characteristic line `η = t·k`, and the two constants that
separate `∫F` from `∫(F − f⁰)` and `n₀` live on the zero mode alone
(`Limit.boxCoeff_const_of_ne`).  The `ν_d` that the closure of
`MATH-R10-competitor-field-mode-normalization` placed is exactly what
`Limit.physCompetitorFamily_zero` contributes.

**Why `a.e.` and not pointwise.**  `∫F = ∫(F − f⁰) + ∫f⁰` needs the fibre `w ↦ F(t,y,w)` to be
integrable, which the class supplies for almost every position and not for every one (a fibrewise
statement at every `x` would need a position sup embedding — GATE U4-a).  Since `Limit.boxCoeff` is
an integral in the position variable, a.e. is all that is needed
(`Limit.boxCoeff_congr_ae`), and the integrability of the marginal that the additivity step wants
is Fubini (`Integrable.integral_prod_left`), not continuity.

## Regime

Every `d`, every `t` in the closed horizon, every mode `k ≠ 0`; the class orders with `d < 2L`.
No smallness and no Gevrey hypothesis anywhere.

## Fidelity

Helpers throughout; no source `label:`.  This is the field half of blueprint items 19.26–19.30 of
`_formalization/r10_physical_uniqueness.blueprint.md`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Two `boxCoeff` conveniences -/

/-- `Limit.boxCoeff` is additive on functions integrable on the box. -/
theorem boxCoeff_add_of_integrable {w w' : X d → ℂ}
    (hw : Integrable w (CylinderFourier.Internal.TorusBox.boxMeasure d))
    (hw' : Integrable w' (CylinderFourier.Internal.TorusBox.boxMeasure d))
    (k : LatticeVec d) :
    boxCoeff (fun y => w y + w' y) k = boxCoeff w k + boxCoeff w' k := by
  have hint : Integrable (fun y : X d => w y * boxChar k y)
      (CylinderFourier.Internal.TorusBox.boxMeasure d) :=
    hw.mul_bdd (c := 1) (continuous_boxChar k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => le_of_eq (norm_boxChar k y))
  have hint' : Integrable (fun y : X d => w' y * boxChar k y)
      (CylinderFourier.Internal.TorusBox.boxMeasure d) :=
    hw'.mul_bdd (c := 1) (continuous_boxChar k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => le_of_eq (norm_boxChar k y))
  rw [boxCoeff_eq_boxMeasure_integral, boxCoeff_eq_boxMeasure_integral,
    boxCoeff_eq_boxMeasure_integral]
  have hexpand : (∫ y, (w y + w' y) * boxChar k y
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
      = ∫ y, (w y * boxChar k y + w' y * boxChar k y)
        ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
  rw [hexpand, integral_add hint hint']
  ring

/-- Adding a constant does not change a nonzero box coefficient. -/
theorem boxCoeff_add_const_of_ne {w : X d → ℂ}
    (hw : Integrable w (CylinderFourier.Internal.TorusBox.boxMeasure d)) (c : ℂ)
    {k : LatticeVec d} (hk : k ≠ 0) :
    boxCoeff (fun y => w y + c) k = boxCoeff w k := by
  have hconst : Integrable (fun _ : X d => c)
      (CylinderFourier.Internal.TorusBox.boxMeasure d) :=
    integrable_boxMeasure_of_continuous continuous_const
  rw [boxCoeff_add_of_integrable hw hconst k, boxCoeff_const_of_ne c hk, add_zero]

/-! ## The trace IS the density's Fourier coefficient -/

/-- **`Limit.bareTrace b t k` is the mass-one Fourier coefficient of the density `b` represents.**

`Limit.physicalDensity b t = ∑'_l bareTrace b t l · latticeChar l` is a synthesis against the
*unnormalized* character, so reading its coefficients off is orthogonality and nothing else.  This
is the sentence at the centre of `MATH-R10-competitor-field-mode-normalization`'s closure — that
`boxCoeff` would be the wrong coefficient here by a factor `ν_d` — stated in Lean rather than in
prose.  The load-bearing instance is `massOneCoeff_competitorDensity` below, which does not go
through this lemma; this one is the general statement.

Regime: every `d`, `b`, `t`, `k`, with the trace `ℓ¹` (without it the synthesis is the `tsum` junk
value and there is nothing to read). -/
theorem massOneCoeff_physicalDensity {b : MixedCoeffField d d} {t : ℝ}
    (hsum : Summable fun l : LatticeVec d => ‖bareTrace b t l‖) (k : LatticeVec d) :
    massOneCoeff (physicalDensity b t) k = bareTrace b t k := by
  classical
  have hnu : ((fourierModeNormalization d : ℝ) : ℂ) ≠ 0 :=
    fourierModeNormalization_ne_zero_complex d
  set F : LatticeVec d → X d → ℂ := fun l x =>
    bareTrace b t l * latticeChar l x * boxChar k x with hF
  have hFint : ∀ l : LatticeVec d,
      Integrable (F l) (CylinderFourier.Internal.TorusBox.boxMeasure d) := by
    intro l
    refine integrable_boxMeasure_of_continuous ?_
    exact ((continuous_const.mul (continuous_latticeChar l)).mul (continuous_boxChar k))
  have hFnorm : ∀ (l : LatticeVec d) (x : X d), ‖F l x‖ = ‖bareTrace b t l‖ := by
    intro l x
    rw [hF]
    simp only [norm_mul, norm_latticeChar, norm_boxChar, mul_one]
  have hFsum : Summable fun l : LatticeVec d =>
      ∫ x, ‖F l x‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
    have hconst : ∀ l : LatticeVec d,
        (∫ x, ‖F l x‖ ∂(CylinderFourier.Internal.TorusBox.boxMeasure d))
          = ((CylinderFourier.Internal.TorusBox.boxMeasure d).real Set.univ)
              * ‖bareTrace b t l‖ := by
      intro l
      rw [integral_congr_ae (Filter.Eventually.of_forall (hFnorm l)), integral_const, smul_eq_mul]
    refine (hsum.mul_left ((CylinderFourier.Internal.TorusBox.boxMeasure d).real Set.univ)).congr
      fun l => ?_
    rw [hconst l]
  -- termwise: the box coefficient of a single mode is the Kronecker delta
  have hmode : ∀ l : LatticeVec d,
      boxCoeff (fun x : X d => bareTrace b t l * latticeChar l x) k
        = if k = l then ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * bareTrace b t l else 0 := by
    intro l
    have hchar : (fun x : X d => latticeChar l x)
        = fun x : X d => ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * fourierMode l x := by
      funext x
      rw [fourierMode_eq_latticeChar, ← mul_assoc, inv_mul_cancel₀ hnu, one_mul]
    have hfun : (fun x : X d => bareTrace b t l * latticeChar l x)
        = fun x : X d =>
          (bareTrace b t l * ((fourierModeNormalization d : ℝ) : ℂ)⁻¹) * fourierMode l x := by
      funext x
      rw [show latticeChar l x
          = ((fourierModeNormalization d : ℝ) : ℂ)⁻¹ * fourierMode l x from congrFun hchar x]
      ring
    rw [hfun, boxCoeff_const_mul, boxCoeff_fourierMode]
    by_cases hk : k = l
    · rw [if_pos hk, if_pos hk, mul_one]
      ring
    · rw [if_neg hk, if_neg hk, mul_zero]
  -- the interchange
  have hexpand : boxCoeff (physicalDensity b t) k
      = ∑' l : LatticeVec d, boxCoeff (fun x : X d => bareTrace b t l * latticeChar l x) k := by
    rw [boxCoeff_eq_boxMeasure_integral]
    have hpt : ∀ x : X d, physicalDensity b t x * boxChar k x = ∑' l : LatticeVec d, F l x := by
      intro x
      rw [physicalDensity, hF, ← tsum_mul_right]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      ← integral_tsum_of_summable_integral_norm hFint hFsum, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    rw [boxCoeff_eq_boxMeasure_integral, hF]
  rw [massOneCoeff_eq_nu_mul_boxCoeff, hexpand,
    tsum_eq_single k (fun l hl => by rw [hmode l, if_neg (Ne.symm hl)]), hmode k, if_pos rfl,
    ← mul_assoc, mul_inv_cancel₀ hnu, one_mul]

/-! ## The density identity -/

/-- **The competitor's density has the coefficient field's free-transport trace as its mass-one
Fourier coefficient, off the zero mode.**

This is the hypothesis `Limit.physFieldOfDensity_eq_physicalField_of_ne` reads, at the competitor's
own family `Limit.physCompetitorFamily (physProfile f⁰ F t) 0`.

Regime: every `d`, `t` in the closed horizon, every `k ≠ 0`; the class orders with `d < 2L`. -/
theorem massOneCoeff_competitorDensity {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (H : PhysicalCompetitor W T K L n0 f0 F) (hL : d < 2 * L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {k : LatticeVec d} (hk : k ≠ 0) :
    massOneCoeff (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0) k
      = bareTrace (physCompetitorFamily (physProfile f0 F t) 0) t k := by
  classical
  -- the perturbation, its profile, and the two class facts
  have hsub : MemPhysHkEll K L (fun x v => F t x v - f0 v) := H.memPhysHkEll_sub ht
  have hsubper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun x : X d => F t x v - f0 v := H.periodic_sub t
  have hprof : MemPhysHkEll K L (physProfile f0 F t) :=
    memPhysHkEll_shear hsubper hsub t
  have hprofper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun z : X d => physProfile f0 F t z v := fun v =>
    periodicX2pi_physProfile H.hper f0 t v
  have hmon : ∀ v : EuclideanSpace ℝ (Fin d),
      CylinderFourier.velMonomial (0 : Fin d → ℕ) v = 1 := by
    intro v
    rw [CylinderFourier.velMonomial]
    refine Finset.prod_eq_one ?_
    intro i _
    simp
  -- the shear identity, pointwise
  have hshear : ∀ (y : X d) (w : EuclideanSpace ℝ (Fin d)),
      physProfile f0 F t (y - t • euclideanToX w) w = F t y w - f0 w := by
    intro y w
    have hcancel : y - t • euclideanToX w + t • euclideanToX w = y := by abel
    rw [physProfile_def, hcancel]
  have hpt : ∀ y : X d,
      (∫ w : EuclideanSpace ℝ (Fin d), physProfile f0 F t (y - t • euclideanToX w) w)
        = ∫ w : EuclideanSpace ℝ (Fin d), (F t y w - f0 w) := fun y =>
    integral_congr_ae (Filter.Eventually.of_forall fun w => hshear y w)
  -- joint integrability of the perturbation, and the marginal it gives
  have hjoint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => F t p.1 p.2 - f0 p.2)
      (physProdMeasure d) := by
    have h := integrable_physMoment_of_memPhysHkEll (β := (0 : Fin d → ℕ))
      (by simp) (by simpa using hL) hsub
    refine h.congr (Filter.Eventually.of_forall fun p => ?_)
    rw [physMoment_apply, hmon p.2, one_mul]
  have hmarg : Integrable (fun y : X d => ∫ w : EuclideanSpace ℝ (Fin d), (F t y w - f0 w))
      (CylinderFourier.Internal.TorusBox.boxMeasure d) := by
    have h : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) => F t p.1 p.2 - f0 p.2)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := hjoint
    exact h.integral_prod_left
  -- the velocity integral splits, for a.e. position
  have hf0int : Integrable (fun w : EuclideanSpace ℝ (Fin d) => f0 w) volume := f0.integrable
  have haefib : ∀ᵐ y ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      Integrable (fun w : EuclideanSpace ℝ (Fin d) => F t y w - f0 w) volume := by
    have h := ae_integrable_velMonomial_mul_of_memPhysHkEll (β := (0 : Fin d → ℕ))
      (by simp) (by simpa using hL) hsub
    filter_upwards [h] with y hy
    refine hy.congr (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    rw [hmon w, one_mul]
  have hdecomp : (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0)
      =ᵐ[CylinderFourier.Internal.TorusBox.boxMeasure d]
      fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), (F t y w - f0 w))
        + ((∫ w : EuclideanSpace ℝ (Fin d), f0 w) - n0) := by
    filter_upwards [haefib] with y hy
    have hsplit : (∫ w : EuclideanSpace ℝ (Fin d), F t y w)
        = (∫ w : EuclideanSpace ℝ (Fin d), (F t y w - f0 w))
          + ∫ w : EuclideanSpace ℝ (Fin d), f0 w := by
      rw [← integral_add hy hf0int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun w => by ring)
    rw [hsplit]
    ring
  -- assemble
  have hbox : boxCoeff (fun y : X d =>
        (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0) k
      = boxCoeff (fun y : X d => ∫ w : EuclideanSpace ℝ (Fin d), (F t y w - f0 w)) k := by
    rw [boxCoeff_congr_ae hdecomp k, boxCoeff_add_const_of_ne hmarg _ hk]
  have hshearcoeff : boxCoeff (fun y : X d =>
        ∫ w : EuclideanSpace ℝ (Fin d), (F t y w - f0 w)) k
      = physCoeff (physProfile f0 F t) k
          (t • (latticeToEuclidean k : EuclideanSpace ℝ (Fin d))) := by
    have hfun : (fun y : X d => ∫ w : EuclideanSpace ℝ (Fin d), (F t y w - f0 w))
        = fun y : X d =>
          ∫ w : EuclideanSpace ℝ (Fin d), physProfile f0 F t (y - t • euclideanToX w) w :=
      funext fun y => (hpt y).symm
    rw [hfun]
    exact boxCoeff_velocityIntegral_shear hprofper hprof hL t k
  rw [massOneCoeff_eq_nu_mul_boxCoeff, hbox, hshearcoeff, bareTrace, physCompetitorFamily_zero]

/-! ## The field identification -/

/-- **The competitor's own electric field is the coefficient machinery's**, at the competitor's
family.  This is what turns `Limit.PhysicalCompetitor.hpde` into an equation the coefficient layer
can read.

Regime: as `massOneCoeff_competitorDensity`; every `x`, `j`. -/
theorem physFieldOfDensity_competitor {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ} {n0 : ℂ}
    {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (H : PhysicalCompetitor W T K L n0 f0 F) (hL : d < 2 * L)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (x : X d) (j : Fin d) :
    physFieldOfDensity W (fun y : X d => (∫ w : EuclideanSpace ℝ (Fin d), F t y w) - n0) x j
      = physicalField W (physCompetitorFamily (physProfile f0 F t) 0) t x j :=
  physFieldOfDensity_eq_physicalField_of_ne
    (fun _ hk => massOneCoeff_competitorDensity H hL ht hk) x

end

end Limit

end LandauDamping
