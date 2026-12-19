import LandauDamping.Limit.EpsilonLimit.PhysicalPDE.Equation
import LandauDamping.Physical.EquilibriumClass
import LandauDamping.Physical.Field

/-!
# The free-transport shear preserves the physical moment-Sobolev class

R10's competitor is handed to the coefficient machinery through its **free-transport profile**
`g'(t, z, v) = F'(t, z + t·v, v) − f⁰(v)`, so every class field downstream of Layer C is proved
for the *sheared* function.  This module is the single place where that shear is analysed:

* `physShear t` — the shear `(z, v) ↦ (z + t·v, v)` as a **continuous linear map** of
  `Q_d × ℝ^d`, with the operator-norm bound `‖physShear t‖ ≤ 1 + |t|` (`norm_physShear_le`).
  Everything about derivatives is then a one-step consequence of Mathlib's
  `ContinuousLinearMap.iteratedFDeriv_comp_right`, with no induction on the order.
* `physMoment_comp_physShear` — the shear fixes `v`, so a velocity moment of the sheared
  function is the shear of the moment.
* `eLpNorm_comp_physShear` — the `L²` norm on `Q_d × ℝ^d` is **exactly** shear-invariant.
* `memPhysHkEll_shear` and `physHkEllNorm_shear_le` — blueprint item 19.16, split as
  `AGENTS.md` requires: membership and the constant bound are separate statements.
* `exists_physHkEllNorm_shear_bound` — the horizon-uniform form Layer C calls, with the
  constant `C = (1 + T)^K` bound **before** `t` (`AGENTS.md`: constants uniform-by-type).

## The periodicity hypothesis is an addition to blueprint item 19.16, and it is necessary

Item 19.16's sketch calls the shear "a measure-preserving linear automorphism of `X d × E`".
That is true for Lebesgue measure on the *cover*, but the class's reference measure is
`physProdMeasure d = boxMeasure d ⊗ volume`, whose first factor is Lebesgue measure
**restricted to the box** `Q_d = (0, 2π]^d`.  The shear does not preserve `Q_d` as a set — it
carries it onto a sheared region — so it does not preserve `physProdMeasure d` either.  What it
does preserve is the box *integral* of a `2π`-periodic function, and only that.

Every statement below whose proof touches the measure therefore carries

    hper : ∀ v, PeriodicX2pi (fun z : X d => u z v) ,

the repo's standing periodicity notion, and the invariance is spent through
`Limit.setIntegral_sourceBox_sub_shift_eq_of_periodic` (`Physical/Field.lean`), which wraps
`AnalysisBase`'s `PeriodicBoxIntegral` translation lemmas.  The hypothesis is free at the call
site: the competitor is a function on the torus, so its lift to the cover is periodic by
construction.

## Regime

Every dimension `d`, every pair of orders `K, L : ℕ`, every shear time `t : ℝ` (the horizon-
uniform statement is on `Icc 0 T` for `0 ≤ T`), on the box `Q_d = (0, 2π]^d` times the full
velocity space `ℝ^d`.  No admissibility floor is imposed here; nothing in this module mentions
the Vlasov equation, a field, or Landau damping.

## Fidelity

Helpers throughout; no source `label:`.  The named results are blueprint item 19.16, with the
periodicity hypothesis added as described above and the membership/bound pair stated separately.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

-- Same local priority bump `Physical/EquilibriumClass.lean` uses: without it the
-- `SecondCountableTopologyEither` side condition on `AEStronglyMeasurable` exhausts the
-- typeclass heartbeat budget on the product `X d × ℝ^d`.
attribute [local instance 101] secondCountableTopologyEither_of_left

noncomputable section

variable {d : ℕ}

/-! ## The shear as a continuous linear map -/

/-- **The free-transport shear** `(z, v) ↦ (z + t·v, v)` of `Q_d × ℝ^d`, as a continuous linear
map.  It is built from `ContinuousLinearMap.fst`/`snd` and the re-norming chart
`euclideanToXL d : ℝ^d →L[ℝ] X d` (`PhysicalPDE/Equation.lean`), so no new re-norming is
introduced here.

**Regime.** Every `d`, every `t : ℝ`; the whole product `X d × ℝ^d`. -/
def physShear (t : ℝ) :
    (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] (X d × EuclideanSpace ℝ (Fin d)) :=
  (ContinuousLinearMap.fst ℝ (X d) (EuclideanSpace ℝ (Fin d))
      + t • (euclideanToXL d).comp
          (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d)))).prod
    (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d)))

@[simp] theorem physShear_apply (t : ℝ) (p : X d × EuclideanSpace ℝ (Fin d)) :
    physShear t p = (p.1 + t • euclideanToX p.2, p.2) := rfl

/-- The re-norming chart is norm-nonincreasing: `X d` carries the **sup** norm of `Fin d → ℝ`
and `ℝ^d` the Euclidean one, and a sup norm is at most an `ℓ²` norm.

**Regime.** Every `d`, every `v`. -/
theorem norm_euclideanToX_le (v : EuclideanSpace ℝ (Fin d)) : ‖euclideanToX v‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i => ?_
  have hsum : ‖v i‖ ^ 2 ≤ ∑ j, ‖v j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_sq (norm_nonneg (v i))] at h2
  change ‖v i‖ ≤ ‖v‖
  rw [EuclideanSpace.norm_eq]
  exact h2

/-- **The operator-norm bound that produces the `(1 + |t|)^j` derivative growth.**

**Regime.** Every `d`, every `t : ℝ`. -/
theorem norm_physShear_le (t : ℝ) :
    ‖(physShear t : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (X d × EuclideanSpace ℝ (Fin d)))‖ ≤ 1 + |t| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p => ?_
  have h1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
  have h2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have hE : ‖euclideanToX p.2‖ ≤ ‖p‖ := (norm_euclideanToX_le p.2).trans h2
  have hp : (0 : ℝ) ≤ ‖p‖ := norm_nonneg p
  have ht : (0 : ℝ) ≤ |t| := abs_nonneg t
  rw [physShear_apply, Prod.norm_def]
  refine max_le ?_ (by nlinarith)
  calc ‖p.1 + t • euclideanToX p.2‖ ≤ ‖p.1‖ + ‖t • euclideanToX p.2‖ := norm_add_le _ _
    _ = ‖p.1‖ + |t| * ‖euclideanToX p.2‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ‖p‖ + |t| * ‖p‖ := by nlinarith
    _ = (1 + |t|) * ‖p‖ := by ring

/-! ## Periodicity travels through moments and through differentiation -/

/-- A velocity moment of a position-periodic profile is position-periodic: `v^α` does not
involve the position variable.

**Regime.** Every `d`, every `α`, every `v`. -/
theorem periodicX2pi_physMoment (α : Fin d → ℕ) {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => u z v))
    (v : EuclideanSpace ℝ (Fin d)) :
    PeriodicX2pi (fun z : X d => physMoment α u (z, v)) := by
  intro m z
  simp only [physMoment_apply]
  exact congrArg (fun y : ℂ => CylinderFourier.velMonomial α v * y) (hper v m z)

/-- **Every iterated derivative of a position-periodic function is position-periodic.**
A `2π` lattice shift of the position variable is a translation of the product, and
`iteratedFDeriv_comp_add_right` says the iterated derivative commutes with a translation.

**Regime.** Every `d`, every order `j`, every `v`; the whole product `X d × ℝ^d`. -/
theorem periodicX2pi_iteratedFDeriv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {M : X d × EuclideanSpace ℝ (Fin d) → G}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => M (z, v)))
    (j : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    PeriodicX2pi (fun z : X d => iteratedFDeriv ℝ j M (z, v)) := by
  intro m z
  set a : X d × EuclideanSpace ℝ (Fin d) := (twoPiShift m, (0 : EuclideanSpace ℝ (Fin d))) with ha
  have hshift : (fun q : X d × EuclideanSpace ℝ (Fin d) => M (q + a)) = M := by
    funext q
    have hq : q + a = (q.1 + twoPiShift m, q.2) := by
      rw [ha, Prod.mk_add_mk]
      simp
    rw [hq]
    exact hper q.2 m q.1
  have h := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := M) j a (z, v)
  rw [hshift] at h
  have hpt : ((z, v) : X d × EuclideanSpace ℝ (Fin d)) + a = (z + twoPiShift m, v) := by
    rw [ha, Prod.mk_add_mk]
    simp
  rw [hpt] at h
  exact h.symm

/-! ## The moment of a sheared function is the shear of the moment -/

/-- **The shear fixes the velocity variable**, so it commutes with taking a velocity moment.
Pure `funext`; no analysis.

**Regime.** Every `d`, every `α`, every `t`, every `u`. -/
theorem physMoment_comp_physShear (α : Fin d → ℕ) (t : ℝ)
    (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    physMoment α (fun z v => u (z + t • euclideanToX v) v)
      = fun p => physMoment α u (physShear t p) := by
  funext p
  simp [physMoment_apply, physShear_apply]

/-! ## The box integral, and hence the `L²` norm, is shear-invariant -/

/-- **Translation invariance of the box integral, in `ℝ≥0∞` form.** For a continuous nonnegative
`2π`-periodic `g` the lower integral over the box `Q_d` is unchanged by a shift of the argument.
This is `Limit.setIntegral_sourceBox_sub_shift_eq_of_periodic` (`Physical/Field.lean`) moved
across the `∫ ↔ ∫⁻` bridge: continuity plus periodicity make `g` bounded, and `Q_d` has finite
measure, so both sides are `ENNReal.ofReal` of a genuine Bochner integral.

**Regime.** Every `d`, every continuous nonnegative periodic `g`, every shift `a`; the box
`Q_d = (0, 2π]^d`. -/
theorem lintegral_boxMeasure_ofReal_add_shift {g : X d → ℝ} (hc : Continuous g)
    (hnn : ∀ z, 0 ≤ g z) (hp : PeriodicX2pi g) (a : X d) :
    ∫⁻ z, ENNReal.ofReal (g (z + a)) ∂(CylinderFourier.Internal.TorusBox.boxMeasure d)
      = ∫⁻ z, ENNReal.ofReal (g z) ∂(CylinderFourier.Internal.TorusBox.boxMeasure d) := by
  classical
  have hfinbox : (volume : Measure (X d)) (CylinderFourier.Internal.TorusBox.sourceBox d) ≠ ⊤ :=
    volume_sourceBox_ne_top d
  haveI : IsFiniteMeasure ((volume : Measure (X d)).restrict
      (CylinderFourier.Internal.TorusBox.sourceBox d)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfinbox⟩
  have mk : ∀ {f : X d → ℝ}, Continuous f → PeriodicX2pi f →
      Integrable f ((volume : Measure (X d)).restrict
        (CylinderFourier.Internal.TorusBox.sourceBox d)) := by
    intro f hfc hfp
    obtain ⟨C, _, hC⟩ := exists_norm_bound_of_continuous_periodic hfc hfp
    exact Integrable.of_bound hfc.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  have hcshift : Continuous fun z : X d => g (z + a) :=
    hc.comp (continuous_id.add continuous_const)
  have hpshift : PeriodicX2pi fun z : X d => g (z + a) := by
    intro m z
    change g (z + twoPiShift m + a) = g (z + a)
    have hz : z + twoPiShift m + a = z + a + twoPiShift m := by abel
    rw [hz, hp m (z + a)]
  -- the Bochner identity, imported from the complexified translation lemma
  have hC : (∫ z in CylinderFourier.Internal.TorusBox.sourceBox d, ((g (z + a) : ℝ) : ℂ))
      = ∫ z in CylinderFourier.Internal.TorusBox.sourceBox d, ((g z : ℝ) : ℂ) := by
    have hcc : Continuous fun z : X d => ((g z : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp hc
    have hpc : PeriodicX2pi fun z : X d => ((g z : ℝ) : ℂ) := by
      intro m z
      simp only
      rw [hp m z]
    have h := setIntegral_sourceBox_sub_shift_eq_of_periodic hcc hpc (-a)
    simpa only [sub_neg_eq_add] using h
  have hbochner : (∫ z in CylinderFourier.Internal.TorusBox.sourceBox d, g (z + a))
      = ∫ z in CylinderFourier.Internal.TorusBox.sourceBox d, g z := by
    have h1 := Complex.ofRealCLM.integral_comp_comm (mk hcshift hpshift)
    have h2 := Complex.ofRealCLM.integral_comp_comm (mk hc hp)
    simp only [Complex.ofRealCLM_apply] at h1 h2
    have h3 := h1.symm.trans (hC.trans h2)
    exact_mod_cast h3
  change ∫⁻ z, ENNReal.ofReal (g (z + a))
      ∂((volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d))
    = ∫⁻ z, ENNReal.ofReal (g z)
      ∂((volume : Measure (X d)).restrict (CylinderFourier.Internal.TorusBox.sourceBox d))
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (mk hcshift hpshift)
      (Filter.Eventually.of_forall fun z => hnn _),
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (mk hc hp)
      (Filter.Eventually.of_forall hnn), hbochner]

/-- **The shear preserves the lower integral of a continuous nonnegative position-periodic
integrand on `Q_d × ℝ^d`.**  Tonelli in the order "velocity outside, position inside" (the
shift `t·v` is a constant of the inner integral), then
`lintegral_boxMeasure_ofReal_add_shift` fibre by fibre.

**Regime.** Every `d`, every `t`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem lintegral_ofReal_comp_physShear {h : X d × EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : Continuous h) (hnn : ∀ p, 0 ≤ h p)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => h (z, v))) (t : ℝ) :
    ∫⁻ p, ENNReal.ofReal (h (physShear t p)) ∂(physProdMeasure d)
      = ∫⁻ p, ENNReal.ofReal (h p) ∂(physProdMeasure d) := by
  have hmeas : Measurable fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ENNReal.ofReal (h (physShear t p)) :=
    ENNReal.measurable_ofReal.comp (hc.comp (physShear t).continuous).measurable
  have hmeas' : Measurable fun p : X d × EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (h p) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  rw [physProdMeasure_def, MeasureTheory.lintegral_prod_symm _ hmeas.aemeasurable,
    MeasureTheory.lintegral_prod_symm _ hmeas'.aemeasurable]
  refine lintegral_congr fun v => ?_
  have hcv : Continuous fun z : X d => h (z, v) :=
    hc.comp (continuous_id.prodMk continuous_const)
  exact lintegral_boxMeasure_ofReal_add_shift (g := fun z : X d => h (z, v)) hcv
    (fun z => hnn _) (hper v) (t • euclideanToX v)

/-- **The `L²` norm of `Q_d × ℝ^d` is exactly shear-invariant on position-periodic integrands.**

The continuity hypothesis replaces the measurability one a bare `eLpNorm` statement would carry:
the fibrewise box integral is moved by a *Bochner* translation lemma, which needs the integrand
bounded on the box, and continuity plus periodicity is what supplies that.  Every consumer here
applies it to an iterated derivative of a `C^K` function, so it costs nothing.

**Regime.** Every `d`, every `t`, every normed-space-valued continuous position-periodic `F`;
the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem eLpNorm_comp_physShear {G : Type*} [NormedAddCommGroup G]
    {F : X d × EuclideanSpace ℝ (Fin d) → G} (hc : Continuous F)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => F (z, v))) (t : ℝ) :
    eLpNorm (fun p => F (physShear t p)) 2 (physProdMeasure d)
      = eLpNorm F 2 (physProdMeasure d) := by
  have hconv : ∀ x : G, ‖x‖ₑ ^ ((2 : ℝ≥0∞).toReal) = ENNReal.ofReal (‖x‖ ^ 2) := by
    intro x
    have h2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2, ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg x)]
  have hcomp : AEStronglyMeasurable (fun p => F (physShear t p)) (physProdMeasure d) :=
    (hc.comp (physShear t).continuous).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hcomp,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hc.aestronglyMeasurable]
  congr 1
  have key := lintegral_ofReal_comp_physShear (h := fun p => ‖F p‖ ^ 2)
    (hc.norm.pow 2) (fun p => by positivity)
    (fun v => by
      intro m z
      exact congrArg (fun y : G => ‖y‖ ^ 2) (hper v m z)) t
  calc (∫⁻ p, ‖F (physShear t p)‖ₑ ^ ((2 : ℝ≥0∞).toReal) ∂(physProdMeasure d))
      = ∫⁻ p, ENNReal.ofReal (‖F (physShear t p)‖ ^ 2) ∂(physProdMeasure d) := by
        exact lintegral_congr fun p => hconv _
    _ = ∫⁻ p, ENNReal.ofReal (‖F p‖ ^ 2) ∂(physProdMeasure d) := key
    _ = ∫⁻ p, ‖F p‖ₑ ^ ((2 : ℝ≥0∞).toReal) ∂(physProdMeasure d) := by
        exact lintegral_congr fun p => (hconv _).symm

/-- `L²` membership transported across the shear, the form `MemLp.of_le_mul` consumes.

**Regime.** Every `d`, every `t`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem memLp_comp_physShear {G : Type*} [NormedAddCommGroup G]
    {F : X d × EuclideanSpace ℝ (Fin d) → G} (hc : Continuous F)
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => F (z, v))) (t : ℝ)
    (hF : MemLp F 2 (physProdMeasure d)) :
    MemLp (fun p => F (physShear t p)) 2 (physProdMeasure d) := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num : (2 : ℝ≥0∞) ≠ 0),
    eLpNorm_comp_physShear hc hper t]
  exact hF.eLpNorm_lt_top

/-! ## The derivative growth `(1 + |t|)^j` -/

/-- **The whole derivative estimate, in one step and with no induction.**  `physShear t` is a
continuous linear map, so `ContinuousLinearMap.iteratedFDeriv_comp_right` evaluates the `j`-th
derivative of the composite as the `j`-th derivative of `M` at the sheared point, precomposed
with `j` copies of `physShear t`; `norm_physShear_le` then supplies the factor.

**Regime.** Every `d`, every order `j`, every `t`; the whole product `X d × ℝ^d`. -/
theorem norm_iteratedFDeriv_comp_physShear_le {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {M : X d × EuclideanSpace ℝ (Fin d) → G} {j : ℕ}
    (hM : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) M) (t : ℝ) (p : X d × EuclideanSpace ℝ (Fin d)) :
    ‖iteratedFDeriv ℝ j (fun q : X d × EuclideanSpace ℝ (Fin d) => M (physShear t q)) p‖
      ≤ (1 + |t|) ^ j * ‖iteratedFDeriv ℝ j M (physShear t p)‖ := by
  have hfun : (fun q : X d × EuclideanSpace ℝ (Fin d) => M (physShear t q))
      = M ∘ ⇑(physShear t) := rfl
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right (physShear t) hM p le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
  have hnn : (0 : ℝ) ≤ ‖iteratedFDeriv ℝ j M (physShear t p)‖ := norm_nonneg _
  have hb : ‖(physShear t : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (X d × EuclideanSpace ℝ (Fin d)))‖ ≤ 1 + |t| := norm_physShear_le t
  have hpos : (0 : ℝ) ≤ ‖(physShear t : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ]
      (X d × EuclideanSpace ℝ (Fin d)))‖ := norm_nonneg _
  gcongr

/-! ## Blueprint item 19.16 -/

-- The scalar-extraction step over `ℝ` and the `L²` shear invariance are applied at the
-- `ContinuousMultilinearMap` target of `iteratedFDeriv`, where instance resolution is costly;
-- the default budget is not enough even though every individual step is elementary.
set_option maxHeartbeats 4000000 in
/-- **The single-summand form of item 19.16**: each `L²` norm entering `physHkEllNorm` grows by
at most `(1 + |t|)^j` under the shear.  Stated once and spent by `physHkEllNorm_shear_le`.

**Regime.** Every `d`, every `K, L`, every `α` of degree `≤ L`, every `j ≤ K`, every `t`; the
box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem eLpNorm_iteratedFDeriv_physMoment_shear_le {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => u z v))
    (hu : MemPhysHkEll K L u) (t : ℝ) {α : Fin d → ℕ} (_hα : α ∈ multiIndexLeDeg d L) {j : ℕ}
    (hj : j ≤ K) :
    eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j
          (physMoment α (fun z v => u (z + t • euclideanToX v) v)) p) 2 (physProdMeasure d)
      ≤ ENNReal.ofReal ((1 + |t|) ^ j)
        * eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d) := by
  classical
  have hMcd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (physMoment α u) :=
    contDiff_physMoment α (hu.contDiff.of_le (by exact_mod_cast Nat.cast_le.mpr hj))
  have hMcont : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (physMoment α u) p :=
    hMcd.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)
  have hMper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun z : X d => iteratedFDeriv ℝ j (physMoment α u) (z, v) :=
    fun v => periodicX2pi_iteratedFDeriv (periodicX2pi_physMoment α hper) j v
  have hcpos : (0 : ℝ) ≤ (1 + |t|) ^ j := by positivity
  have hLHS : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (physMoment α (fun z v => u (z + t • euclideanToX v) v)) p)
      = fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ j
            (fun q : X d × EuclideanSpace ℝ (Fin d) => physMoment α u (physShear t q)) p := by
    rw [physMoment_comp_physShear α t u]
  rw [hLHS]
  have hstep : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j
        (fun q : X d × EuclideanSpace ℝ (Fin d) =>
          physMoment α u (physShear t q)) p) 2 (physProdMeasure d)
      ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (1 + |t|) ^ j *
            ‖iteratedFDeriv ℝ j (physMoment α u) (physShear t p)‖) 2 (physProdMeasure d) := by
    have hcomp : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞)
        (fun q : X d × EuclideanSpace ℝ (Fin d) => physMoment α u (physShear t q)) :=
      hMcd.comp (physShear t).contDiff
    exact eLpNorm_mono_real
      (hcomp.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).aestronglyMeasurable
      (norm_iteratedFDeriv_comp_physShear_le hMcd t)
  refine hstep.trans ?_
  -- the dominating function is real valued, so the scalar factors out over `ℝ` and the
  -- expensive `IsBoundedSMul` search on the multilinear-map target never happens
  have heq : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (1 + |t|) ^ j * ‖iteratedFDeriv ℝ j (physMoment α u) (physShear t p)‖)
      = ((1 + |t|) ^ j : ℝ) • fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖iteratedFDeriv ℝ j (physMoment α u) (physShear t p)‖ := rfl
  have hnorm : ‖((1 + |t|) ^ j : ℝ)‖ₑ = ENNReal.ofReal ((1 + |t|) ^ j) := by
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg hcpos]
  rw [heq]
  refine le_trans eLpNorm_const_smul_le ?_
  have hcomp : AEStronglyMeasurable
      (fun p => iteratedFDeriv ℝ j (physMoment α u) (physShear t p)) (physProdMeasure d) :=
    (hMcont.comp (physShear t).continuous).aestronglyMeasurable
  rw [hnorm, eLpNorm_norm _ hcomp,
    eLpNorm_comp_physShear hMcont hMper t]

-- Same cause as the previous declaration: `MemLp` transport across the shear is applied at the
-- `ContinuousMultilinearMap` target of `iteratedFDeriv`, whose instance resolution is costly.
set_option maxHeartbeats 1000000 in
/-- **Blueprint item 19.16, membership half.**  The free-transport shear preserves the physical
moment-Sobolev class `H^K_L(Q_d × ℝ^d)`.

The periodicity hypothesis is an addition to the blueprint's statement; see the module
docstring for why it is necessary (the shear preserves the box *integral*, not the box).

**Regime.** Every `d`, every `K, L : ℕ`, every `t : ℝ`; the box `Q_d = (0, 2π]^d` times
`ℝ^d`. -/
theorem memPhysHkEll_shear {K L : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => u z v))
    (hu : MemPhysHkEll K L u) (t : ℝ) :
    MemPhysHkEll K L (fun z v => u (z + t • euclideanToX v) v) := by
  classical
  refine ⟨?_, ?_⟩
  · have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        u (p.1 + t • euclideanToX p.2) p.2)
        = (fun q : X d × EuclideanSpace ℝ (Fin d) => u q.1 q.2) ∘ (physShear t) := by
      funext p; rfl
    rw [hfun]
    have hsm : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
        (⇑(physShear t) : X d × EuclideanSpace ℝ (Fin d) → X d × EuclideanSpace ℝ (Fin d)) :=
      ContinuousLinearMap.contDiff (physShear (d := d) t)
    exact hu.contDiff.comp hsm
  · intro α hα j hj
    have hMcd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (physMoment α u) := by
      refine contDiff_physMoment α ?_
      exact hu.contDiff.of_le (by exact_mod_cast Nat.cast_le.mpr hj)
    have hMcont : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment α u) p :=
      hMcd.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)
    have hMper : ∀ v : EuclideanSpace ℝ (Fin d),
        PeriodicX2pi fun z : X d => iteratedFDeriv ℝ j (physMoment α u) (z, v) :=
      fun v => periodicX2pi_iteratedFDeriv (periodicX2pi_physMoment α hper) j v
    have hbase : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment α u) (physShear t p)) 2 (physProdMeasure d) :=
      memLp_comp_physShear hMcont hMper t (hu.memLp hα hj)
    have hdom : MemLp (((1 + |t|) ^ j : ℝ) •
        fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ j (physMoment α u) (physShear t p)) 2 (physProdMeasure d) :=
      hbase.const_smul _
    have hcomp : physMoment α (fun z v => u (z + t • euclideanToX v) v)
        = fun p => (physMoment α u) (physShear t p) := physMoment_comp_physShear α t u
    have hcpos : (0 : ℝ) ≤ (1 + |t|) ^ j := by positivity
    have hmeasf : AEStronglyMeasurable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment α (fun z v => u (z + t • euclideanToX v) v)) p)
        (physProdMeasure d) := by
      rw [hcomp]
      have hcd : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞)
          (fun q : X d × EuclideanSpace ℝ (Fin d) => (physMoment α u) (physShear t q)) :=
        hMcd.comp (ContinuousLinearMap.contDiff (physShear (d := d) t))
      exact (hcd.continuous_iteratedFDeriv (by exact_mod_cast le_rfl)).aestronglyMeasurable
    refine hdom.mono hmeasf (Filter.Eventually.of_forall fun p => ?_)
    rw [Pi.smul_apply, hcomp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hcpos]
    exact norm_iteratedFDeriv_comp_physShear_le hMcd t p

/-- **Blueprint item 19.16, norm half.**  The source's displayed finite quantity grows by at
most `(1 + |t|)^K` under the free-transport shear.  Kept separate from
`memPhysHkEll_shear` because this is the inequality the horizon-uniform constant is built from,
and `AGENTS.md` wants the constant bound outside the binders.

**Regime.** Every `d`, every `K, L : ℕ`, every `t : ℝ`; the box `Q_d = (0, 2π]^d` times
`ℝ^d`. -/
theorem physHkEllNorm_shear_le {K L : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => u z v))
    (hu : MemPhysHkEll K L u) (t : ℝ) :
    physHkEllNorm K L (fun z v => u (z + t • euclideanToX v) v)
      ≤ (1 + |t|) ^ K * physHkEllNorm K L u := by
  classical
  have hone : (1 : ℝ) ≤ 1 + |t| := by have := abs_nonneg t; linarith
  have hKpos : (0 : ℝ) ≤ (1 + |t|) ^ K := by positivity
  rw [physHkEllNorm, physHkEllNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun α hα => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hfin : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d) ≠ ⊤ :=
    eLpNorm_ne_top_of_memPhysHkEll hu hα hjK
  have hbound := eLpNorm_iteratedFDeriv_physMoment_shear_le hper hu t hα hjK
  have htop : ENNReal.ofReal ((1 + |t|) ^ j)
      * eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hmono := ENNReal.toReal_mono htop hbound
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hmono
  refine hmono.trans ?_
  have hpow : (1 + |t|) ^ j ≤ (1 + |t|) ^ K := pow_le_pow_right₀ hone hjK
  have hnn : (0 : ℝ) ≤ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d)).toReal :=
    ENNReal.toReal_nonneg
  exact mul_le_mul_of_nonneg_right hpow hnn

/-- **The horizon-uniform form Layer C calls**, with the constant `C = (1 + T)^K` bound
**before** the profile and before `t` (`AGENTS.md`: constants uniform-by-type).

**Regime.** Every `d`, every `K, L : ℕ`, every horizon `0 ≤ T`; the box `Q_d = (0, 2π]^d`
times `ℝ^d`. -/
theorem exists_physHkEllNorm_shear_bound {K L : ℕ} {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ,
      (∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi (fun z : X d => u z v)) →
        MemPhysHkEll K L u → ∀ t ∈ Set.Icc (0 : ℝ) T,
          physHkEllNorm K L (fun z v => u (z + t • euclideanToX v) v)
            ≤ C * physHkEllNorm K L u := by
  refine ⟨(1 + T) ^ K, by positivity, fun u hper hu t ht => ?_⟩
  refine (physHkEllNorm_shear_le hper hu t).trans ?_
  have habs : |t| = t := abs_of_nonneg ht.1
  have hone : (1 : ℝ) ≤ 1 + |t| := by have := abs_nonneg t; linarith
  have hle : (1 + |t|) ^ K ≤ (1 + T) ^ K := by
    refine pow_le_pow_left₀ (by linarith [abs_nonneg t]) ?_ K
    rw [habs]
    linarith [ht.2]
  exact mul_le_mul_of_nonneg_right hle (physHkEllNorm_nonneg K L u)

end

end Limit

end LandauDamping
