import LandauDamping.Limit.DatumBridge.PhysicalClass
import LandauDamping.Limit.EquilibriumBridge.SchwartzMoments

/-!
# The datum bridge — a velocity-only Schwartz profile is in the physical class at every order

`Limit.MemPhysSchwartz` is the datum bridge's smoothness hypothesis, and until this module the
only function known to satisfy it was `0`. This module supplies the first genuine family: a
function of the velocity alone,

    u (x, v) = g v ,     g : 𝓢(ℝ^d, ℂ) ,

lies in `Limit.MemPhysHkEll K L` at **every** pair of orders.

## The two facts it takes

* **A Schwartz map's iterated derivatives are square-integrable**
  (`Limit.integrable_norm_iteratedFDeriv_sq`). `SchwartzMap.decay'` at the two orders `0` and
  `d + 1` bounds `⟨v⟩^{d+1}·‖∂^j g(v)‖²` uniformly, and `⟨v⟩^{-(d+1)}` is integrable in `ℝ^d`
  (`Limit.integrable_jbr_rpow_neg` at `d < d+1`). No Schwartz-space structure on the
  derivative is needed — only the decay estimates the structure already carries.
* **The position leg costs nothing.** `physMoment α u = (v^α·g) ∘ Prod.snd`, so
  `ContinuousLinearMap.iteratedFDeriv_comp_right` writes its iterated derivative as the velocity
  one precomposed with `snd`, whose norm is at most `1`
  (`ContinuousLinearMap.norm_snd_le`). The `L²` statement on `Q_d × ℝ^d` then follows from the
  velocity one by `Integrable.comp_snd`, legitimate because the box measure is finite.

## Regime

Every `d`, every Schwartz `g`, every pair of orders `(K, L)`, every multi-index and every
differentiation order. No time, no Gevrey, no smallness.

## Source

`cleanLD.tex` `thm:MV` (`:124`), the "for every smooth `h_in`" binder — this is the
non-vacuity half of that reading. Helpers throughout; no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

-- Same local priority bump `Physical/CoeffRegularity.lean` carries: without it the
-- `SecondCountableTopologyEither` side condition on `AEStronglyMeasurable` reports a
-- (deterministic) typeclass timeout on the product `X d × ℝ^d`.
attribute [local instance 101] secondCountableTopologyEither_of_left

noncomputable section

variable {d : ℕ}

/-! ## A Schwartz map's iterated derivatives are square-integrable -/

/-- **Every iterated derivative of a Schwartz map is in `L²(ℝ^d)`.**

`SchwartzMap.decay'` at order `0` bounds `‖∂^j g‖` and at order `d+1` bounds `‖v‖^{d+1}‖∂^j g‖`;
together they bound `⟨v⟩^{d+1}‖∂^j g(v)‖²` uniformly, and `⟨v⟩^{-(d+1)}` is integrable.

Regime: every `d`, every Schwartz `g`, every order `j`. -/
theorem integrable_norm_iteratedFDeriv_sq (G : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ)
    (j : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖iteratedFDeriv ℝ j (⇑G) v‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨C0, hC0⟩ := G.decay' 0 j
  obtain ⟨Cn, hCn⟩ := G.decay' (d + 1) j
  have hC0' : ∀ v : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ j (⇑G) v‖ ≤ C0 := by
    intro v
    change ‖iteratedFDeriv ℝ j G.toFun v‖ ≤ C0
    simpa only [pow_zero, one_mul] using hC0 v
  have hC00 : (0 : ℝ) ≤ C0 := le_trans (norm_nonneg _) (hC0' 0)
  have hCn0 : (0 : ℝ) ≤ Cn := by
    refine le_trans ?_ (hCn 0)
    positivity
  set M : ℝ := 2 ^ (d + 1) * (C0 * (C0 + Cn)) with hM
  have hM0 : (0 : ℝ) ≤ M := by rw [hM]; positivity
  have hsmj : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (⇑G) :=
    CoordSobolev.contDiff_nat_of_infty (G.smooth ⊤) j
  have hcont : Continuous fun v : EuclideanSpace ℝ (Fin d) => ‖iteratedFDeriv ℝ j (⇑G) v‖ ^ 2 :=
    ((hsmj.continuous_iteratedFDeriv le_rfl).norm).pow 2
  have hmaj : Integrable
      (fun v : EuclideanSpace ℝ (Fin d) => M * jbr v ^ (-((d : ℝ) + 1)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hd : (d : ℝ) < (d : ℝ) + 1 := by linarith
    exact (integrable_jbr_rpow_neg (d := d) hd).const_mul M
  refine hmaj.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  -- the pointwise bound, in the form `⟨v⟩^{d+1}·‖·‖² ≤ M`
  have hjpos : (0 : ℝ) < jbr v := jbr_pos v
  have hkey : jbr v ^ ((d : ℝ) + 1) * ‖iteratedFDeriv ℝ j (⇑G) v‖ ^ 2 ≤ M := by
    have hnat : jbr v ^ ((d : ℝ) + 1) = jbr v ^ (d + 1 : ℕ) := by
      rw [← Real.rpow_natCast (jbr v) (d + 1)]
      norm_num
    have hle1 : jbr v ^ (d + 1 : ℕ) ≤ (1 + ‖v‖) ^ (d + 1 : ℕ) :=
      pow_le_pow_left₀ hjpos.le (jbr_le_one_add_norm v) (d + 1)
    have hle2 : (1 + ‖v‖) ^ (d + 1 : ℕ) ≤ 2 ^ (d + 1) * (1 + ‖v‖ ^ (d + 1)) :=
      one_add_pow_le_two_pow_mul (d + 1) (norm_nonneg v)
    have hA0 : (0 : ℝ) ≤ ‖iteratedFDeriv ℝ j (⇑G) v‖ := norm_nonneg _
    have hsq : ‖iteratedFDeriv ℝ j (⇑G) v‖ ^ 2 ≤ C0 * ‖iteratedFDeriv ℝ j (⇑G) v‖ := by
      have := hC0' v
      nlinarith
    have hpowbd : ‖v‖ ^ (d + 1) * ‖iteratedFDeriv ℝ j (⇑G) v‖ ≤ Cn := hCn v
    have hstep : (1 + ‖v‖ ^ (d + 1)) * ‖iteratedFDeriv ℝ j (⇑G) v‖ ≤ C0 + Cn := by
      have h1 := hC0' v
      nlinarith
    calc jbr v ^ ((d : ℝ) + 1) * ‖iteratedFDeriv ℝ j (⇑G) v‖ ^ 2
        = jbr v ^ (d + 1 : ℕ) * ‖iteratedFDeriv ℝ j (⇑G) v‖ ^ 2 := by rw [hnat]
      _ ≤ (2 ^ (d + 1) * (1 + ‖v‖ ^ (d + 1)))
            * (C0 * ‖iteratedFDeriv ℝ j (⇑G) v‖) := by
          refine mul_le_mul (le_trans hle1 hle2) hsq (by positivity) (by positivity)
      _ = 2 ^ (d + 1) * (C0 * ((1 + ‖v‖ ^ (d + 1))
            * ‖iteratedFDeriv ℝ j (⇑G) v‖)) := by ring
      _ ≤ 2 ^ (d + 1) * (C0 * (C0 + Cn)) := by
          have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (d + 1) := by positivity
          have := mul_le_mul_of_nonneg_left hstep hC00
          nlinarith
      _ = M := by rw [hM]
  have hjrpow : (0 : ℝ) < jbr v ^ ((d : ℝ) + 1) := Real.rpow_pos_of_pos hjpos _
  rw [Real.rpow_neg hjpos.le, ← div_eq_mul_inv, le_div_iff₀ hjrpow]
  calc ‖iteratedFDeriv ℝ j (⇑G) v‖ ^ 2 * jbr v ^ ((d : ℝ) + 1)
      = jbr v ^ ((d : ℝ) + 1) * ‖iteratedFDeriv ℝ j (⇑G) v‖ ^ 2 := mul_comm _ _
    _ ≤ M := hkey

/-! ## The velocity moment of a Schwartz profile, as a Schwartz map -/

/-- `v^α·g`, as a `SchwartzMap`: `Limit.momentSchwartz` divided by the constant it carries. -/
def velMomentSchwartz (α : Fin d → ℕ) (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ :=
  (((-(2 * (Real.pi : ℂ) * Complex.I)) ^ (∑ i, α i))⁻¹ : ℂ) • momentSchwartz α g

theorem velMomentSchwartz_apply (α : Fin d → ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (v : EuclideanSpace ℝ (Fin d)) :
    velMomentSchwartz α g v = CylinderFourier.velMonomial α v * g v := by
  have hne : ((-(2 * (Real.pi : ℂ) * Complex.I)) ^ (∑ i, α i)) ≠ 0 := by
    refine pow_ne_zero _ ?_
    simp only [ne_eq, neg_eq_zero, mul_eq_zero, Complex.I_ne_zero, or_false]
    simp [Real.pi_ne_zero]
  rw [velMomentSchwartz, SchwartzMap.smul_apply, momentSchwartz_apply, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hne, one_mul, coordMonomial_eq_velMonomial]

/-! ## The class membership -/

/-- **A velocity-only Schwartz profile is in the physical class at every pair of orders.**

The joint smoothness is the Schwartz map's, composed with `Prod.snd`. The `L²` clause is
`integrable_norm_iteratedFDeriv_sq` for `v^α·g` (`velMomentSchwartz`), transported to the product
by `Integrable.comp_snd` (the box measure is finite) after
`ContinuousLinearMap.iteratedFDeriv_comp_right` reduces the product's iterated derivative to the
velocity one precomposed with `snd`.

Regime: every `d`, every Schwartz `g`. -/
theorem memPhysSchwartz_velocityProfile (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    MemPhysSchwartz (fun (_ : X d) (v : EuclideanSpace ℝ (Fin d)) => g v) := by
  intro K L
  refine ⟨CoordSobolev.contDiff_nat_of_infty ((g.smooth ⊤).comp contDiff_snd) K, ?_⟩
  intro α _ j _
  set G : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := velMomentSchwartz α g with hG
  have hfun : physMoment α (fun (_ : X d) (v : EuclideanSpace ℝ (Fin d)) => g v)
      = (fun p : X d × EuclideanSpace ℝ (Fin d) => G p.2) := by
    funext p
    rw [physMoment_apply, hG, velMomentSchwartz_apply]
  rw [hfun]
  -- the iterated derivative of `G ∘ snd`
  set L' : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d)) with hL'
  have hcomp : (fun p : X d × EuclideanSpace ℝ (Fin d) => G p.2) = (⇑G) ∘ L' := rfl
  have hsmjG : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (⇑G) :=
    CoordSobolev.contDiff_nat_of_infty (G.smooth ⊤) j
  have hsmP : ContDiff ℝ ∞ (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) :=
    (G.smooth ⊤).comp contDiff_snd
  have hsmPj : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞)
      (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) :=
    CoordSobolev.contDiff_nat_of_infty hsmP j
  have hnormle : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ j (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) p‖
        ≤ ‖iteratedFDeriv ℝ j (⇑G) p.2‖ := by
    intro p
    rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L' hsmjG p le_rfl]
    refine le_trans (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _) ?_
    have hprod : (∏ _i : Fin j, ‖L'‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _)
        (ContinuousLinearMap.norm_snd_le ℝ (X d) (EuclideanSpace ℝ (Fin d)))
    calc ‖iteratedFDeriv ℝ j (⇑G) (L' p)‖ * ∏ _i : Fin j, ‖L'‖
        ≤ ‖iteratedFDeriv ℝ j (⇑G) (L' p)‖ * 1 :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      _ = ‖iteratedFDeriv ℝ j (⇑G) p.2‖ := by
          rw [mul_one, hL']
          simp
  -- the `L²` statement on the product
  have hcontP : Continuous fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (fun q : X d × EuclideanSpace ℝ (Fin d) => G q.2) p :=
    hsmPj.continuous_iteratedFDeriv le_rfl
  rw [memLp_two_iff_integrable_sq_norm hcontP.aestronglyMeasurable]
  have hmaj : Integrable
      (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖iteratedFDeriv ℝ j (⇑G) p.2‖ ^ 2)
      (physProdMeasure d) := by
    rw [physProdMeasure_def]
    exact (integrable_norm_iteratedFDeriv_sq G j).comp_snd _
  refine hmaj.mono' (hcontP.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) (hnormle p) 2

end

end Limit

end LandauDamping
