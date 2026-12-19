import LandauDamping.Limit.Existence.Barrier.L2Class
import LandauDamping.Physical.CompetitorFibre
import LandauDamping.Physical.Inversion

/-!
# The synthesis inverts the analysis at a physical competitor

This module discharges the last hypothesis of `Limit.profileReconstruction_physCoeff_at` from
`Limit.MemPhysHkEll` and lands item 19.9's conclusion at a member of the physical class:

    profileReconstruction (physCoeff u) z v = u z v   for almost every `z`, every `v`.

## Why "almost every `z`"

Five of the six hypotheses hold at every position — four from
`LandauDamping/Physical/CompetitorFibre.lean`, and continuity of the fibre `u z` itself directly
from `Limit.contDiff_velocityFibre`.  The sixth,
`Integrable (velocitySynthesis (u z))`, is different in kind: it asks for **velocity decay at a
fixed position**, and the only route to it from a Sobolev class is

* velocity smoothness of the fibre `u z` — the frequency decay `⟨ξ⟩^{-s}‖𝒜(u z)‖`, which needs
  `∂_{vᵢ}^s (u z)` in `L¹(ℝ^d)`, **at that `z`**; then
* the position-Sobolev embedding, to turn the joint `L¹` bound into a bound at every `z`.

The second step applies the embedding to a *velocity-differentiated* object, so it needs mixed
position–velocity derivatives `∂_x^{2N} ∂_v^{s}`, which `Limit.MemPhysHkEll` does control but only
through an `iteratedFDeriv`-of-`iteratedFDeriv` comparison this layer does not have.  Fubini gives
the same bound at almost every `z` for free, so that is what is proved here.

This costs nothing downstream.  The physical uniqueness clause compares two functions that are
**continuous in the position variable**, so a null set of positions is recovered by continuity —
and the comparison function on the constructed side is the ε-limit layer's classical solution,
whose joint continuity is already landed.

## Main results

* `integrable_velocityAnalysis_of_stepHyp` — the frequency profile of a velocity-smooth,
  velocity-integrable fibre is integrable, at `d < s`.
* `ae_integrable_velocitySynthesis_of_memPhysHkEll` — hypothesis 3 of item 19.9, almost everywhere.
* `ae_profileReconstruction_physCoeff_of_memPhysHkEll` — item 19.9 at the physical class.
* `ae_profileReconstruction_physCoeff_of_floors` — the same at the class floors
  `Limit.physClassFloorK` / `Limit.physClassFloorL`, with the orders chosen.

## Regime

Every `d`, `K`, `L`; a position order `N` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`; a velocity order
`s` with `d < s`, `s + 1 ≤ K`; and `d < 2L`.  At the class floors `N = s = d + 1` works, so the
whole module costs `2d + 3` of the available `5d + 6` orders.  No horizon, no time, no equation.

## Fidelity

Helpers; no source label.  Register entry `MATH-R9-reconstruction-injectivity` is the one this
module finally uses.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The integrable majorant in the velocity frequency -/

/-- **`⟨ξ⟩^{-s}` is integrable on `ℝ^d` exactly above `s = d`**, in the natural-power spelling.

`Limit.integrable_jbr_rpow_neg` read through
`CylinderFourier.velocityBracket ξ = ⟨ξ⟩ = (1 + |ξ|²)^{1/2}`.

Regime: every `d` and every `s` with `d < s`. -/
theorem integrable_velocityBracket_natPow_inv {s : ℕ} (hd : d < s) :
    Integrable (fun xi : EuclideanSpace ℝ (Fin d) =>
      (CylinderFourier.velocityBracket xi ^ s : ℝ)⁻¹)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hds : (d : ℝ) < (s : ℝ) := by exact_mod_cast hd
  have h := integrable_jbr_rpow_neg (d := d) (q0 := (s : ℝ)) hds
  refine h.congr (Filter.Eventually.of_forall fun xi => ?_)
  have hjbr : jbr xi = CylinderFourier.velocityBracket xi := by
    rw [CylinderFourier.velocityBracket_eq_sqrt]
    rfl
  have hpos : (0 : ℝ) < CylinderFourier.velocityBracket xi :=
    CylinderFourier.velocityBracket_pos xi
  show jbr xi ^ (-(s : ℝ)) = (CylinderFourier.velocityBracket xi ^ s : ℝ)⁻¹
  rw [hjbr, Real.rpow_neg hpos.le, Real.rpow_natCast]

/-! ## Continuity of the fibre transform in the frequency -/

/-- **The velocity analysis map of an integrable function is continuous.**  Dominated convergence
against `‖g‖`; the character is unimodular and continuous in the frequency.

Regime: every `d`, every `g ∈ L¹(ℝ^d)`. -/
theorem continuous_velocityAnalysis {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (velocityAnalysis g) := by
  have heq : velocityAnalysis g
      = fun xi : EuclideanSpace ℝ (Fin d) => ∫ v : EuclideanSpace ℝ (Fin d),
          g v * Complex.exp (-(Complex.I * ((⟪xi, v⟫ : ℝ) : ℂ))) := rfl
  rw [heq]
  refine continuous_of_dominated
    (fun xi => hg.aestronglyMeasurable.mul
      (continuous_velocityChar xi).aestronglyMeasurable)
    (fun xi => Filter.Eventually.of_forall fun v => ?_) hg.norm
    (Filter.Eventually.of_forall fun v => ?_)
  · rw [norm_mul, norm_exp_neg_I_mul_ofReal, mul_one]
  · refine continuous_const.mul ?_
    refine Complex.continuous_exp.comp ?_
    refine (continuous_const.mul ?_).neg
    exact Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)

/-! ## The frequency decay of a velocity-smooth fibre -/

/-- **The velocity multiplier, summed over the `d` coordinate directions.**

    ⟨ξ⟩^s·‖𝒜 g (ξ)‖ ≤ C_{d,s}·( ∫‖g‖ + ∑ᵢ ∫‖∂_{vᵢ}^s g‖ ) ,

uniformly in the frequency.  Each coordinate multiplier is
`Limit.velocityAnalysis_iterate_velocityStepDeriv`; the bracket is compared to the coordinate
powers by `Limit.velocityBracket_pow_le_one_add_coordPow`, which is the only place the dimensional
constant enters.

Regime: every `d`, `s`, `ξ`; `g` with the three fibrewise conditions at every order below `s`. -/
theorem velocityBracket_pow_mul_norm_velocityAnalysis_le {s : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hstep : ∀ (i : Fin d) (m : ℕ), m ≤ s →
      Integrable ((velocityStepDeriv i)^[m] g) volume
        ∧ Differentiable ℝ ((velocityStepDeriv i)^[m] g)
        ∧ Integrable (fderiv ℝ ((velocityStepDeriv i)^[m] g)) volume)
    (xi : EuclideanSpace ℝ (Fin d)) :
    (CylinderFourier.velocityBracket xi ^ s : ℝ) * ‖velocityAnalysis g xi‖
      ≤ physMomentDomConst d s *
        ((∫ v : EuclideanSpace ℝ (Fin d), ‖g v‖)
          + ∑ i : Fin d, ∫ v : EuclideanSpace ℝ (Fin d),
              ‖(velocityStepDeriv i)^[s] g v‖) := by
  classical
  have hA0 : (0 : ℝ) ≤ ‖velocityAnalysis g xi‖ := norm_nonneg _
  -- the zeroth-order bound
  have h0 : ‖velocityAnalysis g xi‖ ≤ ∫ v : EuclideanSpace ℝ (Fin d), ‖g v‖ :=
    norm_velocityAnalysis_le g xi
  -- the `s`-th order bound in each coordinate direction
  have hcoord : ∀ i : Fin d, |xi i| ^ s * ‖velocityAnalysis g xi‖
      ≤ ∫ v : EuclideanSpace ℝ (Fin d), ‖(velocityStepDeriv i)^[s] g v‖ := by
    intro i
    have hmul := velocityAnalysis_iterate_velocityStepDeriv i s
      (fun m hm => hstep i m hm.le) xi
    have hnorm : ‖velocityAnalysis ((velocityStepDeriv i)^[s] g) xi‖
        = |xi i| ^ s * ‖velocityAnalysis g xi‖ := by
      rw [hmul, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs]
    rw [← hnorm]
    exact norm_velocityAnalysis_le _ xi
  -- the bracket against the coordinate powers
  have harith : (CylinderFourier.velocityBracket xi ^ s : ℝ)
      ≤ physMomentDomConst d s * (1 + ∑ i : Fin d, |xi i| ^ s) := by
    have h := velocityBracket_pow_le_one_add_coordPow (d := d) s ((0 : X d), xi)
    simpa using h
  have hCnn : (0 : ℝ) ≤ physMomentDomConst d s := physMomentDomConst_nonneg d s
  calc (CylinderFourier.velocityBracket xi ^ s : ℝ) * ‖velocityAnalysis g xi‖
      ≤ (physMomentDomConst d s * (1 + ∑ i : Fin d, |xi i| ^ s)) * ‖velocityAnalysis g xi‖ :=
        mul_le_mul_of_nonneg_right harith hA0
    _ = physMomentDomConst d s *
          (‖velocityAnalysis g xi‖ + ∑ i : Fin d, |xi i| ^ s * ‖velocityAnalysis g xi‖) := by
        rw [← Finset.sum_mul]
        ring
    _ ≤ physMomentDomConst d s *
          ((∫ v : EuclideanSpace ℝ (Fin d), ‖g v‖)
            + ∑ i : Fin d, ∫ v : EuclideanSpace ℝ (Fin d),
                ‖(velocityStepDeriv i)^[s] g v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ hCnn
        exact add_le_add h0 (Finset.sum_le_sum fun i _ => hcoord i)

/-- **Hypothesis 3 of item 19.9, on a single fibre.**  `s > d` velocity derivatives in `L¹` give
`⟨ξ⟩^{-s}` decay of the frequency profile, which is integrable exactly there.

Regime: every `d`, `s` with `d < s`; `g` velocity-smooth and velocity-integrable through order
`s`. -/
theorem integrable_velocityAnalysis_of_stepHyp {s : ℕ} (hds : d < s)
    {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hstep : ∀ (i : Fin d) (m : ℕ), m ≤ s →
      Integrable ((velocityStepDeriv i)^[m] g) volume
        ∧ Differentiable ℝ ((velocityStepDeriv i)^[m] g)
        ∧ Integrable (fderiv ℝ ((velocityStepDeriv i)^[m] g)) volume) :
    Integrable (velocityAnalysis g) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  classical
  set A : ℝ := physMomentDomConst d s *
    ((∫ v : EuclideanSpace ℝ (Fin d), ‖g v‖)
      + ∑ i : Fin d, ∫ v : EuclideanSpace ℝ (Fin d), ‖(velocityStepDeriv i)^[s] g v‖) with hA
  have hA0 : (0 : ℝ) ≤ A := by
    have h1 : (0 : ℝ) ≤ ∫ v : EuclideanSpace ℝ (Fin d), ‖g v‖ :=
      integral_nonneg fun v => norm_nonneg _
    have h2 : (0 : ℝ) ≤ ∑ i : Fin d, ∫ v : EuclideanSpace ℝ (Fin d),
        ‖(velocityStepDeriv i)^[s] g v‖ :=
      Finset.sum_nonneg fun i _ => integral_nonneg fun v => norm_nonneg _
    rw [hA]
    exact mul_nonneg (physMomentDomConst_nonneg d s) (by linarith)
  refine Integrable.mono' ((integrable_velocityBracket_natPow_inv (d := d) hds).const_mul A)
    (continuous_velocityAnalysis hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun xi => ?_)
  have hpos : (0 : ℝ) < CylinderFourier.velocityBracket xi ^ s := by
    have h1 : (0 : ℝ) < CylinderFourier.velocityBracket xi :=
      CylinderFourier.velocityBracket_pos xi
    positivity
  have hbd := velocityBracket_pow_mul_norm_velocityAnalysis_le hstep xi
  rw [← hA] at hbd
  rw [le_mul_inv_iff₀ hpos]
  linarith [hbd]

/-! ## The fibrewise velocity hypotheses at almost every position -/

/-- **The three fibrewise velocity conditions hold at almost every position.**

The three are the hypothesis list of `Limit.velocityAnalysis_iterate_velocityStepDeriv`.  Each is
a Fubini consequence of a joint `L¹` bound on `Limit.MemPhysHkEll`'s own `iteratedFDeriv`, except
differentiability, which is available at every position from joint smoothness.  This is the
`β = 0` case of the argument inside
`Limit.physCoeff_iteratedVelocityDeriv_of_memPhysHkEll`, packaged so that a *fibre* may quote it.

Regime: every `d`, `K`, `L`, `s` with `s + 1 ≤ K` and `d < 2L`. -/
theorem ae_velocityStepHyp_of_memPhysHkEll {K L : ℕ} (s : ℕ) (hsK : s + 1 ≤ K) (hL : d < 2 * L)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) :
    ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      ∀ (i : Fin d) (m : ℕ), m ≤ s →
        Integrable ((velocityStepDeriv i)^[m] (u x)) volume
          ∧ Differentiable ℝ ((velocityStepDeriv i)^[m] (u x))
          ∧ Integrable (fderiv ℝ ((velocityStepDeriv i)^[m] (u x))) volume := by
  classical
  have hmon : ∀ v : EuclideanSpace ℝ (Fin d),
      CylinderFourier.velMonomial (0 : Fin d → ℕ) v = 1 := by
    intro v
    rw [CylinderFourier.velMonomial]
    exact Finset.prod_eq_one fun i _ => by simp
  have hw : (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
      CylinderFourier.velMonomial (0 : Fin d → ℕ) v * u x v) = u := by
    funext x v
    rw [hmon v, one_mul]
  have hjointK : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := hu.contDiff
  -- the joint `L¹` bound on the class's own derivatives, at `β = 0`
  have hdom : ∀ m : ℕ, m ≤ K →
      Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖iteratedFDeriv ℝ m (fun q : X d × EuclideanSpace ℝ (Fin d) => u q.1 q.2) p‖)
        (physProdMeasure d) := by
    intro m hm
    have h := integrable_norm_iteratedFDeriv_physMoment (d := d) (K := K) (L := L) (m := m)
      hm hu (β := (0 : Fin d → ℕ)) (by simp) (by simpa using hL)
    rwa [physMoment_zero] at h
  -- (a) the iterate is integrable at almost every position
  have hstepInt : ∀ (i : Fin d) (m : ℕ), m ≤ s →
      ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
        Integrable ((velocityStepDeriv i)^[m] (u x)) volume := by
    intro i m hm
    have hjoint := integrable_iteratedVelocityDeriv_physMoment (d := d) (K := K) (L := L)
      (m := m) (by omega) hu (β := (0 : Fin d → ℕ)) (by simp) (by simpa using hL) i
    rw [hw] at hjoint
    have hprod : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedVelocityDeriv i m u p.1 p.2)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
      rw [← physProdMeasure_def]
      exact hjoint
    exact hprod.prod_right_ae
  -- (b) the iterate is differentiable at every position
  have hstepDiff : ∀ (i : Fin d) (m : ℕ), m ≤ s → ∀ x : X d,
      Differentiable ℝ ((velocityStepDeriv i)^[m] (u x)) := by
    intro i m hm x
    have hfib : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (u x) :=
      contDiff_velocityFibre (K := m + 1)
        (hjointK.of_le (by exact_mod_cast (by omega : m + 1 ≤ K))) x
    have h1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) ((velocityStepDeriv i)^[m] (u x)) :=
      contDiff_iterate_velocityStepDeriv i m 1 hfib
    exact h1.differentiable (by exact_mod_cast Nat.one_ne_zero)
  -- (c) the iterate's Fréchet derivative is integrable at almost every position
  have hstepFD : ∀ (i : Fin d) (m : ℕ), m ≤ s →
      ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
        Integrable (fderiv ℝ ((velocityStepDeriv i)^[m] (u x))) volume := by
    intro i m hm
    have hprod : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (d : ℝ) * ‖iteratedFDeriv ℝ (m + 1)
          (fun q : X d × EuclideanSpace ℝ (Fin d) => u q.1 q.2) p‖)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
      rw [← physProdMeasure_def]
      exact (hdom (m + 1) (by omega)).const_mul _
    filter_upwards [hprod.prod_right_ae] with x hx
    have hfib : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (u x) :=
      contDiff_velocityFibre (K := m + 1)
        (hjointK.of_le (by exact_mod_cast (by omega : m + 1 ≤ K))) x
    have h1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) ((velocityStepDeriv i)^[m] (u x)) :=
      contDiff_iterate_velocityStepDeriv i m 1 hfib
    refine Integrable.mono' hx
      (h1.continuous_fderiv (by exact_mod_cast Nat.one_ne_zero)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have hsum := norm_le_sum_norm_apply_single
      (fderiv ℝ ((velocityStepDeriv i)^[m] (u x)) v)
    have hterm : ∀ j : Fin d,
        ‖fderiv ℝ ((velocityStepDeriv i)^[m] (u x)) v (EuclideanSpace.single j (1 : ℝ))‖
          ≤ ‖iteratedFDeriv ℝ (m + 1)
              (fun q : X d × EuclideanSpace ℝ (Fin d) => u q.1 q.2) (x, v)‖ := by
      intro j
      have hstep0 : ‖velocityStepDeriv j ((velocityStepDeriv i)^[m] (u x)) v‖
          ≤ ‖iteratedFDeriv ℝ 1 ((velocityStepDeriv i)^[m] (u x)) v‖ := by
        have h := norm_iteratedFDeriv_velocityStepDeriv_le (d := d) j
          (n := 0) (g := (velocityStepDeriv i)^[m] (u x)) (by simpa using h1) v
        simpa using h
      have hstep1 : ‖iteratedFDeriv ℝ 1 ((velocityStepDeriv i)^[m] (u x)) v‖
          ≤ ‖iteratedFDeriv ℝ (1 + m) (u x) v‖ := by
        refine norm_iteratedFDeriv_iterate_velocityStepDeriv_le i 1 m ?_ v
        have hcast : (1 + m : ℕ) = (m + 1 : ℕ) := by omega
        rw [hcast]
        exact hfib
      have hstep2 : ‖iteratedFDeriv ℝ (m + 1) (u x) v‖
          ≤ ‖iteratedFDeriv ℝ (m + 1)
              (fun q : X d × EuclideanSpace ℝ (Fin d) => u q.1 q.2) (x, v)‖ := by
        refine norm_iteratedFDeriv_velocityFibre_le ?_ x v
        exact hjointK.of_le (by exact_mod_cast (by omega : (m + 1 : ℕ) ≤ K))
      have hcast : (1 + m : ℕ) = (m + 1 : ℕ) := by omega
      rw [hcast] at hstep1
      exact (hstep0.trans hstep1).trans hstep2
    refine hsum.trans ?_
    calc (∑ j : Fin d,
          ‖fderiv ℝ ((velocityStepDeriv i)^[m] (u x)) v (EuclideanSpace.single j (1 : ℝ))‖)
        ≤ ∑ _j : Fin d, ‖iteratedFDeriv ℝ (m + 1)
            (fun q : X d × EuclideanSpace ℝ (Fin d) => u q.1 q.2) (x, v)‖ :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (d : ℝ) * ‖iteratedFDeriv ℝ (m + 1)
            (fun q : X d × EuclideanSpace ℝ (Fin d) => u q.1 q.2) (x, v)‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- assemble the countably many almost-everywhere statements
  rw [MeasureTheory.ae_all_iff]
  intro i
  rw [MeasureTheory.ae_all_iff]
  intro m
  by_cases hm : m ≤ s
  · filter_upwards [hstepInt i m hm, hstepFD i m hm] with x h1 h3
    exact fun _ => ⟨h1, hstepDiff i m hm x, h3⟩
  · exact Filter.Eventually.of_forall fun x hc => absurd hc hm

/-! ## Hypothesis 3 of item 19.9, at almost every position -/

/-- **The fibre's velocity synthesis is integrable at almost every position.**

Regime: every `d`, `K`, `L`, `N`, `s` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`, `d < s`, `s + 1 ≤ K`,
`d < 2L`; `u` `2π`-periodic in position and in `H^K_L`. -/
theorem ae_integrable_velocitySynthesis_of_memPhysHkEll {K L : ℕ} (N s : ℕ) (hN1 : 1 ≤ N)
    (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L) (hds : d < s) (hsK : s + 1 ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) :
    ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      Integrable (velocitySynthesis (u x)) volume := by
  filter_upwards [ae_velocityStepHyp_of_memPhysHkEll (d := d) (K := K) (L := L) s hsK hL hu]
    with x hx
  have hint : Integrable (u x) (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    integrable_fibre_of_memPhysHkEll N hN1 hNd hNK hL hper hu x
  exact (integrable_velocityAnalysis_iff (u x)).mp
    (integrable_velocityAnalysis_of_stepHyp hds hint hx)

/-! ## Item 19.9 at the physical class -/

/-- **The synthesis recovers a physical class member from its mixed coefficients**, at almost
every position and every velocity.

All six hypotheses of `Limit.profileReconstruction_physCoeff_at` are discharged: four at every
position (`LandauDamping/Physical/CompetitorFibre.lean`) and the velocity-synthesis one at almost
every position, for the reason this module's header states.

Regime: every `d`, `K`, `L`, `N`, `s` with `1 ≤ N`, `d < 2N`, `2N + 1 ≤ K`, `d < s`, `s + 1 ≤ K`,
`d < 2L`; `u` `2π`-periodic in position and in `H^K_L`. -/
theorem ae_profileReconstruction_physCoeff_of_memPhysHkEll {K L : ℕ} (N s : ℕ) (hN1 : 1 ≤ N)
    (hNd : d < 2 * N) (hNK : 2 * N + 1 ≤ K) (hL : d < 2 * L) (hds : d < s) (hsK : s + 1 ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) :
    ∀ᵐ z ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      ∀ v : EuclideanSpace ℝ (Fin d), profileReconstruction (physCoeff u) z v = u z v := by
  have hjointK : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) := hu.contDiff
  filter_upwards [ae_integrable_velocitySynthesis_of_memPhysHkEll (d := d) (K := K) (L := L)
    N s hN1 hNd hNK hL hds hsK hper hu] with z hz v
  exact profileReconstruction_physCoeff_at z
    ((contDiff_velocityFibre hjointK z).continuous)
    (integrable_fibre_of_memPhysHkEll N hN1 hNd hNK hL hper hu z) hz
    (fun eta => continuous_velocityAnalysis_position_of_memPhysHkEll N hN1 hNd hNK hL hper hu eta)
    (fun eta => periodicX2pi_velocityAnalysis hper eta)
    (fun eta => summable_norm_physCoeff_of_memPhysHkEll N hN1 hNd hNK hL hper hu eta) v

/-- **The same at the class floors**, with the two orders chosen: `N = s = d + 1`.

`2N + 1 = 2d + 3` and `s + 1 = d + 2` are both at most `Limit.physClassFloorK d = 5d + 6`, and
`d < 2·Limit.physClassFloorL d = 4d + 8`, so the physical uniqueness class pays for this outright.

Regime: every `d`, `K`, `L` at or above the class floors; `u` `2π`-periodic in position and in
`H^K_L`. -/
theorem ae_profileReconstruction_physCoeff_of_floors {K L : ℕ}
    (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hper : ∀ v : EuclideanSpace ℝ (Fin d), PeriodicX2pi fun x : X d => u x v)
    (hu : MemPhysHkEll K L u) :
    ∀ᵐ z ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
      ∀ v : EuclideanSpace ℝ (Fin d), profileReconstruction (physCoeff u) z v = u z v := by
  have hK : 5 * d + 6 ≤ K := by rwa [physClassFloorK] at hKf
  have hLnat : 2 * d + 4 ≤ L := by rwa [physClassFloorL] at hLf
  exact ae_profileReconstruction_physCoeff_of_memPhysHkEll (d := d) (K := K) (L := L)
    (d + 1) (d + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hper hu

end

end Limit

end LandauDamping
