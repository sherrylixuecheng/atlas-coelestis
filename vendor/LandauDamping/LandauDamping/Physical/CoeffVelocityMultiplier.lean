import LandauDamping.Physical.ClassVelocityBounds
import LandauDamping.Physical.CoeffPositionExact
import LandauDamping.Physical.MomentDeriv

/-!
# The iterated **velocity** multiplier, with hypotheses a physical competitor meets

    physCoeff (∂_{vᵢ}^n u) k ξ = (i ξᵢ)^n · physCoeff u k ξ .

`Limit.physCoeff_iteratedVelocityDeriv` (`Physical/Envelope.lean`) already proves this, but its
hypothesis package `Limit.VelocityMultiplierHyp` asks for the fibrewise integrability of every
iterate **at every position `x`**, and the physical class is an `L²` statement on the product:
it gives `x` only almost everywhere.  Closing that gap by a sup-in-`x` embedding
(`Physical/PositionSup.lean`) would cost `2N ≈ d + 2` further derivatives on top of the `5d + 6`
the size fields already need, pushing the class order past `Limit.physClassFloorK`.

**The gap does not need closing.**  `Limit.physCoeff` is, by definition, a box *integral* in the
position variable, so an identity that holds for almost every `x` is enough:

    physCoeff w k ξ = boxCoeff (x ↦ velocityAnalysis (w x) ξ) k ,

and `Limit.boxCoeff` only sees the a.e.-class of its argument (the landed
`Limit.boxCoeff_congr_ae`, `Physical/MomentDeriv.lean`).  So the
whole multiplier reduces to the *fibrewise* one, `Limit.velocityAnalysis_fderiv_single`, iterated
on almost every velocity fibre — and "almost every fibre is integrable" is exactly what Fubini
(`MeasureTheory.Integrable.prod_right_ae`) reads off the joint integrability that
`Physical/ClassVelocityBounds.lean` supplies.  No differentiation under the box integral, no
position sup bound, and no derivative beyond order `n`.

## Main declarations

* `Limit.norm_le_sum_norm_apply_single` — a functional on `ℝ^d` is bounded by the sum of its `d`
  coordinate values; the crude decomposition that turns a full Fréchet derivative into `d`
  directional ones on the velocity factor.
* `Limit.norm_iteratedFDeriv_iterate_velocityStepDeriv_le` — `m` velocity derivatives cost `m`
  orders, at every outer order `n` (the landed `Limit.norm_iterate_velocityStepDeriv_le` is
  `n = 0`).
* `Limit.velocityAnalysis_iterate_velocityStepDeriv` — the fibrewise iterated multiplier.
* `Limit.physCoeff_iteratedVelocityDeriv_ae` — **the multiplier from a.e.-fibre hypotheses.**
* `Limit.physCoeff_iteratedVelocityDeriv_of_memPhysHkEll` — it, at a member of the physical
  class, with every hypothesis discharged from `Physical/ClassVelocityBounds.lean`.

## Regime

Every `d`, `i`, `n`, `k`, `ξ`.  At the class instance: every `K, L` with `n ≤ K`, `|β| ≤ L` and
the slack `d < 2(L − |β|)` — the same budget `Physical/MomentIntegrability.lean` prices, and **no
order beyond `n` is used**, which is the point.

## Fidelity

Helpers; no source label, hence no `alignment:` row.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

attribute [local instance 101] secondCountableTopologyEither_of_left

noncomputable section

variable {d : ℕ}

/-! ## The crude decomposition of a functional on the velocity factor -/

/-- **A functional on `ℝ^d` is bounded by the sum of its `d` coordinate values.**  Crude on
purpose: it is only used to turn `Integrable (fderiv ℝ G)` into `d` statements about directional
derivatives, each of which the class controls.  The coordinate projections of the Euclidean
(`L²`) norm have norm at most `1`, which is all that is used. -/
theorem norm_le_sum_norm_apply_single (L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℂ) :
    ‖L‖ ≤ ∑ j : Fin d, ‖L (EuclideanSpace.single j (1 : ℝ))‖ := by
  classical
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  have hv : (∑ j : Fin d, L ((v j : ℝ) • (EuclideanSpace.single j (1 : ℝ)))) = L v := by
    rw [← map_sum]
    congr 1
    have hb := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v
    refine Eq.trans ?_ hb
    exact Finset.sum_congr rfl fun j _ => by simp
  have hcoord : ∀ j : Fin d, |v j| ≤ ‖v‖ := by
    intro j
    have h := PiLp.norm_apply_le (p := 2) v j
    simpa [Real.norm_eq_abs] using h
  calc ‖L v‖ = ‖∑ j : Fin d, L ((v j : ℝ) • (EuclideanSpace.single j (1 : ℝ)))‖ := by rw [hv]
    _ ≤ ∑ j : Fin d, ‖L ((v j : ℝ) • (EuclideanSpace.single j (1 : ℝ)))‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin d, ‖v‖ * ‖L (EuclideanSpace.single j (1 : ℝ))‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [L.map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hcoord j) (norm_nonneg _)
    _ = (∑ j : Fin d, ‖L (EuclideanSpace.single j (1 : ℝ))‖) * ‖v‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-! ## `m` velocity derivatives cost `m` orders, at every outer order -/

/-- The `n = 0` case is the landed `Limit.norm_iterate_velocityStepDeriv_le`; this is the
statement at every outer order `n`, which is what the `Integrable (fderiv ℝ ·)` side condition
needs at `n = 1`. -/
theorem norm_iteratedFDeriv_iterate_velocityStepDeriv_le (j : Fin d) (n : ℕ) :
    ∀ (m : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ},
      ContDiff ℝ ((n + m : ℕ) : WithTop ℕ∞) g → ∀ v : EuclideanSpace ℝ (Fin d),
        ‖iteratedFDeriv ℝ n ((velocityStepDeriv j)^[m] g) v‖
          ≤ ‖iteratedFDeriv ℝ (n + m) g v‖ := by
  intro m
  induction m with
  | zero =>
    intro g _ v
    simp
  | succ m ih =>
    intro g hg v
    have hstep : ContDiff ℝ ((n + m : ℕ) : WithTop ℕ∞) (velocityStepDeriv j g) := by
      refine contDiff_velocityStepDeriv j ?_
      have hcast : (n + m + 1 : ℕ) = (n + (m + 1) : ℕ) := by omega
      rwa [hcast]
    have hIH := ih (g := velocityStepDeriv j g) hstep v
    have hiter : (velocityStepDeriv j)^[m + 1] g
        = (velocityStepDeriv j)^[m] (velocityStepDeriv j g) :=
      Function.iterate_succ_apply _ _ _
    have hlast : ‖iteratedFDeriv ℝ (n + m) (velocityStepDeriv j g) v‖
        ≤ ‖iteratedFDeriv ℝ (n + m + 1) g v‖ := by
      refine norm_iteratedFDeriv_velocityStepDeriv_le j ?_ v
      have hcast : (n + m + 1 : ℕ) = (n + (m + 1) : ℕ) := by omega
      rwa [hcast]
    have hcast2 : (n + (m + 1) : ℕ) = (n + m + 1 : ℕ) := by omega
    rw [hiter, hcast2]
    exact hIH.trans hlast

/-! ## The fibrewise iterated multiplier -/

/-- **The velocity multiplier on a single velocity fibre, iterated.**

    velocityAnalysis (∂_{vⱼ}^n g) ξ = (i ξⱼ)^n · velocityAnalysis g ξ ,

`Limit.velocityAnalysis_fderiv_single` applied `n` times, with its three hypotheses asked of
every iterate strictly below `n`.

Regime: every `d`, `j`, `n`, `ξ`. -/
theorem velocityAnalysis_iterate_velocityStepDeriv (j : Fin d) :
    ∀ (n : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ},
      (∀ m, m < n → Integrable ((velocityStepDeriv j)^[m] g) volume
        ∧ Differentiable ℝ ((velocityStepDeriv j)^[m] g)
        ∧ Integrable (fderiv ℝ ((velocityStepDeriv j)^[m] g)) volume) →
      ∀ xi : EuclideanSpace ℝ (Fin d),
        velocityAnalysis ((velocityStepDeriv j)^[n] g) xi
          = (Complex.I * ((xi j : ℝ) : ℂ)) ^ n * velocityAnalysis g xi := by
  intro n
  induction n with
  | zero =>
    intro g _ xi
    simp
  | succ n ih =>
    intro g hstep xi
    obtain ⟨hint, hdiff, hfd⟩ := hstep n (Nat.lt_succ_self n)
    have hIH := ih (g := g) (fun m hm => hstep m (Nat.lt_succ_of_lt hm)) xi
    have hiter : (velocityStepDeriv j)^[n + 1] g
        = fun v => fderiv ℝ ((velocityStepDeriv j)^[n] g) v
            (EuclideanSpace.single j (1 : ℝ)) := by
      funext v
      rw [Function.iterate_succ_apply', velocityStepDeriv]
    rw [hiter, velocityAnalysis_fderiv_single hint hdiff hfd j xi, hIH, pow_succ]
    ring

/-! ## The multiplier on `physCoeff`, from a.e.-fibre hypotheses -/

/-- **The iterated velocity multiplier, needing the fibrewise hypotheses only almost everywhere
in the position variable.**

    physCoeff (∂_{vᵢ}^n u) k ξ = (i ξᵢ)^n · physCoeff u k ξ .

`Limit.physCoeff` is a box integral in `x`, and `Limit.boxCoeff_congr_ae` says it does not see a
null set of positions; so the `∀ x` of `Limit.VelocityMultiplierHyp` may be relaxed to `∀ᵐ x`,
which is what Fubini gives from the joint integrability of the class.

No integrability of `u` itself appears: the identity is a *congruence* of two box integrands, so
only the three fibrewise conditions, at almost every position and at every order below `n`, are
used.

Regime: every `d`, `i`, `n`, `k`, `ξ`. -/
theorem physCoeff_iteratedVelocityDeriv_ae (i : Fin d) (n : ℕ)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hae : ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d), ∀ m, m < n →
      Integrable ((velocityStepDeriv i)^[m] (u x)) volume
        ∧ Differentiable ℝ ((velocityStepDeriv i)^[m] (u x))
        ∧ Integrable (fderiv ℝ ((velocityStepDeriv i)^[m] (u x))) volume)
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physCoeff (iteratedVelocityDeriv i n u) k xi
      = (Complex.I * ((xi i : ℝ) : ℂ)) ^ n * physCoeff u k xi := by
  classical
  have hfib : (fun x : X d => velocityAnalysis (iteratedVelocityDeriv i n u x) xi)
      =ᵐ[CylinderFourier.Internal.TorusBox.boxMeasure d]
      fun x : X d => (Complex.I * ((xi i : ℝ) : ℂ)) ^ n * velocityAnalysis (u x) xi := by
    filter_upwards [hae] with x hx
    exact velocityAnalysis_iterate_velocityStepDeriv i n hx xi
  calc physCoeff (iteratedVelocityDeriv i n u) k xi
      = boxCoeff (fun x : X d => velocityAnalysis (iteratedVelocityDeriv i n u x) xi) k := rfl
    _ = boxCoeff (fun x : X d =>
          (Complex.I * ((xi i : ℝ) : ℂ)) ^ n * velocityAnalysis (u x) xi) k :=
        boxCoeff_congr_ae hfib k
    _ = (Complex.I * ((xi i : ℝ) : ℂ)) ^ n
          * boxCoeff (fun x : X d => velocityAnalysis (u x) xi) k :=
        boxCoeff_const_mul _ _ k
    _ = (Complex.I * ((xi i : ℝ) : ℂ)) ^ n * physCoeff u k xi := rfl


/-! ## Discharging the fibrewise hypotheses at a member of the physical class -/

/-- `m` velocity derivatives cost `m` orders of smoothness, on a single variable. -/
theorem contDiff_iterate_velocityStepDeriv (j : Fin d) :
    ∀ (m r : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ},
      ContDiff ℝ ((m + r : ℕ) : WithTop ℕ∞) g →
        ContDiff ℝ ((r : ℕ) : WithTop ℕ∞) ((velocityStepDeriv j)^[m] g) := by
  intro m
  induction m with
  | zero =>
    intro r g hg
    simpa using hg
  | succ m ih =>
    intro r g hg
    have hstep : ContDiff ℝ ((m + r : ℕ) : WithTop ℕ∞) (velocityStepDeriv j g) := by
      refine contDiff_velocityStepDeriv j ?_
      have hcast : (m + r + 1 : ℕ) = (m + 1 + r : ℕ) := by omega
      rwa [hcast]
    have := ih r hstep
    rwa [← Function.iterate_succ_apply] at this

/-- The velocity fibre of a jointly `C^K` function is `C^K`. -/
theorem contDiff_velocityFibre {K : ℕ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)) (x : X d) :
    ContDiff ℝ ((K : ℕ) : WithTop ℕ∞) (u x) :=
  hu.comp (contDiff_const.prodMk contDiff_id)

/-- The joint integrability of a velocity iterate of a moment, from the class.  Pointwise the
iterate is dominated by the class's own `iteratedFDeriv` (`Limit.norm_iteratedVelocityDeriv_le`),
whose `L¹` norm is `Physical/ClassVelocityBounds.lean`'s deliverable. -/
theorem integrable_iteratedVelocityDeriv_physMoment {K L m : ℕ} (hm : m ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    {β : Fin d → ℕ} (hβ : (∑ x, β x) ≤ L) (hslack : d < 2 * (L - ∑ x, β x)) (i : Fin d) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedVelocityDeriv i m (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2)
      (physProdMeasure d) := by
  have hjoint : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β p.2 * u p.1 p.2) :=
    (contDiff_physMoment β hu.contDiff).of_le (by exact_mod_cast hm)
  have hdom := integrable_norm_iteratedFDeriv_physMoment (d := d) hm hu hβ hslack
  refine Integrable.mono' hdom
    (continuous_iteratedVelocityDeriv i m hjoint).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  exact norm_iteratedVelocityDeriv_le
    (u := fun x v => CylinderFourier.velMonomial β v * u x v) i m hjoint p.1 p.2

/-- **The iterated velocity multiplier at a member of the physical class.**

    physCoeff (∂_{vᵢ}^n (v^β u)) k ξ = (i ξᵢ)^n · physCoeff (v^β u) k ξ .

Every hypothesis of `Limit.physCoeff_iteratedVelocityDeriv_ae` is discharged here, and **no
derivative of order greater than `n` is used** — which is what keeps the size fields inside
`Limit.physClassFloorK`.

Regime: every `d`, `K`, `L`, `n ≤ K`, `β` with `|β| ≤ L` and `d < 2(L − |β|)`; every `i`, `k`,
`ξ`. -/
theorem physCoeff_iteratedVelocityDeriv_of_memPhysHkEll {K L n : ℕ} (hn : n ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    {β : Fin d → ℕ} (hβ : (∑ x, β x) ≤ L) (hslack : d < 2 * (L - ∑ x, β x)) (i : Fin d)
    (k : LatticeVec d) (xi : EuclideanSpace ℝ (Fin d)) :
    physCoeff (iteratedVelocityDeriv i n
        (fun x v => CylinderFourier.velMonomial β v * u x v)) k xi
      = (Complex.I * ((xi i : ℝ) : ℂ)) ^ n
        * physCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) k xi := by
  classical
  set w : X d → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun x v => CylinderFourier.velMonomial β v * u x v with hw
  have hjointK : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) => w p.1 p.2) := contDiff_physMoment β hu.contDiff
  -- (a) almost every fibre of every iterate below `n` is integrable
  have hstepInt : ∀ m : ℕ, m < n →
      ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
        Integrable ((velocityStepDeriv i)^[m] (w x)) volume := by
    intro m hm
    have hjoint := integrable_iteratedVelocityDeriv_physMoment (d := d) (K := K) (L := L)
      (m := m) (by omega) hu hβ hslack i
    have hprod : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedVelocityDeriv i m w p.1 p.2)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
      rw [← physProdMeasure_def]
      exact hjoint
    exact hprod.prod_right_ae
  -- (b) every fibre of every iterate below `n` is differentiable
  have hstepDiff : ∀ (m : ℕ), m < n → ∀ x : X d,
      Differentiable ℝ ((velocityStepDeriv i)^[m] (w x)) := by
    intro m hm x
    have hfib : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (w x) :=
      contDiff_velocityFibre (K := m + 1)
        (hjointK.of_le (by exact_mod_cast (by omega : m + 1 ≤ K))) x
    have h1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) ((velocityStepDeriv i)^[m] (w x)) :=
      contDiff_iterate_velocityStepDeriv i m 1 hfib
    exact h1.differentiable (by exact_mod_cast Nat.one_ne_zero)
  -- (c) almost every fibre's Fréchet derivative is integrable
  have hstepFD : ∀ m : ℕ, m < n →
      ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d),
        Integrable (fderiv ℝ ((velocityStepDeriv i)^[m] (w x))) volume := by
    intro m hm
    have hdom := integrable_norm_iteratedFDeriv_physMoment (d := d) (K := K) (L := L)
      (m := m + 1) (by omega) hu hβ hslack
    have hprod : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (d : ℝ) * ‖iteratedFDeriv ℝ (m + 1) (physMoment β u) p‖)
        ((CylinderFourier.Internal.TorusBox.boxMeasure d).prod
          (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
      rw [← physProdMeasure_def]
      exact hdom.const_mul _
    filter_upwards [hprod.prod_right_ae] with x hx
    have hfib : ContDiff ℝ ((m + 1 : ℕ) : WithTop ℕ∞) (w x) :=
      contDiff_velocityFibre (K := m + 1)
        (hjointK.of_le (by exact_mod_cast (by omega : m + 1 ≤ K))) x
    have h1 : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) ((velocityStepDeriv i)^[m] (w x)) :=
      contDiff_iterate_velocityStepDeriv i m 1 hfib
    refine Integrable.mono' hx (h1.continuous_fderiv (by exact_mod_cast Nat.one_ne_zero)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    have hsum := norm_le_sum_norm_apply_single
      (fderiv ℝ ((velocityStepDeriv i)^[m] (w x)) v)
    have hterm : ∀ j : Fin d,
        ‖fderiv ℝ ((velocityStepDeriv i)^[m] (w x)) v (EuclideanSpace.single j (1 : ℝ))‖
          ≤ ‖iteratedFDeriv ℝ (m + 1) (physMoment β u) (x, v)‖ := by
      intro j
      have hstep0 : ‖velocityStepDeriv j ((velocityStepDeriv i)^[m] (w x)) v‖
          ≤ ‖iteratedFDeriv ℝ 1 ((velocityStepDeriv i)^[m] (w x)) v‖ := by
        have h := norm_iteratedFDeriv_velocityStepDeriv_le (d := d) j
          (n := 0) (g := (velocityStepDeriv i)^[m] (w x)) (by simpa using h1) v
        simpa using h
      have hstep1 : ‖iteratedFDeriv ℝ 1 ((velocityStepDeriv i)^[m] (w x)) v‖
          ≤ ‖iteratedFDeriv ℝ (1 + m) (w x) v‖ := by
        refine norm_iteratedFDeriv_iterate_velocityStepDeriv_le i 1 m ?_ v
        have hcast : (1 + m : ℕ) = (m + 1 : ℕ) := by omega
        rw [hcast]
        exact hfib
      have hstep2 : ‖iteratedFDeriv ℝ (m + 1) (w x) v‖
          ≤ ‖iteratedFDeriv ℝ (m + 1) (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              w p.1 p.2) (x, v)‖ := by
        refine norm_iteratedFDeriv_velocityFibre_le ?_ x v
        refine hjointK.of_le ?_
        exact_mod_cast (by omega : (m + 1 : ℕ) ≤ K)
      have hcast : (1 + m : ℕ) = (m + 1 : ℕ) := by omega
      rw [hcast] at hstep1
      exact (hstep0.trans hstep1).trans hstep2
    have hbound : ‖fderiv ℝ ((velocityStepDeriv i)^[m] (w x)) v‖
        ≤ (d : ℝ) * ‖iteratedFDeriv ℝ (m + 1) (physMoment β u) (x, v)‖ := by
      refine hsum.trans ?_
      calc (∑ j : Fin d,
            ‖fderiv ℝ ((velocityStepDeriv i)^[m] (w x)) v (EuclideanSpace.single j (1 : ℝ))‖)
          ≤ ∑ _j : Fin d, ‖iteratedFDeriv ℝ (m + 1) (physMoment β u) (x, v)‖ :=
            Finset.sum_le_sum fun j _ => hterm j
        _ = (d : ℝ) * ‖iteratedFDeriv ℝ (m + 1) (physMoment β u) (x, v)‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact hbound
  -- assemble the three into one almost-everywhere statement
  have hae : ∀ᵐ x ∂(CylinderFourier.Internal.TorusBox.boxMeasure d), ∀ m, m < n →
      Integrable ((velocityStepDeriv i)^[m] (w x)) volume
        ∧ Differentiable ℝ ((velocityStepDeriv i)^[m] (w x))
        ∧ Integrable (fderiv ℝ ((velocityStepDeriv i)^[m] (w x))) volume := by
    rw [ae_all_iff]
    intro m
    rcases lt_or_ge m n with hm | hm
    · filter_upwards [hstepInt m hm, hstepFD m hm] with x h1 h2
      exact fun _ => ⟨h1, hstepDiff m hm x, h2⟩
    · exact Filter.Eventually.of_forall fun x hcon => absurd hcon (by omega)
  exact physCoeff_iteratedVelocityDeriv_ae i n hae k xi

end

end Limit

end LandauDamping
