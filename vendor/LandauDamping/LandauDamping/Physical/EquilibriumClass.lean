import LandauDamping.Physical.MomentSobolev

/-!
# The equilibrium is in every physical class, so `f(t)` and `f(t) - f⁰` lie in the same one

`cleanLD.tex`'s `thm:MV` asserts uniqueness *"among those taking values continuously in
`H^k_ℓ(𝕋^d × ℝ^d)`"*: the class hypothesis is on the **solution** `f(t, ·, ·)` itself.  Every
analysis layer of the physical uniqueness blueprint instead works with the **perturbation**
`F'(t) - f⁰`, because that is the object with a free-transport profile.  Written naively the
Lean statement would therefore impose the class on the perturbation, which is weaker than the
source on an extra, unrecorded count.

This module removes that count.  Since the equilibrium `f⁰` is Schwartz in `v` and constant in
`x`, it lies in **every** `H^K_L` of the box times `ℝ^d`; the class is closed under sums and
differences; hence the two spellings of the hypothesis are *equivalent*
(`memPhysHkEll_sub_schwartz_iff`) and the public theorem may be written the source's way.

## Contents

* `contDiff_velMonomial_snd`, `contDiff_physMoment` — the velocity monomial is a polynomial in
  the velocity variable, so it never costs regularity.
* `memPhysHkEll_add`, `memPhysHkEll_sub`, `memPhysHkEll_congr` — the class is a linear condition.
* `memPhysHkEll_of_schwartz` — a Schwartz velocity profile, constant in position, is in every
  `H^K_L`.  This is the substantive half.
* `memPhysHkEll_sub_schwartz_iff` — the faithfulness bridge the public statement consumes.
* `physHkEllNorm_sub_le`, `physHkEllNorm_sub_schwartz_le` — the matching triangle inequality
  for the source's displayed finite quantity, which the time-continuity clause moves between
  the two spellings.

## Regime

Every dimension `d`, every pair of orders `K, L : ℕ`, on the box `Q_d = (0, 2π]^d` times the
full velocity space `ℝ^d`.  No admissibility floor is imposed here; nothing in this module
mentions the Vlasov equation, a field, or Landau damping.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff ENNReal

-- Same local priority bump Mathlib's own Schwartz-space measure theory uses: without it the
-- `SecondCountableTopologyEither` side condition on `AEStronglyMeasurable` exhausts the
-- typeclass heartbeat budget on the product `X d × ℝ^d`.
attribute [local instance 101] secondCountableTopologyEither_of_left

/-! ## The velocity monomial costs no regularity -/

/-- **The velocity monomial `v^α`, read on the product `Q_d × ℝ^d`, is `C^∞`.**  It is a finite
product of coordinate projections composed with `Prod.snd`, all continuous linear, so the
statement holds at *every* smoothness order `n`.

**Regime.** Every `d`, every multi-index `α`, every `n : WithTop ℕ∞`; the whole product
`X d × ℝ^d` (no localization). -/
theorem contDiff_velMonomial_snd {d : ℕ} (α : Fin d → ℕ) (n : WithTop ℕ∞) :
    ContDiff ℝ n
      (fun p : X d × EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial α p.2) := by
  have hcoord : ∀ i : Fin d, ContDiff ℝ n
      (fun p : X d × EuclideanSpace ℝ (Fin d) => ((p.2 i : ℝ) : ℂ)) := by
    intro i
    exact (Complex.ofRealCLM.comp ((EuclideanSpace.proj i).comp
      (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))))).contDiff
  have hprod : ContDiff ℝ n (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ∏ i, ((p.2 i : ℝ) : ℂ) ^ α i) :=
    contDiff_prod fun i _ => (hcoord i).pow (α i)
  exact hprod

/-- **Taking a velocity moment preserves `C^n`.**  Because `v^α` is smooth
(`contDiff_velMonomial_snd`), `physMoment α u` is exactly as regular as the joint function
`(x, v) ↦ u x v`.

**Regime.** Every `d`, every `α`, every `n : WithTop ℕ∞`; the whole product `X d × ℝ^d`. -/
theorem contDiff_physMoment {d : ℕ} (α : Fin d → ℕ) {n : WithTop ℕ∞}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : ContDiff ℝ n (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2)) :
    ContDiff ℝ n (physMoment α u) := by
  have hmul : ContDiff ℝ n (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      CylinderFourier.velMonomial α p.2 * u p.1 p.2) :=
    (contDiff_velMonomial_snd α n).mul h
  exact hmul

/-! ## The class is linear -/

/-- `v^α` distributes over a sum of profiles. -/
theorem physMoment_add {d : ℕ} (α : Fin d → ℕ)
    (u w : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    physMoment α (fun x v => u x v + w x v) = physMoment α u + physMoment α w := by
  funext p
  simp only [physMoment_apply, Pi.add_apply, mul_add]

/-- `v^α` distributes over a difference of profiles. -/
theorem physMoment_sub {d : ℕ} (α : Fin d → ℕ)
    (u w : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    physMoment α (fun x v => u x v - w x v) = physMoment α u - physMoment α w := by
  funext p
  simp only [physMoment_apply, Pi.sub_apply, mul_sub]

/-- Class membership only sees the values of the profile. -/
theorem memPhysHkEll_congr {d : ℕ} {K L : ℕ} {u w : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (huw : ∀ x v, u x v = w x v) (h : MemPhysHkEll K L u) : MemPhysHkEll K L w := by
  have hfun : u = w := funext fun x => funext fun v => huw x v
  subst hfun
  exact h

/-- **(E1) The physical class is closed under sums.**

**Regime.** Every `d`, every `K, L : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem memPhysHkEll_add {d : ℕ} {K L : ℕ} {u w : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysHkEll K L u) (hw : MemPhysHkEll K L w) :
    MemPhysHkEll K L (fun x v => u x v + w x v) := by
  refine ⟨hu.contDiff.add hw.contDiff, ?_⟩
  intro α hα j hj
  have hcast : ((j : ℕ) : WithTop ℕ∞) ≤ ((K : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.cast_le.mpr hj
  have hcu : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (physMoment α u) :=
    contDiff_physMoment α (hu.contDiff.of_le hcast)
  have hcw : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (physMoment α w) :=
    contDiff_physMoment α (hw.contDiff.of_le hcast)
  have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment α (fun x v => u x v + w x v)) p)
      = fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment α u) p + iteratedFDeriv ℝ j (physMoment α w) p := by
    funext p
    rw [physMoment_add, iteratedFDeriv_add_apply hcu.contDiffAt hcw.contDiffAt]
  rw [hfun]
  exact (hu.memLp hα hj).add (hw.memLp hα hj)

/-- **(E1) The physical class is closed under differences.**

**Regime.** Every `d`, every `K, L : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem memPhysHkEll_sub {d : ℕ} {K L : ℕ} {u w : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysHkEll K L u) (hw : MemPhysHkEll K L w) :
    MemPhysHkEll K L (fun x v => u x v - w x v) := by
  refine ⟨hu.contDiff.sub hw.contDiff, ?_⟩
  intro α hα j hj
  have hcast : ((j : ℕ) : WithTop ℕ∞) ≤ ((K : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast Nat.cast_le.mpr hj
  have hcu : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (physMoment α u) :=
    contDiff_physMoment α (hu.contDiff.of_le hcast)
  have hcw : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (physMoment α w) :=
    contDiff_physMoment α (hw.contDiff.of_le hcast)
  have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment α (fun x v => u x v - w x v)) p)
      = fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedFDeriv ℝ j (physMoment α u) p - iteratedFDeriv ℝ j (physMoment α w) p := by
    funext p
    rw [physMoment_sub, iteratedFDeriv_sub_apply hcu.contDiffAt hcw.contDiffAt]
  rw [hfun]
  exact (hu.memLp hα hj).sub (hw.memLp hα hj)

/-! ## A Schwartz velocity profile is in every physical class -/

/-- **Every iterated derivative of a Schwartz function is square-integrable on `ℝ^d`.**
The derivative is uniformly bounded (Schwartz seminorm at `k = 0`) *and* integrable, so its
square is dominated by a constant times itself.

**Regime.** Every `d`, every order `j : ℕ`; Lebesgue measure on the whole of `ℝ^d`. -/
theorem memLp_two_iteratedFDeriv_schwartz {d : ℕ}
    (h : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (j : ℕ) :
    MemLp (fun v : EuclideanSpace ℝ (Fin d) => iteratedFDeriv ℝ j (⇑h) v) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  obtain ⟨C, hC0, hC⟩ := h.decay 0 j
  have hCbd : ∀ v : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ j (⇑h) v‖ ≤ C := by
    intro v; simpa using hC v
  have hmeas : AEStronglyMeasurable
      (fun v : EuclideanSpace ℝ (Fin d) => iteratedFDeriv ℝ j (⇑h) v) volume :=
    ((h.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable
  have hint : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖v‖ ^ (0 : ℕ) * ‖iteratedFDeriv ℝ j (⇑h) v‖) volume :=
    h.integrable_pow_mul_iteratedFDeriv volume 0 j
  have hint1 : Integrable (fun v : EuclideanSpace ℝ (Fin d) =>
      ‖iteratedFDeriv ℝ j (⇑h) v‖) volume := by simpa using hint
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (hint1.const_mul C).mono (hmeas.norm.pow 2) ?_
  filter_upwards with v
  have h0 : 0 ≤ ‖iteratedFDeriv ℝ j (⇑h) v‖ := norm_nonneg _
  have h1 : ‖iteratedFDeriv ℝ j (⇑h) v‖ ≤ C := hCbd v
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  nlinarith

/-- **The position leg is finite, so `L²` in `v` alone gives `L²` on the product.**
`physProdMeasure d`'s first factor `boxMeasure d` has total mass `(2π)^d < ∞`, so the pushforward
of the product under `Prod.snd` is a finite multiple of velocity Lebesgue measure.

**Regime.** Every `d`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem memLp_comp_snd {d : ℕ} {G : Type*} [NormedAddCommGroup G]
    {F : EuclideanSpace ℝ (Fin d) → G}
    (hF : MemLp F 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) => F p.2) 2 (physProdMeasure d) := by
  have hmap : Measure.map (Prod.snd : X d × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
        (physProdMeasure d)
      = (CylinderFourier.Internal.TorusBox.boxMeasure d Set.univ)
          • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [physProdMeasure_def]
    exact Measure.map_snd_prod
  have hF' : MemLp F 2 (Measure.map
      (Prod.snd : X d × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (physProdMeasure d)) := by
    rw [hmap]
    exact hF.smul_measure (measure_ne_top _ _)
  exact hF'.comp_of_map measurable_snd.aemeasurable

/-- **Every derivative of a Schwartz profile, read on the product, is in `L²(Q_d × ℝ^d)`.**
Composition with the continuous linear `Prod.snd` turns the iterated derivative into the
velocity-side one precomposed with `snd`, whose norm is bounded by `‖snd‖^j` times the
velocity-side norm; that is enough, since `MemLp` needs a bound, not an identity.

**Regime.** Every `d`, every `j : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem memLp_two_iteratedFDeriv_snd_schwartz {d : ℕ}
    (h : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (j : ℕ) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (fun q : X d × EuclideanSpace ℝ (Fin d) => h q.2) p) 2
      (physProdMeasure d) := by
  set Lsnd : (X d × EuclideanSpace ℝ (Fin d)) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d)) with hLsnd
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞)
      (fun q : X d × EuclideanSpace ℝ (Fin d) => h q.2) :=
    (h.smooth ⊤).comp Lsnd.contDiff
  have hid : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      iteratedFDeriv ℝ j (fun q : X d × EuclideanSpace ℝ (Fin d) => h q.2) p
        = (iteratedFDeriv ℝ j (⇑h) p.2).compContinuousLinearMap (fun _ : Fin j => Lsnd) :=
    fun p => Lsnd.iteratedFDeriv_comp_right (h.smooth ⊤) p (mod_cast le_top)
  have hbd : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ j (fun q : X d × EuclideanSpace ℝ (Fin d) => h q.2) p‖
        ≤ ‖Lsnd‖ ^ j * ‖iteratedFDeriv ℝ j (⇑h) p.2‖ := by
    intro p
    rw [hid p]
    calc ‖(iteratedFDeriv ℝ j (⇑h) p.2).compContinuousLinearMap (fun _ : Fin j => Lsnd)‖
        ≤ ‖iteratedFDeriv ℝ j (⇑h) p.2‖ * ∏ _i : Fin j, ‖Lsnd‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ = ‖Lsnd‖ ^ j * ‖iteratedFDeriv ℝ j (⇑h) p.2‖ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have hG : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (⇑h) p.2) 2 (physProdMeasure d) :=
    memLp_comp_snd (memLp_two_iteratedFDeriv_schwartz h j)
  have hmeas : AEStronglyMeasurable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ j (fun q : X d × EuclideanSpace ℝ (Fin d) => h q.2) p)
      (physProdMeasure d) :=
    (hsmooth.continuous_iteratedFDeriv (mod_cast le_top)).aestronglyMeasurable
  exact hG.of_le_mul hmeas (ae_of_all _ hbd)

/-- The velocity moment of a position-constant Schwartz profile is again (the coercion of) a
Schwartz map, namely `AnalysisBase`'s `velMulCLM α g`, read through `Prod.snd`. -/
theorem physMoment_const_schwartz {d : ℕ} (α : Fin d → ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    physMoment α (fun _ : X d => fun v => g v)
      = fun q : X d × EuclideanSpace ℝ (Fin d) => (CylinderFourier.velMulCLM α g) q.2 := by
  funext q
  rw [physMoment_apply, CylinderFourier.velMulCLM_apply]

/-- **(E2) A Schwartz velocity profile, constant in position, lies in every physical class.**
This is what makes the equilibrium `f⁰` invisible to the class hypothesis.

**Regime.** Every `d`, every `K, L : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem memPhysHkEll_of_schwartz {d : ℕ} (K L : ℕ)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    MemPhysHkEll K L (fun _ : X d => fun v => g v) := by
  refine ⟨?_, ?_⟩
  · exact ((g.smooth ⊤).comp
      (ContinuousLinearMap.snd ℝ (X d) (EuclideanSpace ℝ (Fin d))).contDiff).of_le
      (mod_cast le_top)
  · intro α _ j _
    rw [physMoment_const_schwartz]
    exact memLp_two_iteratedFDeriv_snd_schwartz (CylinderFourier.velMulCLM α g) j

/-! ## The faithfulness bridge -/

/-- **(E3) The class hypothesis may be written on the solution or on the perturbation.**

Subtracting a position-constant Schwartz velocity profile — in the application, the equilibrium
`f⁰` — does not change membership in `H^K_L(Q_d × ℝ^d)`.  This is why the public uniqueness
theorem may state `cleanLD.tex`'s hypothesis on `f(t)` itself rather than on `f(t) - f⁰`.

**Regime.** Every `d`, every `K, L : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem memPhysHkEll_sub_schwartz_iff {d : ℕ} {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    MemPhysHkEll K L (fun x v => u x v - g v) ↔ MemPhysHkEll K L u := by
  constructor
  · intro h
    have hsum : MemPhysHkEll K L (fun x v => (u x v - g v) + g v) :=
      memPhysHkEll_add h (memPhysHkEll_of_schwartz K L g)
    exact memPhysHkEll_congr (fun _ _ => by ring) hsum
  · intro h
    exact memPhysHkEll_sub h (memPhysHkEll_of_schwartz K L g)

/-! ## The matching norm comparison -/

/-- **Triangle inequality for the source's displayed finite quantity.**

Both class hypotheses are genuinely needed and are *not* a weakening: `physHkEllNorm` is a sum
of `ENNReal.toReal`s, which is junk (namely `0`) at an infinite `eLpNorm`, so without them the
`toReal` bookkeeping — `ENNReal.toReal_add` in particular — is unavailable and the inequality
would be vacuous rather than informative.  `MomentSobolev.lean`'s `eLpNorm_le_physHkEllNorm`
records the same trap.

**Regime.** Every `d`, every `K, L : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem physHkEllNorm_sub_le {d : ℕ} {K L : ℕ} {u w : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : MemPhysHkEll K L u) (hw : MemPhysHkEll K L w) :
    physHkEllNorm K L (fun x v => u x v - w x v)
      ≤ physHkEllNorm K L u + physHkEllNorm K L w := by
  classical
  have key : ∀ α ∈ multiIndexLeDeg d L, ∀ j ∈ Finset.range (K + 1),
      (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ j (physMoment α (fun x v => u x v - w x v)) p) 2
          (physProdMeasure d)).toReal
        ≤ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d)).toReal
          + (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              iteratedFDeriv ℝ j (physMoment α w) p) 2 (physProdMeasure d)).toReal := by
    intro α hα j hj
    have hjK : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcast : ((j : ℕ) : WithTop ℕ∞) ≤ ((K : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast Nat.cast_le.mpr hjK
    have hcu : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (physMoment α u) :=
      contDiff_physMoment α (hu.contDiff.of_le hcast)
    have hcw : ContDiff ℝ ((j : ℕ) : WithTop ℕ∞) (physMoment α w) :=
      contDiff_physMoment α (hw.contDiff.of_le hcast)
    have hA := hu.memLp hα hjK
    have hB := hw.memLp hα hjK
    have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ j (physMoment α (fun x v => u x v - w x v)) p)
        = (fun p : X d × EuclideanSpace ℝ (Fin d) => iteratedFDeriv ℝ j (physMoment α u) p)
          - fun p : X d × EuclideanSpace ℝ (Fin d) => iteratedFDeriv ℝ j (physMoment α w) p := by
      funext p
      rw [physMoment_sub, iteratedFDeriv_sub_apply hcu.contDiffAt hcw.contDiffAt]
      rfl
    rw [hfun]
    have hfin : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d)
        + eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ j (physMoment α w) p) 2 (physProdMeasure d) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hA.eLpNorm_ne_top, hB.eLpNorm_ne_top⟩
    calc (eLpNorm ((fun p : X d × EuclideanSpace ℝ (Fin d) =>
              iteratedFDeriv ℝ j (physMoment α u) p)
            - fun p : X d × EuclideanSpace ℝ (Fin d) =>
              iteratedFDeriv ℝ j (physMoment α w) p) 2 (physProdMeasure d)).toReal
        ≤ (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              iteratedFDeriv ℝ j (physMoment α u) p) 2 (physProdMeasure d)
            + eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              iteratedFDeriv ℝ j (physMoment α w) p) 2 (physProdMeasure d)).toReal :=
          ENNReal.toReal_mono hfin (eLpNorm_sub_le one_le_two)
      _ = _ := ENNReal.toReal_add hA.eLpNorm_ne_top hB.eLpNorm_ne_top
  unfold physHkEllNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α hα => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (key α hα)

/-- **The norm comparison in the spelling the time-continuity clause uses.**

The class hypothesis on `u` is required for the same `toReal`-junk reason as in
`physHkEllNorm_sub_le`; the equilibrium leg needs none, since `memPhysHkEll_of_schwartz`
supplies it.

**Regime.** Every `d`, every `K, L : ℕ`; the box `Q_d = (0, 2π]^d` times `ℝ^d`. -/
theorem physHkEllNorm_sub_schwartz_le {d : ℕ} {K L : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) :
    physHkEllNorm K L (fun x v => u x v - g v)
      ≤ physHkEllNorm K L u + physHkEllNorm K L (fun _ : X d => fun v => g v) :=
  physHkEllNorm_sub_le hu (memPhysHkEll_of_schwartz K L g)

end Limit

end LandauDamping
