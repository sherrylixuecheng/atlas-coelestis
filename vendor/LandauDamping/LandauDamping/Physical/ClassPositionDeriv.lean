import LandauDamping.Physical.PureDeriv
import LandauDamping.Physical.MomentIntegrability
import LandauDamping.Physical.EquilibriumClass

/-!
# Pure position derivatives of a class member

`Limit.MemPhysHkEll K L u` controls `iteratedFDeriv ℝ i (physMoment α u)` in `L²` for `i ≤ K` and
`|α| ≤ L` — **derivatives of moments**, with the velocity weight innermost.  The coefficient
layer's multipliers are stated at *pure* one-directional derivatives, so this module converts one
into the other, in the **position** direction only.

## Why position only

A pure position derivative commutes with the velocity weight on the nose —
`iteratedPositionDeriv_const_mul` — so `v^γ·∂_x^m u` is `∂_x^m(v^γ u)` and every weighted bound the
class supplies transfers with no Leibniz remainder.  The velocity direction is *not* like that:
`∂_v^m(v^γ u)` expands with binomial remainders, and the corresponding `L²` transfer needs a
commutator expansion this module deliberately does not attempt.  The position half is what the
lattice envelope (decay in the mode `k`, uniformly in the velocity frequency) needs, and that is
what the competitor's electric field and its `ℓ¹` bound run on.

## Contents

* `iteratedPositionDeriv_const_mul` — the commutation with a velocity-only factor.
* `velMonomial_add_single` — `v^{β + s e_j} = v_j^s · v^β`.
* `memLp_iteratedPositionDeriv_physMoment` — the `L²` transfer: a pure position derivative of a
  moment is in `L²`, being dominated pointwise by the class's own `iteratedFDeriv` (this is
  `Limit.norm_iteratedPositionDeriv_le`, and joint measurability is
  `Limit.continuous_iteratedPositionDeriv`).
* `integrable_iteratedPositionDeriv_physMoment` — the `L¹` transfer, by the same Cauchy–Schwarz
  against `⟨v⟩^{-(L-|β|)}` that `Limit.integrable_physMoment_of_memPhysHkEll` uses at derivative
  order `0`.

## Regime

Every `d`, `K`, `L`; derivative order `m ≤ K`, moment `β` with `|β| ≤ L` and the slack
`d < 2(L − |β|)`, plus one spare moment order for the weight (`|β| + s ≤ L`).  Nothing here
mentions the Vlasov equation, a field, or a time variable.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Commutation with a velocity-only factor -/

/-- **A pure position derivative commutes with a velocity-only factor.**  This is the whole reason
the position direction is the affordable one: no Leibniz remainder appears. -/
theorem iteratedPositionDeriv_const_mul (j : Fin d) :
    ∀ (m : ℕ) {c : EuclideanSpace ℝ (Fin d) → ℂ} {u : X d → EuclideanSpace ℝ (Fin d) → ℂ},
      (∀ v : EuclideanSpace ℝ (Fin d),
        ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) fun x : X d => u x v) →
      ∀ (x : X d) (v : EuclideanSpace ℝ (Fin d)),
        iteratedPositionDeriv j m (fun x w => c w * u x w) x v
          = c v * iteratedPositionDeriv j m u x v := by
  intro m
  induction m with
  | zero =>
    intro c u _ x v
    rw [iteratedPositionDeriv_zero, iteratedPositionDeriv_zero]
  | succ m ih =>
    intro c u hu x v
    have hum : ∀ w : EuclideanSpace ℝ (Fin d),
        ContDiff ℝ ((m : ℕ) : WithTop ℕ∞) fun x : X d => u x w := by
      intro w
      refine (hu w).of_le ?_
      exact_mod_cast Nat.le_succ m
    have hinner : (fun z : X d => iteratedPositionDeriv j m (fun x w => c w * u x w) z v)
        = fun z : X d => c v * iteratedPositionDeriv j m u z v := by
      funext z
      exact ih (c := c) (u := u) hum z v
    have hdiff : DifferentiableAt ℝ
        (fun z : X d => iteratedPositionDeriv j m u z v) x := by
      have hcd : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
          (fun z : X d => iteratedPositionDeriv j m u z v) := by
        have hfun : (fun z : X d => iteratedPositionDeriv j m u z v)
            = (CoordSobolev.coordDerivX j)^[m] (fun z : X d => u z v) := rfl
        rw [hfun]
        refine contDiff_iterate_coordDerivX_natOrder j m 1 ?_
        have hcast : (m + 1 : ℕ) = (m + 1 : ℕ) := rfl
        exact hu v
      exact (hcd.differentiable (by exact_mod_cast Nat.one_ne_zero)) x
    rw [iteratedPositionDeriv_succ, iteratedPositionDeriv_succ]
    dsimp only
    rw [hinner]
    have hstep : CoordSobolev.coordDerivX j
        (fun z : X d => c v * iteratedPositionDeriv j m u z v) x
        = c v * CoordSobolev.coordDerivX j
            (fun z : X d => iteratedPositionDeriv j m u z v) x := by
      have hcd : CoordSobolev.coordDerivX j
          (fun z : X d => c v * iteratedPositionDeriv j m u z v) x
          = fderiv ℝ (fun z : X d => c v * iteratedPositionDeriv j m u z v) x
              (Geometry.coordinateDirection (d := d) j) := rfl
      have hcd' : CoordSobolev.coordDerivX j
          (fun z : X d => iteratedPositionDeriv j m u z v) x
          = fderiv ℝ (fun z : X d => iteratedPositionDeriv j m u z v) x
              (Geometry.coordinateDirection (d := d) j) := rfl
      have hHF : HasFDerivAt (fun z : X d => c v * iteratedPositionDeriv j m u z v)
          ((c v) • fderiv ℝ (fun z : X d => iteratedPositionDeriv j m u z v) x) x :=
        (hdiff.hasFDerivAt).const_mul (c v)
      rw [hcd, hcd', hHF.fderiv]
      rfl
    exact hstep

/-! ## Moment arithmetic -/

/-- `v^{β + s e_j} = v_j^s · v^β`. -/
theorem velMonomial_add_single (β : Fin d → ℕ) (j : Fin d) (s : ℕ)
    (v : EuclideanSpace ℝ (Fin d)) :
    CylinderFourier.velMonomial (β + (Pi.single j s : Fin d → ℕ)) v
      = ((v j : ℝ) : ℂ) ^ s * CylinderFourier.velMonomial β v := by
  classical
  rw [CylinderFourier.velMonomial, CylinderFourier.velMonomial]
  have hsplit : ∀ i : Fin d,
      ((v i : ℝ) : ℂ) ^ ((β + (Pi.single j s : Fin d → ℕ)) i)
        = ((v i : ℝ) : ℂ) ^ ((Pi.single j s : Fin d → ℕ) i) * ((v i : ℝ) : ℂ) ^ (β i) := by
    intro i
    rw [Pi.add_apply, pow_add]
    ring
  rw [Finset.prod_congr rfl fun i _ => hsplit i, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)
    (fun i _ hij => by rw [Pi.single_eq_of_ne hij, pow_zero]), Pi.single_eq_same]

/-- The degree of `β + s e_j`. -/
theorem sum_add_pi_single (β : Fin d → ℕ) (j : Fin d) (s : ℕ) :
    (∑ i, (β + (Pi.single j s : Fin d → ℕ)) i) = (∑ i, β i) + s := by
  classical
  have hsplit : (∑ i, (β + (Pi.single j s : Fin d → ℕ)) i)
      = (∑ i, β i) + ∑ i, (Pi.single j s : Fin d → ℕ) i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [hsplit, sum_pi_single_nat_eq]

/-! ## The `L²` transfer -/

/-- **A pure position derivative of a moment is in `L²`.**  Pointwise it is dominated by the
class's own `iteratedFDeriv` (`Limit.norm_iteratedPositionDeriv_le`), and it is jointly continuous
(`Limit.continuous_iteratedPositionDeriv`), so `MemLp.of_le` applies.

Regime: every `d`, `K`, `L`, `j`; `m ≤ K` and `|γ| ≤ L`. -/
theorem memLp_iteratedPositionDeriv_physMoment {K L m : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hm : m ≤ K) {γ : Fin d → ℕ} (hγ : (∑ i, γ i) ≤ L) (j : Fin d) :
    MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j m (fun x v => CylinderFourier.velMonomial γ v * u x v) p.1 p.2)
      2 (physProdMeasure d) := by
  have hmoment : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞) (physMoment γ u) :=
    contDiff_physMoment γ hu.contDiff
  have hmm : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial γ p.2 * u p.1 p.2) := by
    refine hmoment.of_le ?_
    exact_mod_cast hm
  have hmem := hu.memLp (mem_multiIndexLeDeg.mpr hγ) hm
  refine hmem.of_le ?_ (Filter.Eventually.of_forall fun p => ?_)
  · exact (continuous_iteratedPositionDeriv j m hmm).aestronglyMeasurable
  · exact norm_iteratedPositionDeriv_le j m hmm p.1 p.2

/-! ## The `L¹` transfer -/

/-- **A pure position derivative of a moment is integrable.**

The weight order is `s := L − |β|`, the same slack `Limit.integrable_physMoment_of_memPhysHkEll`
spends at derivative order `0`: `⟨v⟩^{-s} ∈ L²` by `hslack`, and `⟨v⟩^{s}‖∂_x^m(v^β u)‖ ∈ L²`
because the weight commutes **inside** the derivative
(`iteratedPositionDeriv_const_mul`), turning each of the `d + 1` dominating moments into
`∂_x^m(v^{β + s e_i} u)` — of degree `|β| + s = L` exactly, which is what the class controls.

Regime: every `d`, `K`, `L`, `j`; `m ≤ K`, `|β| ≤ L`, `d < 2(L − |β|)`. -/
theorem integrable_iteratedPositionDeriv_physMoment {K L m : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u)
    (hm : m ≤ K) {β : Fin d → ℕ} (hβ : (∑ i, β i) ≤ L)
    (hslack : d < 2 * (L - ∑ i, β i)) (j : Fin d) :
    Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j m (fun x v => CylinderFourier.velMonomial β v * u x v) p.1 p.2)
      (physProdMeasure d) := by
  classical
  set s : ℕ := L - ∑ i, β i with hs
  set G : X d → EuclideanSpace ℝ (Fin d) → ℂ := fun x v =>
    iteratedPositionDeriv j m (fun x v => CylinderFourier.velMonomial β v * u x v) x v with hG
  have hmoment : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞) (physMoment β u) :=
    contDiff_physMoment β hu.contDiff
  have hmm : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β p.2 * u p.1 p.2) := by
    refine hmoment.of_le ?_
    exact_mod_cast hm
  have hGcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) => G p.1 p.2) :=
    continuous_iteratedPositionDeriv j m hmm
  -- the fibrewise smoothness the commutation needs
  have hfib : ∀ w : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        fun x : X d => CylinderFourier.velMonomial β w * u x w := by
    intro w
    have hinc : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        (fun x : X d => ((x, w) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_id.prodMk contDiff_const
    exact hmm.comp hinc
  -- the `d + 1` dominating moments, each with the weight commuted inside
  have h0 : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖physMoment (0 : Fin d → ℕ) G p‖) 2 (physProdMeasure d) := by
    have hmem := memLp_iteratedPositionDeriv_physMoment hu hm hβ j
    have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖physMoment (0 : Fin d → ℕ) G p‖)
        = fun p : X d × EuclideanSpace ℝ (Fin d) => ‖G p.1 p.2‖ := by
      funext p
      rw [physMoment_zero]
    rw [hfun]
    exact hmem.norm
  have hjs : ∀ i : Fin d, MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖physMoment (Pi.single i s) G p‖) 2 (physProdMeasure d) := by
    intro i
    have hcomm : ∀ p : X d × EuclideanSpace ℝ (Fin d),
        physMoment (Pi.single i s) G p
          = iteratedPositionDeriv j m
              (fun x v =>
                CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) v * u x v)
              p.1 p.2 := by
      intro p
      have hmul := iteratedPositionDeriv_const_mul j m
        (c := fun w : EuclideanSpace ℝ (Fin d) => ((w i : ℝ) : ℂ) ^ s)
        (u := fun x v => CylinderFourier.velMonomial β v * u x v) hfib p.1 p.2
      have hleft : physMoment (Pi.single i s) G p = ((p.2 i : ℝ) : ℂ) ^ s * G p.1 p.2 := by
        rw [physMoment_apply, velMonomial_pi_single]
      have hshape : (fun (x : X d) (w : EuclideanSpace ℝ (Fin d)) =>
            ((w i : ℝ) : ℂ) ^ s * (CylinderFourier.velMonomial β w * u x w))
          = fun (x : X d) (w : EuclideanSpace ℝ (Fin d)) =>
            CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u x w := by
        funext x w
        rw [velMonomial_add_single β i s w]
        ring
      rw [hleft, hG, ← hmul, hshape]
    have hdeg : (∑ x, (β + (Pi.single i s : Fin d → ℕ)) x) ≤ L := by
      rw [sum_add_pi_single, hs]
      omega
    have hmem := memLp_iteratedPositionDeriv_physMoment hu hm hdeg j
    have hfun : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖physMoment (Pi.single i s) G p‖)
        = fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖iteratedPositionDeriv j m
            (fun x v => CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) v * u x v)
            p.1 p.2‖ := by
      funext p
      rw [hcomm p]
    rw [hfun]
    exact hmem.norm
  have hsum : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ∑ i : Fin d, ‖physMoment (Pi.single i s) G p‖) 2 (physProdMeasure d) :=
    memLp_finsetSum _ fun i _ => hjs i
  have hdom : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      physMomentDomConst d s * (‖physMoment (0 : Fin d → ℕ) G p‖
        + ∑ i : Fin d, ‖physMoment (Pi.single i s) G p‖)) 2 (physProdMeasure d) :=
    (h0.add hsum).const_mul _
  have hGw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * ‖G p.1 p.2‖) 2 (physProdMeasure d) := by
    refine hdom.of_le ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact (((continuous_velocityBracket.comp continuous_snd).pow s).mul
        hGcont.norm).aestronglyMeasurable
    · have hlhs0 : (0 : ℝ) ≤ velocityBracket p.2 ^ s * ‖G p.1 p.2‖ :=
        mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le s) (norm_nonneg _)
      have hrhs0 : (0 : ℝ) ≤ physMomentDomConst d s * (‖physMoment (0 : Fin d → ℕ) G p‖
          + ∑ i : Fin d, ‖physMoment (Pi.single i s) G p‖) :=
        mul_nonneg (physMomentDomConst_nonneg d s) (by positivity)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlhs0, abs_of_nonneg hrhs0]
      exact velocityBracket_pow_mul_norm_le s G p
  -- Cauchy--Schwarz against the negative power
  have hw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹) 2 (physProdMeasure d) :=
    memLp_velocityBracket_neg_pow d (by rw [hs]; exact hslack)
  have hmul : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹
        * ((velocityBracket p.2 ^ s : ℝ) * ‖G p.1 p.2‖)) 1 (physProdMeasure d) :=
    MemLp.fun_mul hw hGw
  have hint : Integrable (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹
        * ((velocityBracket p.2 ^ s : ℝ) * ‖G p.1 p.2‖)) (physProdMeasure d) :=
    memLp_one_iff_integrable.mp hmul
  refine hint.mono hGcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  have hB0 : (0 : ℝ) < velocityBracket p.2 := velocityBracket_pos p.2
  have hcancel : (velocityBracket p.2 ^ s : ℝ)⁻¹
      * ((velocityBracket p.2 ^ s : ℝ) * ‖G p.1 p.2‖) = ‖G p.1 p.2‖ := by
    rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hB0 s).ne', one_mul]
  rw [Real.norm_eq_abs, hcancel, abs_of_nonneg (norm_nonneg _)]

end

end Limit

end LandauDamping
