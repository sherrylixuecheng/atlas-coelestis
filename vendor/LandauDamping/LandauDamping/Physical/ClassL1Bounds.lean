import LandauDamping.Physical.ClassL1Core

/-!
# `L¹` bounds on the derivatives of a moment, with the constant bound before the function

`Limit.exists_bound_integral_physMoment` is the `L¹` bound at derivative order `0`.  This module is
the same statement one derivative up, in each of the two directions, and it is what the
FTC–Fubini route for the competitor's time derivative rests on
(`MATH-R10-time-derivative-route`): that route needs the `L¹` norm of `v^α∂_sg(s)` to be bounded
**uniformly in `s`**, and the only `s`-uniform quantity the physical class supplies is
`Limit.physHkEllNorm` through the competitor's `hcont`.

* `Limit.exists_bound_integral_norm_fderiv_physMoment` — one **velocity** derivative:
  `∫‖∂(v^αu)‖ ≤ C·‖u‖_{H^K_L}`.  The pointwise input is the `m = 1` commutator
  `Limit.norm_coordPow_mul_fderiv_physMoment_le`, which converts the velocity weight into a
  neighbouring moment plus a lower-order remainder.
* `Limit.exists_bound_integral_iteratedPositionDeriv_physMoment` — `m` **position** derivatives:
  `∫‖∂_x^m(v^βu)‖ ≤ C·‖u‖_{H^K_L}`.  Cheaper, because a position derivative commutes with the
  velocity weight on the nose (`Limit.iteratedPositionDeriv_const_mul`) and no remainder appears.

In both, the constant depends on `d`, `K`, `L` and the multi-index only — **never on `u`**
(`AGENTS.md`: constants uniform-by-type), which is the whole point: the same constant serves every
time of the horizon.  (Neither exhibited constant depends on the derivative order `m` or on the
component `j` either, but the statements bind those outside the `∃` anyway, so nothing downstream
may rely on that.)

## Regime

Every `d`, `K`, `L`; `1 ≤ K` (velocity) or `m ≤ K` (position), `|α| ≤ L` and the Cauchy–Schwarz
slack `d < 2(L − |α|)`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers throughout; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The velocity direction -/

/-- **The pointwise weighted bound on one velocity derivative of a moment**, extracted from the
proof of `Limit.memLp_velocityBracket_pow_mul_norm_fderiv` so that the `L²` *bound* — and not only
membership — can be read off it.

Regime: every `d`, `α`, `s`, `p`; `u` differentiable. -/
theorem velocityBracket_pow_mul_norm_fderiv_physMoment_le
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hu : Differentiable ℝ (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2))
    (α : Fin d → ℕ) (s : ℕ) (p : X d × EuclideanSpace ℝ (Fin d)) :
    velocityBracket p.2 ^ s * ‖fderiv ℝ (physMoment α u) p‖
      ≤ physMomentDomConst d s * (‖fderiv ℝ (physMoment α u) p‖
          + ∑ i : Fin d, (‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
              + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖)) := by
  classical
  set G : X d → EuclideanSpace ℝ (Fin d) → ℂ := fun x v =>
    ((‖fderiv ℝ (physMoment α u) (x, v)‖ : ℝ) : ℂ) with hG
  have hweight := velocityBracket_pow_mul_norm_le s G p
  have hG0 : ‖physMoment (0 : Fin d → ℕ) G p‖ = ‖fderiv ℝ (physMoment α u) p‖ := by
    rw [physMoment_zero, hG, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hGi : ∀ i : Fin d, ‖physMoment (Pi.single i s) G p‖
      = |p.2 i| ^ s * ‖fderiv ℝ (physMoment α u) p‖ := by
    intro i
    rw [physMoment_apply, velMonomial_pi_single, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, hG, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  have hGnorm : ‖G p.1 p.2‖ = ‖fderiv ℝ (physMoment α u) p‖ := by
    rw [hG, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  rw [hGnorm] at hweight
  refine hweight.trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (physMomentDomConst_nonneg d s)
  rw [hG0]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [hGi i]
  exact norm_coordPow_mul_fderiv_physMoment_le α i s hu p

/-- Each velocity-derivative piece has `L²` norm at most `(1 + s)·‖u‖_{H^K_L}`. -/
theorem toReal_eLpNorm_fderiv_piece_le {K L : ℕ} (hK : 1 ≤ K)
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) {γ : Fin d → ℕ} {s : ℕ}
    (hγ : (∑ i, γ i) ≤ L) {δ : Fin d → ℕ} (hδ : (∑ i, δ i) ≤ L) :
    (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖fderiv ℝ (physMoment γ u) p‖ + (s : ℝ) * ‖physMoment δ u p‖) 2
      (physProdMeasure d)).toReal ≤ (1 + (s : ℝ)) * physHkEllNorm K L u := by
  classical
  set μ : Measure (X d × EuclideanSpace ℝ (Fin d)) := physProdMeasure d with hμ
  have hA : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖fderiv ℝ (physMoment γ u) p‖) 2 μ := memLp_norm_fderiv_physMoment hK hu hγ
  have hB : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (s : ℝ) * ‖physMoment δ u p‖) 2 μ := (memLp_physMoment hu hδ).norm.const_mul _
  have htri : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖fderiv ℝ (physMoment γ u) p‖ + (s : ℝ) * ‖physMoment δ u p‖) 2 μ
      ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖fderiv ℝ (physMoment γ u) p‖) 2 μ
        + eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            (s : ℝ) * ‖physMoment δ u p‖) 2 μ :=
    eLpNorm_add_le one_le_two
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hA.eLpNorm_ne_top, hB.eLpNorm_ne_top⟩) htri
  rw [ENNReal.toReal_add hA.eLpNorm_ne_top hB.eLpNorm_ne_top] at htoReal
  refine htoReal.trans ?_
  -- the two summands
  have hAle : (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖fderiv ℝ (physMoment γ u) p‖) 2 μ).toReal ≤ physHkEllNorm K L u := by
    have hcongr : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖fderiv ℝ (physMoment γ u) p‖) 2 μ
        = eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ 1 (physMoment γ u) p) 2 μ :=
      eLpNorm_congr_norm_ae hA.aestronglyMeasurable
        (hu.memLp (mem_multiIndexLeDeg.mpr hγ) hK).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (norm_nonneg _), norm_iteratedFDeriv_one])
    rw [hcongr]
    exact eLpNorm_le_physHkEllNorm hu (mem_multiIndexLeDeg.mpr hγ) hK
  have hBle : (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (s : ℝ) * ‖physMoment δ u p‖) 2 μ).toReal ≤ (s : ℝ) * physHkEllNorm K L u := by
    have hsmul : (fun p : X d × EuclideanSpace ℝ (Fin d) => (s : ℝ) * ‖physMoment δ u p‖)
        = (s : ℝ) • (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖physMoment δ u p‖) := rfl
    rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal (by positivity : (0 : ℝ) ≤ (s : ℝ)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ (s : ℝ)),
      eLpNorm_norm _ (memLp_physMoment hu hδ).aestronglyMeasurable]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcongr : eLpNorm (physMoment δ u) 2 μ
        = eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            iteratedFDeriv ℝ 0 (physMoment δ u) p) 2 μ :=
      eLpNorm_congr_norm_ae (memLp_physMoment hu hδ).aestronglyMeasurable
        (hu.memLp (mem_multiIndexLeDeg.mpr hδ) (Nat.zero_le K)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p =>
        (norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := physMoment δ u) (x := p)).symm)
    rw [hcongr]
    exact eLpNorm_le_physHkEllNorm hu (mem_multiIndexLeDeg.mpr hδ) (Nat.zero_le K)
  nlinarith [hAle, hBle, physHkEllNorm_nonneg K L u]

/-- **The `L¹` bound on one velocity derivative of a moment.**

    ∫‖∂(v^αu)‖ ≤ C(d, K, L, α)·‖u‖_{H^K_L} ,

with the constant bound **before** `u`.  Cauchy–Schwarz against `⟨v⟩^{-s}` at `s = L − |α|`, the
weighted `L²` norm being controlled by the `m = 1` velocity commutator.

Regime: every `d`, `K`, `L`, `α` with `1 ≤ K`, `|α| ≤ L` and `d < 2(L − |α|)`. -/
theorem exists_bound_integral_norm_fderiv_physMoment (K L : ℕ) (hK : 1 ≤ K) (α : Fin d → ℕ)
    (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
      (∫ p, ‖fderiv ℝ (physMoment α u) p‖ ∂(physProdMeasure d))
        ≤ C * physHkEllNorm K L u := by
  classical
  set s : ℕ := L - ∑ i, α i with hs
  refine ⟨velWeightNorm d s * (physMomentDomConst d s * ((d : ℝ) + 1) * (1 + (s : ℝ))), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ physMomentDomConst d s := physMomentDomConst_nonneg d s
    have h2 : (0 : ℝ) ≤ velWeightNorm d s := velWeightNorm_nonneg d s
    positivity
  intro u hu
  have hslack' : d < 2 * s := by rw [hs]; exact hslack
  have hudiff : Differentiable ℝ (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) :=
    hu.contDiff.differentiable (by exact_mod_cast (by omega : K ≠ 0))
  have hαs : (∑ i, α i) + s ≤ L := by rw [hs]; omega
  -- the weighted `L²` bound, through the `d + 1` pieces
  have hdeg : ∀ i : Fin d, (∑ x, (α + (Pi.single i s : Fin d → ℕ)) x) ≤ L := by
    intro i
    rw [sum_add_pi_single]
    omega
  have hdeg' : ∀ i : Fin d, (∑ x, (α + (Pi.single i (s - 1) : Fin d → ℕ)) x) ≤ L := by
    intro i
    rw [sum_add_pi_single]
    omega
  have hweighted : (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * ‖fderiv ℝ (physMoment α u) p‖) 2
      (physProdMeasure d)).toReal
      ≤ physMomentDomConst d s * ((d : ℝ) + 1) * ((1 + (s : ℝ)) * physHkEllNorm K L u) := by
    refine toReal_eLpNorm_le_of_pieces
      (G := fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (velocityBracket p.2 ^ s : ℝ) * ‖fderiv ℝ (physMoment α u) p‖)
      (P0 := fun p : X d × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (physMoment α u) p‖)
      (P := fun (i : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) =>
        ‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
          + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖)
      (B := (1 + (s : ℝ)) * physHkEllNorm K L u)
      (physMomentDomConst_nonneg d s)
      (memLp_norm_fderiv_physMoment hK hu hα)
      (fun i => (memLp_norm_fderiv_physMoment hK hu (hdeg i)).add
        ((memLp_physMoment hu (hdeg' i)).norm.const_mul ((s : ℝ))))
      (fun p => ?_) ?_ (fun i => ?_)
    · have hlhs : ‖(velocityBracket p.2 ^ s : ℝ) * ‖fderiv ℝ (physMoment α u) p‖‖
          = velocityBracket p.2 ^ s * ‖fderiv ℝ (physMoment α u) p‖ :=
        Real.norm_of_nonneg
          (mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le s) (norm_nonneg _))
      have hnn0 : ‖‖fderiv ℝ (physMoment α u) p‖‖ = ‖fderiv ℝ (physMoment α u) p‖ :=
        Real.norm_of_nonneg (norm_nonneg _)
      have hnni : ∀ i : Fin d,
          ‖‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
            + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖‖
          = ‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
            + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖ := by
        intro i
        exact Real.norm_of_nonneg (by positivity)
      rw [hlhs, hnn0]
      have hsumrw : (∑ i : Fin d,
            ‖‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
              + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖‖)
          = ∑ i : Fin d,
            (‖fderiv ℝ (physMoment (α + (Pi.single i s : Fin d → ℕ)) u) p‖
              + (s : ℝ) * ‖physMoment (α + (Pi.single i (s - 1) : Fin d → ℕ)) u p‖) :=
        Finset.sum_congr rfl fun i _ => hnni i
      rw [hsumrw]
      exact velocityBracket_pow_mul_norm_fderiv_physMoment_le hudiff α s p
    · have hcongr : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            ‖fderiv ℝ (physMoment α u) p‖) 2 (physProdMeasure d)
          = eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
              iteratedFDeriv ℝ 1 (physMoment α u) p) 2 (physProdMeasure d) :=
        eLpNorm_congr_norm_ae (memLp_norm_fderiv_physMoment hK hu hα).aestronglyMeasurable
          (hu.memLp (mem_multiIndexLeDeg.mpr hα) hK).aestronglyMeasurable
          (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_iteratedFDeriv_one])
      rw [hcongr]
      refine le_trans (eLpNorm_le_physHkEllNorm hu (mem_multiIndexLeDeg.mpr hα) hK) ?_
      nlinarith [physHkEllNorm_nonneg K L u, (by positivity : (0 : ℝ) ≤ (s : ℝ))]
    · exact toReal_eLpNorm_fderiv_piece_le hK hu (hdeg i) (hdeg' i)
  -- Cauchy–Schwarz
  have hcs := integral_le_velWeightNorm_mul (d := d) (s := s) hslack'
    (g := fun p : X d × EuclideanSpace ℝ (Fin d) => ‖fderiv ℝ (physMoment α u) p‖)
    (fun p => norm_nonneg _)
    (memLp_norm_fderiv_physMoment hK hu hα).aestronglyMeasurable
    (memLp_velocityBracket_pow_mul_norm_fderiv hK hu hαs)
  refine hcs.trans ?_
  have hw0 : (0 : ℝ) ≤ velWeightNorm d s := velWeightNorm_nonneg d s
  calc velWeightNorm d s * (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ s : ℝ) * ‖fderiv ℝ (physMoment α u) p‖) 2
          (physProdMeasure d)).toReal
      ≤ velWeightNorm d s
          * (physMomentDomConst d s * ((d : ℝ) + 1) * ((1 + (s : ℝ)) * physHkEllNorm K L u)) :=
        mul_le_mul_of_nonneg_left hweighted hw0
    _ = velWeightNorm d s * (physMomentDomConst d s * ((d : ℝ) + 1) * (1 + (s : ℝ)))
          * physHkEllNorm K L u := by ring

/-! ## The position direction -/

/-- **The velocity weight commutes through a pure position derivative**, so the `d + 1` dominating
pieces of a position derivative are again position derivatives — of neighbouring moments, with no
Leibniz remainder.  Extracted from the proof of
`Limit.integrable_iteratedPositionDeriv_physMoment`.

Regime: every `d`, `K`, `L`, `m ≤ K`, `β`, `i`, `s`, `j`, `p`. -/
theorem physMoment_pi_single_iteratedPositionDeriv {K L m : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) (hm : m ≤ K)
    (β : Fin d → ℕ) (i : Fin d) (s : ℕ) (j : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) :
    physMoment (Pi.single i s)
        (fun x v => iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial β w * u y w) x v) p
      = iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
          p.1 p.2 := by
  classical
  have hmoment : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞) (physMoment β u) :=
    contDiff_physMoment β hu.contDiff
  have hmm : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun q : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β q.2 * u q.1 q.2) := by
    refine hmoment.of_le ?_
    exact_mod_cast hm
  have hfib : ∀ w : EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        fun x : X d => CylinderFourier.velMonomial β w * u x w := by
    intro w
    have hinc : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
        (fun x : X d => ((x, w) : X d × EuclideanSpace ℝ (Fin d))) :=
      contDiff_id.prodMk contDiff_const
    exact hmm.comp hinc
  have hmul := iteratedPositionDeriv_const_mul j m
    (c := fun w : EuclideanSpace ℝ (Fin d) => ((w i : ℝ) : ℂ) ^ s)
    (u := fun x v => CylinderFourier.velMonomial β v * u x v) hfib p.1 p.2
  have hleft : physMoment (Pi.single i s)
      (fun x v => iteratedPositionDeriv j m
        (fun y w => CylinderFourier.velMonomial β w * u y w) x v) p
      = ((p.2 i : ℝ) : ℂ) ^ s
        * iteratedPositionDeriv j m
            (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2 := by
    rw [physMoment_apply, velMonomial_pi_single]
  have hshape : (fun (x : X d) (w : EuclideanSpace ℝ (Fin d)) =>
        ((w i : ℝ) : ℂ) ^ s * (CylinderFourier.velMonomial β w * u x w))
      = fun (x : X d) (w : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u x w := by
    funext x w
    rw [velMonomial_add_single β i s w]
    ring
  rw [hleft, ← hmul, hshape]

/-- A pure position derivative of a moment has `L²` norm at most the class norm: pointwise it is
dominated by the class's own `iteratedFDeriv` (`Limit.norm_iteratedPositionDeriv_le`). -/
theorem toReal_eLpNorm_iteratedPositionDeriv_physMoment_le {K L m : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) (hm : m ≤ K)
    {γ : Fin d → ℕ} (hγ : (∑ i, γ i) ≤ L) (j : Fin d) :
    (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j m (fun y w => CylinderFourier.velMonomial γ w * u y w) p.1 p.2) 2
      (physProdMeasure d)).toReal ≤ physHkEllNorm K L u := by
  have hmoment : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞) (physMoment γ u) :=
    contDiff_physMoment γ hu.contDiff
  have hmm : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun q : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial γ q.2 * u q.1 q.2) := by
    refine hmoment.of_le ?_
    exact_mod_cast hm
  have hmono : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        iteratedPositionDeriv j m (fun y w => CylinderFourier.velMonomial γ w * u y w) p.1 p.2) 2
        (physProdMeasure d)
      ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          iteratedFDeriv ℝ m (physMoment γ u) p) 2 (physProdMeasure d) :=
    eLpNorm_mono (continuous_iteratedPositionDeriv j m hmm).aestronglyMeasurable
      fun p => norm_iteratedPositionDeriv_le j m hmm p.1 p.2
  have hfin : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedFDeriv ℝ m (physMoment γ u) p) 2 (physProdMeasure d) ≠ ⊤ :=
    eLpNorm_ne_top_of_memPhysHkEll hu (mem_multiIndexLeDeg.mpr hγ) hm
  exact (ENNReal.toReal_mono hfin hmono).trans
    (eLpNorm_le_physHkEllNorm hu (mem_multiIndexLeDeg.mpr hγ) hm)

/-- The pointwise weighted bound on `m` position derivatives of a moment: the `d + 1` dominating
pieces, with the weight commuted inside. -/
theorem velocityBracket_pow_mul_norm_iteratedPositionDeriv_le {K L m : ℕ}
    {u : X d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : MemPhysHkEll K L u) (hm : m ≤ K)
    (β : Fin d → ℕ) (s : ℕ) (j : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) :
    (velocityBracket p.2 ^ s : ℝ)
        * ‖iteratedPositionDeriv j m
            (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖
      ≤ physMomentDomConst d s
        * (‖iteratedPositionDeriv j m
              (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖
          + ∑ i : Fin d, ‖iteratedPositionDeriv j m
              (fun y w =>
                CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
              p.1 p.2‖) := by
  classical
  have hbase := velocityBracket_pow_mul_norm_le s
    (fun x v => iteratedPositionDeriv j m
      (fun y w => CylinderFourier.velMonomial β w * u y w) x v) p
  have hzero : ‖physMoment (0 : Fin d → ℕ)
        (fun x v => iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial β w * u y w) x v) p‖
      = ‖iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖ := by
    rw [physMoment_zero]
  have hsum : (∑ i : Fin d, ‖physMoment (Pi.single i s)
        (fun x v => iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial β w * u y w) x v) p‖)
      = ∑ i : Fin d, ‖iteratedPositionDeriv j m
          (fun y w =>
            CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
          p.1 p.2‖ :=
    Finset.sum_congr rfl fun i _ => by
      rw [physMoment_pi_single_iteratedPositionDeriv hu hm β i s j p]
  rw [hzero, hsum] at hbase
  exact hbase

/-- **The `L¹` bound on `m` position derivatives of a moment.**

    ∫‖∂_x^m(v^βu)‖ ≤ C(d, K, L, β)·‖u‖_{H^K_L} ,

with the constant bound **before** `u`.  Cheaper than the velocity direction: the weight commutes
through the derivative on the nose, so the `d + 1` pieces are again position derivatives of
neighbouring moments and no Leibniz remainder appears.

Regime: every `d`, `K`, `L`, `m`, `β`, `j` with `m ≤ K`, `|β| ≤ L` and `d < 2(L − |β|)`. -/
theorem exists_bound_integral_iteratedPositionDeriv_physMoment (K L m : ℕ) (hm : m ≤ K)
    (β : Fin d → ℕ) (hβ : (∑ i, β i) ≤ L) (hslack : d < 2 * (L - ∑ i, β i)) (j : Fin d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : X d → EuclideanSpace ℝ (Fin d) → ℂ, MemPhysHkEll K L u →
      (∫ p, ‖iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖ ∂(physProdMeasure d))
        ≤ C * physHkEllNorm K L u := by
  classical
  set s : ℕ := L - ∑ i, β i with hs
  refine ⟨velWeightNorm d s * (physMomentDomConst d s * ((d : ℝ) + 1)), ?_, ?_⟩
  · have h1 : (0 : ℝ) ≤ physMomentDomConst d s := physMomentDomConst_nonneg d s
    have h2 : (0 : ℝ) ≤ velWeightNorm d s := velWeightNorm_nonneg d s
    positivity
  intro u hu
  have hslack' : d < 2 * s := by rw [hs]; exact hslack
  have hdeg : ∀ i : Fin d, (∑ x, (β + (Pi.single i s : Fin d → ℕ)) x) ≤ L := by
    intro i
    rw [sum_add_pi_single]
    omega
  have hmemG : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      iteratedPositionDeriv j m (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2) 2
      (physProdMeasure d) := memLp_iteratedPositionDeriv_physMoment hu hm hβ j
  have hmemP : ∀ i : Fin d, MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedPositionDeriv j m
        (fun y w => CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
        p.1 p.2‖) 2 (physProdMeasure d) := fun i =>
    (memLp_iteratedPositionDeriv_physMoment hu hm (hdeg i) j).norm
  have hcd : ContDiff ℝ ((m : ℕ) : WithTop ℕ∞)
      (fun q : X d × EuclideanSpace ℝ (Fin d) =>
        CylinderFourier.velMonomial β q.2 * u q.1 q.2) := by
    refine (contDiff_physMoment β hu.contDiff).of_le ?_
    exact_mod_cast hm
  have hcont : Continuous (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)
        * ‖iteratedPositionDeriv j m
            (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖) :=
    ((continuous_velocityBracket.comp continuous_snd).pow s).mul
      (continuous_iteratedPositionDeriv j m hcd).norm
  have hgw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)
        * ‖iteratedPositionDeriv j m
            (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖) 2
      (physProdMeasure d) := by
    have hpieces := hmemG.norm.add
      (memLp_finsetSum (Finset.univ : Finset (Fin d)) fun i _ => hmemP i)
    refine MemLp.of_le (hpieces.const_mul (physMomentDomConst d s))
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    have hlhs0 : (0 : ℝ) ≤ velocityBracket p.2 ^ s
        * ‖iteratedPositionDeriv j m
            (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖ :=
      mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le s) (norm_nonneg _)
    have hrhs0 : (0 : ℝ) ≤ physMomentDomConst d s
        * (‖iteratedPositionDeriv j m
              (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖
          + ∑ i : Fin d, ‖iteratedPositionDeriv j m
              (fun y w =>
                CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
              p.1 p.2‖) := by
      refine mul_nonneg (physMomentDomConst_nonneg d s) ?_
      have h1 : (0 : ℝ) ≤ ∑ i : Fin d, ‖iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
          p.1 p.2‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
      have h2 : (0 : ℝ) ≤ ‖iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖ := norm_nonneg _
      linarith
    simp only [Pi.add_apply]
    rw [Real.norm_of_nonneg hlhs0, Real.norm_of_nonneg hrhs0]
    exact velocityBracket_pow_mul_norm_iteratedPositionDeriv_le hu hm β s j p
  have hweighted : (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)
        * ‖iteratedPositionDeriv j m
            (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖) 2
      (physProdMeasure d)).toReal
      ≤ physMomentDomConst d s * ((d : ℝ) + 1) * physHkEllNorm K L u := by
    refine toReal_eLpNorm_le_of_pieces
      (G := fun p : X d × EuclideanSpace ℝ (Fin d) =>
        (velocityBracket p.2 ^ s : ℝ)
          * ‖iteratedPositionDeriv j m
              (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖)
      (P0 := fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖)
      (P := fun (i : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) =>
        ‖iteratedPositionDeriv j m
          (fun y w => CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
          p.1 p.2‖)
      (B := physHkEllNorm K L u)
      (physMomentDomConst_nonneg d s) hmemG.norm hmemP (fun p => ?_) ?_ (fun i => ?_)
    · have hlhs : ‖(velocityBracket p.2 ^ s : ℝ)
            * ‖iteratedPositionDeriv j m
                (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖‖
          = velocityBracket p.2 ^ s
            * ‖iteratedPositionDeriv j m
                (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖ :=
        Real.norm_of_nonneg
          (mul_nonneg (pow_nonneg (velocityBracket_pos p.2).le s) (norm_nonneg _))
      have hnn0 : ‖‖iteratedPositionDeriv j m
            (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖‖
          = ‖iteratedPositionDeriv j m
              (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖ :=
        Real.norm_of_nonneg (norm_nonneg _)
      have hsumrw : (∑ i : Fin d, ‖‖iteratedPositionDeriv j m
            (fun y w =>
              CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
            p.1 p.2‖‖)
          = ∑ i : Fin d, ‖iteratedPositionDeriv j m
            (fun y w =>
              CylinderFourier.velMonomial (β + (Pi.single i s : Fin d → ℕ)) w * u y w)
            p.1 p.2‖ :=
        Finset.sum_congr rfl fun i _ => Real.norm_of_nonneg (norm_nonneg _)
      rw [hlhs, hnn0, hsumrw]
      exact velocityBracket_pow_mul_norm_iteratedPositionDeriv_le hu hm β s j p
    · rw [eLpNorm_norm _ hmemG.aestronglyMeasurable]
      exact toReal_eLpNorm_iteratedPositionDeriv_physMoment_le hu hm hβ j
    · rw [eLpNorm_norm _ (memLp_iteratedPositionDeriv_physMoment hu hm (hdeg i) j).aestronglyMeasurable]
      exact toReal_eLpNorm_iteratedPositionDeriv_physMoment_le hu hm (hdeg i) j
  have hcs := integral_le_velWeightNorm_mul (d := d) (s := s) hslack'
    (g := fun p : X d × EuclideanSpace ℝ (Fin d) =>
      ‖iteratedPositionDeriv j m
        (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖)
    (fun p => norm_nonneg _) hmemG.norm.aestronglyMeasurable hgw
  refine hcs.trans ?_
  have hw0 : (0 : ℝ) ≤ velWeightNorm d s := velWeightNorm_nonneg d s
  calc velWeightNorm d s * (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ s : ℝ)
            * ‖iteratedPositionDeriv j m
                (fun y w => CylinderFourier.velMonomial β w * u y w) p.1 p.2‖) 2
          (physProdMeasure d)).toReal
      ≤ velWeightNorm d s * (physMomentDomConst d s * ((d : ℝ) + 1) * physHkEllNorm K L u) :=
        mul_le_mul_of_nonneg_left hweighted hw0
    _ = velWeightNorm d s * (physMomentDomConst d s * ((d : ℝ) + 1))
          * physHkEllNorm K L u := by ring

end

end Limit

end LandauDamping
