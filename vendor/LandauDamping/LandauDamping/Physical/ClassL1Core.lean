import LandauDamping.Physical.ClassVelocityStep
import LandauDamping.Physical.ClassPositionDeriv

/-!
# `L¹` bounds against the class norm — the two reusable steps

`Limit.exists_bound_integral_physMoment` bounds `∫‖v^β u‖` by a constant times
`Limit.physHkEllNorm K L u`, with the constant bound **before** `u`.  Layer D needs the same for
*derivatives* of moments — one velocity derivative and `m` position derivatives — because the
time-derivative route (`MATH-R10-time-derivative-route`) rests on a uniform-in-time `L¹` bound and
the physical class controls only `L²` norms at each time.

Rather than repeat the argument twice, this module isolates the two steps it factors through:

* `Limit.integral_le_velWeightNorm_mul` — **Cauchy–Schwarz, once.**  A nonnegative `g` with
  `⟨v⟩^s g ∈ L²` is integrable with `∫g ≤ ‖⟨v⟩^{-s}‖_{L²}·‖⟨v⟩^s g‖_{L²}`, the first factor being
  finite exactly under the slack `d < 2s`.  The constant is named
  (`Limit.velWeightNorm`) so that it can be bound before the function.
* `Limit.toReal_eLpNorm_le_of_pieces` — **the `d + 1` dominating pieces, once.**  If
  `‖G‖ ≤ C(‖P₀‖ + ∑_i‖P_i‖) ` pointwise and each piece has `L²` norm at most `B`, then
  `‖G‖_{L²} ≤ C(d+1)B`.  This is the shape every weighted bound in this development has, because
  `Limit.velocityBracket_pow_mul_norm_le` produces exactly it.

The first names its constant (`Limit.velWeightNorm`) so that it can be bound outside the function
it is uniform in; the second takes `C` and `B` as ordinary binders, which puts them outside by
construction (`AGENTS.md`: constants uniform-by-type).

## Regime

Every `d`, every `s`, every `C, B ≥ 0`; the slack `d < 2s` is needed only by the first.  No
smallness, no Gevrey, no `ε`.

## Fidelity

Helpers throughout; no source `label:`.  Infrastructure for blueprint item 19.25 as corrected by
`MATH-R10-time-derivative-route`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The weight's own `L²` norm -/

/-- **The `L²` norm of the negative velocity weight** `⟨v⟩^{-s}` on `Q_d × ℝ^d`, as a named real
constant.  Finite exactly under `d < 2s` (`Limit.memLp_velocityBracket_neg_pow`); it is the
constant every Cauchy–Schwarz step below spends. -/
def velWeightNorm (d s : ℕ) : ℝ :=
  (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
    (velocityBracket p.2 ^ s : ℝ)⁻¹) 2 (physProdMeasure d)).toReal

theorem velWeightNorm_nonneg (d s : ℕ) : 0 ≤ velWeightNorm d s := ENNReal.toReal_nonneg

/-! ## Cauchy–Schwarz, once -/

/-- **The `L¹` bound from a weighted `L²` bound.**

    ∫ g ≤ ‖⟨v⟩^{-s}‖_{L²} · ‖⟨v⟩^{s} g‖_{L²} ,

for a nonnegative measurable `g`.  This is the single Cauchy–Schwarz every `L¹` bound in Layer D
spends, stated once.

Regime: every `d`, every `s` with `d < 2s`. -/
theorem integral_le_velWeightNorm_mul {s : ℕ} (hslack : d < 2 * s)
    {g : X d × EuclideanSpace ℝ (Fin d) → ℝ} (hg0 : ∀ p, 0 ≤ g p)
    (hgm : AEStronglyMeasurable g (physProdMeasure d))
    (hgw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * g p) 2 (physProdMeasure d)) :
    (∫ p, g p ∂(physProdMeasure d))
      ≤ velWeightNorm d s
        * (eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            (velocityBracket p.2 ^ s : ℝ) * g p) 2 (physProdMeasure d)).toReal := by
  classical
  have hw : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹) 2 (physProdMeasure d) :=
    memLp_velocityBracket_neg_pow d hslack
  have hcancel : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      (velocityBracket p.2 ^ s : ℝ)⁻¹ * ((velocityBracket p.2 ^ s : ℝ) * g p) = g p := by
    intro p
    have hB0 : (0 : ℝ) < velocityBracket p.2 := velocityBracket_pos p.2
    rw [← mul_assoc, inv_mul_cancel₀ (pow_pos hB0 s).ne', one_mul]
  have hmul : MemLp (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹ * ((velocityBracket p.2 ^ s : ℝ) * g p)) 1
      (physProdMeasure d) := MemLp.fun_mul hw hgw
  have hgint : Integrable g (physProdMeasure d) := by
    refine (memLp_one_iff_integrable.mp hmul).congr (Filter.Eventually.of_forall fun p => ?_)
    exact hcancel p
  -- the `L¹` norm as an `eLpNorm`
  have hstep1 : (∫ p, g p ∂(physProdMeasure d)) = (eLpNorm g 1 (physProdMeasure d)).toReal := by
    have hnorm : (∫ p, g p ∂(physProdMeasure d)) = ∫ p, ‖g p‖ ∂(physProdMeasure d) :=
      integral_congr_ae (Filter.Eventually.of_forall fun p =>
        (Real.norm_of_nonneg (hg0 p)).symm)
    rw [hnorm, integral_norm_eq_lintegral_eNorm hgm, eLpNorm_one_eq_lintegral_eNorm hgm]
  -- Cauchy–Schwarz at the level of `eLpNorm`
  have hstep2 : eLpNorm g 1 (physProdMeasure d)
      ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          (velocityBracket p.2 ^ s : ℝ)⁻¹) 2 (physProdMeasure d)
        * eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
            (velocityBracket p.2 ^ s : ℝ) * g p) 2 (physProdMeasure d) := by
    refine le_trans (eLpNorm_mono hgm fun p => ?_)
      (eLpNorm_smul_le_mul_eLpNorm hw.aestronglyMeasurable hgw.aestronglyMeasurable)
    have hrw : ((fun q : X d × EuclideanSpace ℝ (Fin d) => (velocityBracket q.2 ^ s : ℝ)⁻¹) •
          fun q : X d × EuclideanSpace ℝ (Fin d) => (velocityBracket q.2 ^ s : ℝ) * g q) p
        = g p := by
      simp only [smul_eq_mul]
      exact hcancel p
    exact le_of_eq (by rw [hrw])
  have hfinw : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ)⁻¹) 2 (physProdMeasure d) ≠ ⊤ := hw.eLpNorm_ne_top
  have hfing : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
      (velocityBracket p.2 ^ s : ℝ) * g p) 2 (physProdMeasure d) ≠ ⊤ := hgw.eLpNorm_ne_top
  have htoReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfinw hfing) hstep2
  rw [ENNReal.toReal_mul] at htoReal
  rw [hstep1, velWeightNorm]
  exact htoReal

/-! ## The `d + 1` dominating pieces, once -/

/-- **The weighted `L²` bound from `d + 1` pieces.**

If `‖G‖ ≤ C·(‖P₀‖ + ∑_i‖P_i‖)` pointwise and each of the `d + 1` pieces has `L²` norm at most
`B`, then `‖G‖_{L²} ≤ C(d+1)B`.  Every weighted bound in this development has that shape, because
`Limit.velocityBracket_pow_mul_norm_le` produces exactly it.

Regime: every `d`, every `C ≥ 0`; `B ≥ 0` is forced by `h0`. -/
theorem toReal_eLpNorm_le_of_pieces {G : X d × EuclideanSpace ℝ (Fin d) → ℝ}
    {P0 : X d × EuclideanSpace ℝ (Fin d) → ℝ}
    {P : Fin d → X d × EuclideanSpace ℝ (Fin d) → ℝ} {C B : ℝ} (hC : 0 ≤ C)
    (hP0 : MemLp P0 2 (physProdMeasure d)) (hP : ∀ i : Fin d, MemLp (P i) 2 (physProdMeasure d))
    (hdom : ∀ p : X d × EuclideanSpace ℝ (Fin d),
      ‖G p‖ ≤ C * (‖P0 p‖ + ∑ i : Fin d, ‖P i p‖))
    (h0 : (eLpNorm P0 2 (physProdMeasure d)).toReal ≤ B)
    (hi : ∀ i : Fin d, (eLpNorm (P i) 2 (physProdMeasure d)).toReal ≤ B) :
    (eLpNorm G 2 (physProdMeasure d)).toReal ≤ C * ((d : ℝ) + 1) * B := by
  classical
  set μ : Measure (X d × EuclideanSpace ℝ (Fin d)) := physProdMeasure d with hμ
  by_cases hG : AEStronglyMeasurable G μ
  swap
  · change (eLpNorm G 2 μ).toReal ≤ _
    rw [eLpNorm_of_not_aestronglyMeasurable hG, ENNReal.toReal_top]
    exact mul_nonneg (mul_nonneg hC (by positivity)) (ENNReal.toReal_nonneg.trans h0)
  -- the pointwise domination, at the level of `eLpNorm`
  have hmono : eLpNorm G 2 μ
      ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          C * (‖P0 p‖ + ∑ i : Fin d, ‖P i p‖)) 2 μ := by
    exact eLpNorm_mono_real hG hdom
  have hsmul : (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        C * (‖P0 p‖ + ∑ i : Fin d, ‖P i p‖))
      = C • (fun p : X d × EuclideanSpace ℝ (Fin d) =>
          ‖P0 p‖ + ∑ i : Fin d, ‖P i p‖) := rfl
  have htri : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ‖P0 p‖ + ∑ i : Fin d, ‖P i p‖) 2 μ
      ≤ eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖P0 p‖) 2 μ
        + eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) => ∑ i : Fin d, ‖P i p‖) 2 μ :=
    eLpNorm_add_le one_le_two
  have hsum : eLpNorm (fun p : X d × EuclideanSpace ℝ (Fin d) =>
        ∑ i : Fin d, ‖P i p‖) 2 μ
      ≤ ∑ i : Fin d, eLpNorm (P i) 2 μ := by
    have heq : (fun p : X d × EuclideanSpace ℝ (Fin d) => ∑ i : Fin d, ‖P i p‖)
        = ∑ i : Fin d, (fun p : X d × EuclideanSpace ℝ (Fin d) => ‖P i p‖) := by
      funext p
      simp
    rw [heq]
    have hb := eLpNorm_sum_le (μ := μ) (p := 2)
      (f := fun (i : Fin d) (p : X d × EuclideanSpace ℝ (Fin d)) => ‖P i p‖)
      (s := (Finset.univ : Finset (Fin d))) one_le_two
    refine hb.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    exact eLpNorm_norm (P i) (hP i).aestronglyMeasurable
  have hstep : eLpNorm G 2 μ
      ≤ ENNReal.ofReal C * (eLpNorm P0 2 μ + ∑ i : Fin d, eLpNorm (P i) 2 μ) := by
    refine hmono.trans ?_
    rw [hsmul, eLpNorm_const_smul, Real.enorm_eq_ofReal hC]
    refine mul_le_mul' le_rfl ?_
    refine htri.trans ?_
    rw [eLpNorm_norm P0 hP0.aestronglyMeasurable]
    exact add_le_add le_rfl hsum
  -- take `toReal`
  have hfin0 : eLpNorm P0 2 μ ≠ ⊤ := hP0.eLpNorm_ne_top
  have hfini : ∀ i : Fin d, eLpNorm (P i) 2 μ ≠ ⊤ := fun i => (hP i).eLpNorm_ne_top
  have hsumfin : (∑ i : Fin d, eLpNorm (P i) 2 μ) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => hfini i
  have hrhsfin : ENNReal.ofReal C * (eLpNorm P0 2 μ + ∑ i : Fin d, eLpNorm (P i) 2 μ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨hfin0, hsumfin⟩)
  have htoReal := ENNReal.toReal_mono hrhsfin hstep
  refine htoReal.trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_add hfin0 hsumfin,
    ENNReal.toReal_sum fun i _ => hfini i]
  have hsumle : (∑ i : Fin d, (eLpNorm (P i) 2 μ).toReal) ≤ (d : ℝ) * B := by
    calc (∑ i : Fin d, (eLpNorm (P i) 2 μ).toReal)
        ≤ ∑ _i : Fin d, B := Finset.sum_le_sum fun i _ => hi i
      _ = (d : ℝ) * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB : (0 : ℝ) ≤ B := le_trans ENNReal.toReal_nonneg h0
  nlinarith [hC, h0, hsumle, hB]

end

end Limit

end LandauDamping
