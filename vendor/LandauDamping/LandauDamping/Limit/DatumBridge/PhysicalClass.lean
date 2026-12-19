import LandauDamping.Physical.CompetitorVelocityFamily
import LandauDamping.Physical.MomentDeriv

/-!
# The datum bridge, Layer B — "smooth `h_in`" at every order

`cleanLD.tex`'s `thm:MV` (`:124`) quantifies over "every smooth `h_in` on `𝕋^d × ℝ^d`", and the
repository's datum classes read that hypothesis at **every** velocity-moment order:
`Limit.MomentData.hinsm` asks for `C^∞` fibres and `Limit.MomentData.hinenv` for an envelope at
every multi-index, with no truncation. `Limit.MemPhysSchwartz` is that reading on the physical
side — membership in `Limit.MemPhysHkEll K L` at **every** pair of orders, i.e.

* `(x,v) ↦ h_in x v` is `C^∞` on `X d × ℝ^d`, and
* every velocity moment `v^α h_in` has every derivative in `L²(Q_d × ℝ^d)`.

That the all-order reading is a strengthening of the source's displayed `|α| ≤ m` is the
pre-approved GATE P20b-B, register entry `DEC-P20b-data-allorder`; it is a property of the
repository's `MomentData`, not something this bridge introduces.

## What this layer buys, and why the shifted-family machinery is not needed

The one structural fact is `Limit.physCompetitorFamily_velMoment`:

    physCompetitorFamily (v^β·u) α = (−1)^{|β|}·physCompetitorFamily u (α + β) ,

i.e. **the `β`-shift of the competitor's family is the competitor's family of a different physical
function**, up to a unimodular constant. Together with `MemPhysSchwartz.velMoment` (the class is
closed under velocity moments) this reduces every statement about the `β`-th moment to the same
statement about the zeroth moment of `v^β·u` — so Layer C never instantiates
`Limit.isVelocityMomentFamilyOn_shift` or any other shifted-family lemma, and the Gevrey and
polynomial envelopes at `|β| > 0` are literally the `β = 0` theorems at a relabelled datum.

## Regime

Every `d`, every `u`, every multi-index, every mode, every velocity frequency. No time, no
regularization scale, no smallness, no Gevrey — the Gevrey hypothesis enters only in Layer C.

## Source

`cleanLD.tex` `thm:MV` (`:124`), the "for every smooth `h_in`" binder. Helpers throughout; the
source label is carried by Layer C.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier CoordSobolev FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open PeriodicSynthesis

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## The velocity monomial is multiplicative in the multi-index -/

/-- `v^{α+β} = v^α·v^β`, coordinatewise `pow_add`. -/
theorem velMonomial_add (α β : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    CylinderFourier.velMonomial (α + β) v
      = CylinderFourier.velMonomial α v * CylinderFourier.velMonomial β v := by
  unfold CylinderFourier.velMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← pow_add]
  rfl

/-- The `α`-th velocity moment of `v^β·u` is the `(α+β)`-th velocity moment of `u`. -/
theorem physMoment_velMoment (α β : Fin d → ℕ) (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) :
    physMoment α (fun x v => CylinderFourier.velMonomial β v * u x v) = physMoment (α + β) u := by
  funext p
  rw [physMoment_apply, physMoment_apply, velMonomial_add, mul_assoc]

/-! ## The all-order physical class -/

/-- **The physical reading of `thm:MV`'s "smooth `h_in`", at every order.**

`Limit.MemPhysHkEll K L u` at every pair `(K, L)`: the joint function is `C^K` for every `K` and
every velocity moment of order `≤ L` has every derivative of order `≤ K` in `L²(Q_d × ℝ^d)`, for
every `L`.

**Faithfulness: weaker** than `thm:MV`'s displayed hypothesis on the datum, which truncates the
velocity moments at `|α| ≤ m`. The all-order reading is forced by `Limit.MomentData`'s own
untruncated fields and is the pre-approved GATE P20b-B (`DEC-P20b-data-allorder`). -/
def MemPhysSchwartz (u : X d → EuclideanSpace ℝ (Fin d) → ℂ) : Prop :=
  ∀ K L : ℕ, MemPhysHkEll K L u

namespace MemPhysSchwartz

variable {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}

/-- The class at one pair of orders. -/
theorem memPhysHkEll (h : MemPhysSchwartz u) (K L : ℕ) : MemPhysHkEll K L u := h K L

/-- The joint function is `C^∞`. -/
theorem contDiff_infty (h : MemPhysSchwartz u) :
    ContDiff ℝ ∞ (fun p : X d × EuclideanSpace ℝ (Fin d) => u p.1 p.2) :=
  _root_.contDiff_infty.mpr fun n => by
    have := (h n 0).contDiff
    exact_mod_cast this

/-- **The class is closed under velocity moments.**  This is what makes the `β`-shift of the
competitor's family a statement about a *different physical datum* rather than about a shifted
coefficient family. -/
theorem velMoment (h : MemPhysSchwartz u) (β : Fin d → ℕ) :
    MemPhysSchwartz (fun x v => CylinderFourier.velMonomial β v * u x v) := by
  intro K L
  refine ⟨?_, ?_⟩
  · have hmon : ContDiff ℝ ((K : ℕ) : WithTop ℕ∞)
        (fun p : X d × EuclideanSpace ℝ (Fin d) => CylinderFourier.velMonomial β p.2) :=
      (contDiff_velMonomial β _).comp contDiff_snd
    exact hmon.mul (h K 0).contDiff
  · intro α hα j hj
    have hαβ : α + β ∈ multiIndexLeDeg d (L + ∑ i, β i) := by
      rw [mem_multiIndexLeDeg] at hα ⊢
      have hsum : (∑ i, (α + β) i) = (∑ i, α i) + ∑ i, β i := by
        simp [Finset.sum_add_distrib]
      omega
    have hmem := (h K (L + ∑ i, β i)).memLp hαβ hj
    rw [← physMoment_velMoment α β u] at hmem
    exact hmem

end MemPhysSchwartz

/-! ## The competitor's family of a velocity moment -/

/-- **The `β`-shift, absorbed into the physical datum.**

    physCompetitorFamily (v^β·u) α = (−1)^{|β|}·physCompetitorFamily u (α + β) .

Both sides are `ν_d` times a sign times `physCoeff (v^{α+β}·u)`; the identity is
`velMonomial_add` plus `pow_add` on the sign.

Regime: every `d`, `u`, `α`, `β`, `k`, `η`; unconditional. -/
theorem physCompetitorFamily_velMoment (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
    (α β : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    physCompetitorFamily (fun x v => CylinderFourier.velMonomial β v * u x v) α k eta
      = (-1 : ℂ) ^ (∑ i, β i) * physCompetitorFamily u (α + β) k eta := by
  have hfun : (fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial α v * (CylinderFourier.velMonomial β v * u x v))
      = fun (x : X d) (v : EuclideanSpace ℝ (Fin d)) =>
        CylinderFourier.velMonomial (α + β) v * u x v := by
    funext x v
    rw [velMonomial_add, mul_assoc]
  have hmom : physMomentCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) α
      = physMomentCoeff u (α + β) := by
    change physCoeff _ = physCoeff _
    rw [hfun]
  have hmom' : physMomentCoeff (fun x v => CylinderFourier.velMonomial β v * u x v) α k eta
      = physMomentCoeff u (α + β) k eta := by rw [hmom]
  have hsum : (∑ i, (α + β) i) = (∑ i, α i) + ∑ i, β i := by
    simp [Finset.sum_add_distrib]
  have hsq : (-1 : ℂ) ^ (∑ i, β i) * (-1 : ℂ) ^ (∑ i, β i) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [physCompetitorFamily_apply, physCompetitorFamily_apply, hmom', hsum, pow_add]
  calc ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i)
          * physMomentCoeff u (α + β) k eta
      = ((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i)
          * physMomentCoeff u (α + β) k eta
          * ((-1 : ℂ) ^ (∑ i, β i) * (-1 : ℂ) ^ (∑ i, β i)) := by rw [hsq, mul_one]
    _ = (-1 : ℂ) ^ (∑ i, β i) * (((fourierModeNormalization d : ℝ) : ℂ)
          * ((-1 : ℂ) ^ (∑ i, α i) * (-1 : ℂ) ^ (∑ i, β i))
          * physMomentCoeff u (α + β) k eta) := by ring

/-- The `‖·‖` form of `physCompetitorFamily_velMoment`: the sign is unimodular, so every size
statement transfers verbatim. -/
theorem norm_physCompetitorFamily_velMoment (u : X d → EuclideanSpace ℝ (Fin d) → ℂ)
    (α β : Fin d → ℕ) (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖physCompetitorFamily (fun x v => CylinderFourier.velMonomial β v * u x v) α k eta‖
      = ‖physCompetitorFamily u (α + β) k eta‖ := by
  rw [physCompetitorFamily_velMoment, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-! ## The two fields of `MomentData` that are pure regularity -/

/-- **The naming identity at every multi-index**, from the all-order class.

`Limit.isVelocityMomentFamilyOn_physCompetitorFamily` is the truncated statement; at a given `α`
it is applied with `n := |α|` and `L := |α| + d + 2`, so the Cauchy–Schwarz slack it asks for is
`d < 2(d+1)`, which holds in every dimension.

Regime: every `d`, every `u` in the class, every multi-index, every mode. -/
theorem isVelocityMomentFamily_physCompetitorFamily {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : MemPhysSchwartz u) : IsVelocityMomentFamily (physCompetitorFamily u) := by
  intro α k
  have hmem : α ∈ multiIndexLeDeg d (∑ i, α i) := by
    rw [mem_multiIndexLeDeg]
  have hOn := isVelocityMomentFamilyOn_physCompetitorFamily (K := 1)
    (L := (∑ i, α i) + d + 2) (n := ∑ i, α i) (h 1 ((∑ i, α i) + d + 2)) (by omega) (by omega)
  exact hOn α hmem k

/-- **`C^∞` of the competitor's zeroth velocity-frequency fibre**, from the all-order class.

`Limit.contDiff_physMomentCoeff_fibre` gives `C^N` at every `N` (taking `L := N + d + 1`, whose
slack is `d < 2(d+1)`); `contDiff_infty` assembles them.

Regime: every `d`, every `u` in the class, every mode. -/
theorem contDiff_infty_physMomentCoeff_zero_fibre {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : MemPhysSchwartz u) (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun z : X d => physMomentCoeff u 0 k (xToEuclidean z)) := by
  refine _root_.contDiff_infty.mpr fun N => ?_
  have hN : N ≤ N + d + 1 := by omega
  have hslack : d < 2 * ((N + d + 1) - N) := by omega
  have := contDiff_physMomentCoeff_fibre (K := 1) (L := N + d + 1) (N := N) hN hslack
    (h 1 (N + d + 1)) k
  exact_mod_cast this

/-- The same, at the competitor's normalization: the family differs from `physMomentCoeff` by a
constant. -/
theorem contDiff_infty_physCompetitorFamily_fibre {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : MemPhysSchwartz u) (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun z : X d => physCompetitorFamily u 0 k (xToEuclidean z)) := by
  have hfun : (fun z : X d => physCompetitorFamily u 0 k (xToEuclidean z))
      = fun z : X d => (((fourierModeNormalization d : ℝ) : ℂ)
            * (-1 : ℂ) ^ (∑ i, (0 : Fin d → ℕ) i))
          * physMomentCoeff u 0 k (xToEuclidean z) := by
    funext z
    rw [physCompetitorFamily_apply]
  rw [hfun]
  exact contDiff_const.mul (contDiff_infty_physMomentCoeff_zero_fibre h k)

/-- Continuity of every moment fibre of the competitor's family — the measurability side condition
Layer C's Cauchy–Schwarz needs. -/
theorem continuous_physCompetitorFamily_fibre {u : X d → EuclideanSpace ℝ (Fin d) → ℂ}
    (h : MemPhysSchwartz u) (α : Fin d → ℕ) (k : LatticeVec d) :
    Continuous (physCompetitorFamily u α k) := by
  have hcont : Continuous (fun eta : EuclideanSpace ℝ (Fin d) => physMomentCoeff u α k eta) :=
    continuous_physMomentCoeff_fibre (K := 1) (L := (∑ i, α i) + d + 1)
      (by omega) (by omega) (h 1 ((∑ i, α i) + d + 1)) k
  have hfun : (physCompetitorFamily u α k)
      = fun eta : EuclideanSpace ℝ (Fin d) =>
        (((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i))
          * physMomentCoeff u α k eta := by
    funext eta
    rw [physCompetitorFamily_apply]
  rw [hfun]
  exact continuous_const.mul hcont

end

end Limit

end LandauDamping
