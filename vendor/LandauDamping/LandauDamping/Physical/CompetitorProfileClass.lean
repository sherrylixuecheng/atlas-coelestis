import LandauDamping.Physical.Profile
import LandauDamping.Physical.Shear
import LandauDamping.Physical.CompetitorFieldSummable

/-!
# The competitor's profile is a class member, and its field is `ℓ¹`

Every statement of Layer D is proved at an *arbitrary* member `g` of the physical class
`Limit.MemPhysHkEll K L`, periodic in position, whose field coefficients are `ℓ¹`.  This module
discharges those three hypotheses at the object the equation is actually about — the competitor's
own free-transport profile `Limit.physProfile f⁰ F t` — so that no downstream statement has to
carry them.

* `Limit.PhysicalCompetitor.memPhysHkEll_physProfile` — the profile is in `H^K_L`.  Two landed
  steps: `Limit.PhysicalCompetitor.memPhysHkEll_sub` puts the perturbation `F(t) − f⁰` in the class
  (`f⁰` is Schwartz, hence in every class), and `Limit.memPhysHkEll_shear` transports that through
  the free-transport shear `z ↦ z + t·v`.
* `Limit.PhysicalCompetitor.periodicX2pi_physProfile` — the profile is `2π`-periodic in position.
* `Limit.PhysicalCompetitor.summable_norm_bareFieldCoeff` — **the `hE` hypothesis of
  `Limit.physCompetitorFamily_fieldDot_dtBracket` and of
  `Limit.physCompetitorFamily_fieldDot_gradEquilibrium`, discharged.**  It is
  `Limit.summable_norm_bareFieldCoeff_of_memPhysHkEll` at `N := d + 1`, and the whole content is
  that the class floors pay for that `N`: the envelope costs `2N + 1 ≤ K`, i.e. `2d + 3 ≤ 5d + 6`,
  and the lattice `p`-series costs `d < 2N`, i.e. `d < 2d + 2`.

## Why the floors are spent here rather than at the call site

`Limit.physClassFloorK d = 5d + 6` and `Limit.physClassFloorL d = 2d + 4` are the public
admissibility thresholds (GATE U1-c), and every Layer C/D item is proved at a *bare* numeric
hypothesis and transported.  Stating the `ℓ¹` discharge against the floors once means the
arithmetic `2(d+1) + 1 ≤ 5d + 6` is checked in one place instead of at every consumer.

## Regime

Every `d`, every horizon `T`, every `t ∈ [0, T]`, every shear parameter `s` and component `j`;
class orders at the floors `5d + 6 ≤ K`, `2d + 4 ≤ L`.  The kernel hypothesis is `cleanLD.tex`'s
own `|Ŵ(k)| ≤ C_w|k|^{-2}`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers throughout; no source `label:`.  Blueprint items 19.16 and 19.26/19.28's `hE` slot
(`_formalization/r10_physical_uniqueness.blueprint.md`).
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The profile in the class -/

/-- **The competitor's profile lies in the physical class**, at every horizon time.

`Limit.physProfile f⁰ F t` is the free-transport shear of the perturbation `F(t) − f⁰`, and the
shear preserves `Limit.MemPhysHkEll` (`Limit.memPhysHkEll_shear`, whose periodicity hypothesis is
the competitor's own `hper`).

Regime: every `d`, `K`, `L`, `T`, `t ∈ [0, T]`. -/
theorem PhysicalCompetitor.memPhysHkEll_physProfile {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ}
    {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    MemPhysHkEll K L (physProfile f0 F t) :=
  memPhysHkEll_shear (H.periodic_sub t) (H.memPhysHkEll_sub ht) t

/-- **The competitor's profile is `2π`-periodic in position.**  A restatement of
`Limit.periodicX2pi_physProfile` against the bundle, in the argument order the `ℓ¹` and bracket
statements expect (the velocity variable outermost). -/
theorem PhysicalCompetitor.periodicX2pi_physProfile {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ}
    {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (t : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    PeriodicX2pi fun z : X d => physProfile f0 F t z v :=
  Limit.periodicX2pi_physProfile H.hper f0 t v

/-! ## The `ℓ¹` field bound at the competitor -/

/-- **`hE` at the competitor** — the field coefficients of the competitor's own profile are `ℓ¹`.

This is `Limit.summable_norm_bareFieldCoeff_of_memPhysHkEll` at `N := d + 1`, the class floors
paying for its four numeric side conditions:

| side condition | at the floors |
|---|---|
| `1 ≤ N` | `1 ≤ d + 1` |
| `d < 2N` (the lattice `p`-series) | `d < 2d + 2` |
| `2N + 1 ≤ K` (the position envelope) | `2d + 3 ≤ 5d + 6 ≤ K` |
| `d < 2L` (the velocity Cauchy–Schwarz) | `d < 4d + 8 ≤ 2L` |

Regime: every `d`, `K`, `L` with `5d + 6 ≤ K` and `2d + 4 ≤ L`; every horizon `T`, every
`t ∈ [0, T]`, every shear parameter `s`, every component `j`; `0 ≤ C_W` and the source's own kernel
decay. -/
theorem PhysicalCompetitor.summable_norm_bareFieldCoeff {W : LatticeVec d → ℂ} {T : ℝ} {K L : ℕ}
    {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : physClassFloorK d ≤ K) (hL : physClassFloorL d ≤ L) {C_W : ℝ} (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (s : ℝ) (j : Fin d) :
    Summable fun l : LatticeVec d =>
      ‖bareFieldCoeff W (physCompetitorFamily (physProfile f0 F t) 0) s l j‖ := by
  have hKf : 5 * d + 6 ≤ K := by
    have := hK
    rwa [physClassFloorK] at this
  have hLf : 2 * d + 4 ≤ L := by
    have := hL
    rwa [physClassFloorL] at this
  exact summable_norm_bareFieldCoeff_of_memPhysHkEll (K := K) (L := L) (d + 1)
    (by omega) (by omega) (by omega) (by omega) hCW hW
    (H.periodicX2pi_physProfile t) (H.memPhysHkEll_physProfile ht) s j

end

end Limit

end LandauDamping
