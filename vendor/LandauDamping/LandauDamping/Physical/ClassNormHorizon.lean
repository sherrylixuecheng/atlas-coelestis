import LandauDamping.Physical.CompetitorProfileClass

/-!
# The competitor's class norm is bounded uniformly on the horizon

`Limit.PhysicalCompetitor.hcont` says `t ↦ ‖F(t)‖_{H^K_L}` is continuous on the **compact**
`[0, T]`, and that is the only reason the source states it.  This module spends it, once, in the
form Layer D needs: a single constant `M`, bound **before** `t`, dominating the class norm of the
competitor's free-transport profile at every horizon time.

That constant is what makes the FTC–Fubini route work (`MATH-R10-time-derivative-route`): the
`L¹` bounds of `Physical/ClassL1Bounds.lean` are all of the form
`∫‖·‖ ≤ C·physHkEllNorm K L u` with `C` independent of `u`, so a uniform bound on
`physHkEllNorm K L (physProfile f⁰ F t)` is exactly a uniform-in-`t` `L¹` bound on everything the
profile equation's right-hand side is built from.

## The three steps

1. `Limit.physHkEllNorm_sub_schwartz_le` (landed, `Physical/EquilibriumClass.lean`) — the
   triangle inequality for the class norm against a Schwartz equilibrium.  Needed because the
   competitor's `hcont` is asserted on `F(t)` (the source's spelling) while the analysis works
   with the perturbation `F(t) − f⁰`.
2. `Limit.exists_physHkEllNorm_shear_bound` (landed) — the free-transport shear costs a factor
   `(1 + T)^K`, uniform on the horizon.
3. `IsCompact.exists_bound_of_continuousOn` — `hcont` on the compact `[0, T]`.

## Regime

Every `d`, `K`, `L`, every horizon `0 ≤ T`.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers; no source `label:`.  **The source's continuity-in-`t` hypothesis is spent here** — the
same place blueprint item 19.23 spends it for `hbound`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## The horizon-uniform bound -/

/-- **The competitor's class norm, bounded uniformly on `[0, T]`.**

This is where `Limit.PhysicalCompetitor.hcont` is spent: `t ↦ ‖F(t)‖_{H^K_L}` is continuous on the
compact `[0, T]`, hence bounded there, and the perturbation and the shear each cost only a fixed
factor.  The constant is bound **before** `t` (`AGENTS.md`: constants uniform-by-type).

Regime: every `d`, `K`, `L`, every horizon `0 ≤ T`. -/
theorem PhysicalCompetitor.exists_bound_physHkEllNorm_physProfile {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hT0 : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Set.Icc (0 : ℝ) T,
      physHkEllNorm K L (physProfile f0 F t) ≤ M := by
  classical
  -- the shear's uniform cost
  obtain ⟨Cs, hCs0, hCs⟩ := exists_physHkEllNorm_shear_bound (d := d) (K := K) (L := L) hT0
  -- the competitor's own norm, bounded on the compact horizon
  obtain ⟨CF, hCF⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn H.hcont
  have hCF0 : ∀ t ∈ Set.Icc (0 : ℝ) T, physHkEllNorm K L (F t) ≤ CF := by
    intro t ht
    have h := hCF t ht
    exact le_trans (le_abs_self _) (by rwa [Real.norm_eq_abs] at h)
  -- the equilibrium's own norm
  set Cf0 : ℝ := physHkEllNorm K L (fun _ : X d => fun v : EuclideanSpace ℝ (Fin d) => f0 v)
    with hCf0def
  have hCf00 : 0 ≤ Cf0 := physHkEllNorm_nonneg _ _ _
  have hCFnn : 0 ≤ CF := by
    rcases Set.nonempty_Icc.mpr hT0 with ⟨t, ht⟩
    exact le_trans (physHkEllNorm_nonneg K L (F t)) (hCF0 t ht)
  refine ⟨Cs * (CF + Cf0), by positivity, ?_⟩
  intro t ht
  have hsub : MemPhysHkEll K L (fun x v => F t x v - f0 v) := H.memPhysHkEll_sub ht
  have hsubper : ∀ v : EuclideanSpace ℝ (Fin d),
      PeriodicX2pi fun x : X d => F t x v - f0 v := H.periodic_sub t
  -- the shear
  have hshear : physHkEllNorm K L (physProfile f0 F t)
      ≤ Cs * physHkEllNorm K L (fun x v => F t x v - f0 v) :=
    hCs (fun x v => F t x v - f0 v) hsubper hsub t ht
  -- the perturbation
  have hpert : physHkEllNorm K L (fun x v => F t x v - f0 v) ≤ CF + Cf0 := by
    have htri := physHkEllNorm_sub_schwartz_le (K := K) (L := L) (H.hclass t ht) f0
    have hFle := hCF0 t ht
    linarith [htri, hFle]
  calc physHkEllNorm K L (physProfile f0 F t)
      ≤ Cs * physHkEllNorm K L (fun x v => F t x v - f0 v) := hshear
    _ ≤ Cs * (CF + Cf0) := mul_le_mul_of_nonneg_left hpert hCs0

end

end Limit

end LandauDamping
