import LandauDamping.Physical.ProfileDeriv

/-!
# The profile's continuity in time, **including the left endpoint**

`Limit.PhysicalCompetitor.hC1` asserts `C¹` regularity on the **half-open** `[0, T)`, exactly as
`cleanLD.tex` does, while `hpde` asserts the equation only on the **open** `(0, T)`.  Every
derivative statement in Layer D therefore lives on the open horizon — but `Limit.UnregClassOn`'s
`htime` field asks for coefficient continuity on the **closed** `[0, T']`, and at `t = 0` a
derivative is not available.

What *is* available at `t = 0` is continuity, and that is all the fundamental theorem of calculus
needs there: `LandauDamping.integral_sub_integral_eq_intervalIntegral` is stated with continuity
on the closed interval and the derivative only on its interior.  This module supplies the missing
continuity, fibrewise in `(z, v)`.

That is the fix `MATH-R10-competitor-htime-endpoints` names, and it is the reason the register
entry says the left endpoint is "routine" while the right endpoint is not available at all:
nothing in the bundle connects `F T` to `F t` for `t < T`, whereas `hC1` reaches `t = 0`.

## Main declarations

* `Limit.PhysicalCompetitor.continuousOn_physProfile_time` — `s ↦ g(s, z, v)` is continuous on
  `[0, T)`, at every `(z, v)`.

## Regime

Every `d`, `K`, `L`, `T`, `z`, `v`.  No estimate is spent; only `hC1`.

## Fidelity

Helper; no source label, hence no `alignment:` row.  Register entry:
`MATH-R10-competitor-htime-endpoints`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ContDiff RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- **The profile is continuous in time on the half-open horizon**, at every phase-space point.

`Limit.physProfile` is `F` composed with the free-transport shear, and the shear moves the
position argument continuously with `s`; `hC1`'s `ContDiffOn` on `[0,T) × 𝕋^d × ℝ^d` restricts
along that curve.  The left endpoint is included, which is the whole point.

Regime: every `d`, `K`, `L`, `T`, `z`, `v`. -/
theorem PhysicalCompetitor.continuousOn_physProfile_time {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (z : X d) (v : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s : ℝ => physProfile f0 F s z v) (Set.Ico (0 : ℝ) T) := by
  classical
  set φ : ℝ → ℝ × X d × EuclideanSpace ℝ (Fin d) :=
    fun s => (s, z + s • euclideanToX v, v) with hφ
  have hφc : Continuous φ := by
    refine continuous_id.prodMk (Continuous.prodMk ?_ continuous_const)
    exact continuous_const.add (continuous_id.smul continuous_const)
  have hmaps : Set.MapsTo φ (Set.Ico (0 : ℝ) T)
      (Set.Ico (0 : ℝ) T ×ˢ (Set.univ : Set (X d × EuclideanSpace ℝ (Fin d)))) := by
    intro s hs
    exact ⟨hs, Set.mem_univ _⟩
  have hcomp : ContinuousOn
      (fun s : ℝ => F (φ s).1 (φ s).2.1 (φ s).2.2) (Set.Ico (0 : ℝ) T) :=
    (H.hC1.continuousOn).comp hφc.continuousOn hmaps
  have hfun : (fun s : ℝ => physProfile f0 F s z v)
      = fun s : ℝ => F (φ s).1 (φ s).2.1 (φ s).2.2 - f0 v := by
    funext s
    rw [physProfile_def, hφ]
  rw [hfun]
  exact hcomp.sub continuousOn_const

end

end Limit

end LandauDamping
