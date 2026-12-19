import LandauDamping.Physical.CoeffJointContinuity

/-!
# The `htime` field: coefficient continuity on a **closed** horizon `[0, T']`

`Limit.UnregClassOn.htime` asks for `ContinuousOn (fun t => U.a t α k η) (Set.Icc 0 T)` — the
closed horizon, **both** endpoints.  A physical competitor supplies that on `[0, T']` for every
`T' < T`, and not at `T` itself; the register entry `MATH-R10-competitor-htime-endpoints` records
why, and that is why blueprint item 19.32 returns its class at a horizon strictly inside the
competitor's own.

* On the interior the Lipschitz bound `Limit.PhysicalCompetitor.exists_lipschitz_physCompetitorFamily`
  is far more than continuity, and it is free — it falls out of the integral representation.
* **At `t = 0`** the bound is now available too, because that representation has been generalized
  to the left endpoint: `LandauDamping.integral_sub_integral_eq_intervalIntegral` asks for
  continuity on the closed interval and the derivative only on its interior, and
  `Limit.PhysicalCompetitor.continuousOn_physProfile_time` supplies the former from `hC1`, which
  `cleanLD.tex` asserts on the half-open `[0, T)`.
* **At `t = T`** it is not available and no strengthening of the analysis can make it so: `hC1`
  stops short of `T` and nothing in the bundle connects `F T` to `F t` for `t < T`.  Concluding
  on `[0, T']` for every `T' < T` — hence on `[0, T)` — is exactly what the source states, so the
  public uniqueness clause loses nothing.

## Main declarations

* `Limit.PhysicalCompetitor.continuousOn_physCompetitorFamily_time` — the `htime` field, on
  `[0, T']` for every `T' < T`.

## Regime

Every `d`, `K`, `L`, `α` with `2 ≤ K`, `physClassFloorK d ≤ K`, `physClassFloorL d ≤ L`,
`|α| ≤ L` and `d < 2(L − |α|)`; every `T' < T`; every mode and frequency.

## Fidelity

Helper; no source label, hence no `alignment:` row.  Register entry:
`MATH-R10-competitor-htime-endpoints`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-- **The `htime` field.**  The competitor's coefficient is Lipschitz — in particular continuous —
on every closed horizon `[0, T']` strictly inside `[0, T)`, **including the left endpoint**.

Regime: every `d`, `K`, `L`, `α` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every `T' < T`. -/
theorem PhysicalCompetitor.continuousOn_physCompetitorFamily_time {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {T' : ℝ} (hT' : T' < T)
    {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun t : ℝ => physCompetitorFamily (physProfile f0 F t) α k eta)
      (Set.Icc (0 : ℝ) T') := by
  classical
  obtain ⟨Lip, hLip0, hLip⟩ :=
    H.exists_lipschitz_physCompetitorFamily hK hKf hLf hCW hW hT0 hα hslack
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal Lip) ?_).continuousOn
  intro t ht t' ht'
  have hcast : ((Real.toNNReal Lip : ℝ≥0) : ℝ) = Lip := Real.coe_toNNReal Lip hLip0
  rw [hcast, Real.dist_eq, dist_eq_norm]
  rcases le_total t' t with hle | hle
  · have hsub : Set.Icc t' t ⊆ Set.Ico (0 : ℝ) T := fun x hx =>
      ⟨le_trans ht'.1 hx.1, lt_of_le_of_lt (le_trans hx.2 ht.2) hT'⟩
    have h := hLip t' t hsub hle k eta
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - t')]
    exact h
  · have hsub : Set.Icc t t' ⊆ Set.Ico (0 : ℝ) T := fun x hx =>
      ⟨le_trans ht.1 hx.1, lt_of_le_of_lt (le_trans hx.2 ht'.2) hT'⟩
    have h := hLip t t' hsub hle k eta
    rw [norm_sub_rev, abs_of_nonpos (by linarith : t - t' ≤ (0 : ℝ)),
      show -(t - t') = t' - t from by ring]
    exact h

end

end Limit

end LandauDamping
