import LandauDamping.Physical.ProfileIntegral
import LandauDamping.Limit.EpsilonLimit.JointRegularity.TimeContinuity

/-!
# The competitor's coefficient is jointly continuous in `(t, η)`

The profile equation's right-hand side evaluates the coefficient field at the **moving** points
`(l, t·l)` and `(k − l, η − t·l)`, so continuity in `t` of that right-hand side needs *joint*
continuity of `(t, η) ↦ a(t, k, η)` — exactly the obstruction
`MATH-R8-time-derivative-decay` records on the constructed side, and it is resolved here the same
way it was resolved there:

> a modulus in `t` uniform in `η` plus continuity in `η` at each frozen `t` is joint continuity.

Both halves are now available at a physical competitor:

* the modulus is `Limit.PhysicalCompetitor.exists_lipschitz_physCompetitorFamily`, whose constant
  is bound **before** the frequency — that is what the integral representation bought;
* the continuity in `η` is the landed `Limit.continuous_physMomentCoeff_fibre`.

The elementary two-term estimate that combines them is the landed
`Limit.continuousOn_uncurry_of_lipschitz`, stated there at a general metric second factor
precisely so that it could be reused.

## What is built on top

The three evaluations the right-hand side actually performs, each as a `ContinuousOn` on the open
horizon: the on-line trace `t ↦ a(t, l, t·l)`, the field coefficient built from it, and the
shifted evaluation `t ↦ a(t, m, η − t·l)`.

## Regime

Every `d`, `K`, `L`, `α` with `2 ≤ K`, the class floors `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; the open horizon `(0, T)` in time, all of `ℝ^d` in the velocity frequency,
every lattice mode.  No smallness, no Gevrey, no `ε`.

## Fidelity

Helpers; no source `label:`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox PeriodicSynthesis

open scoped ContDiff ENNReal RealInnerProductSpace

noncomputable section

variable {d : ℕ}

/-! ## Joint continuity -/

/-- **The competitor's coefficient is jointly continuous in time and velocity frequency**, on the
open horizon.

Regime: every `d`, `K`, `L`, `α` with `2 ≤ K`, `5d + 6 ≤ K`, `2d + 4 ≤ L`, `|α| ≤ L` and
`d < 2(L − |α|)`; every horizon `0 ≤ T`, every lattice mode. -/
theorem PhysicalCompetitor.continuousOn_physCompetitorFamily_prod {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (k : LatticeVec d) :
    ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
        physCompetitorFamily (physProfile f0 F q.1) α k q.2)
      (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) := by
  classical
  obtain ⟨Lip, hLip0, hLip⟩ :=
    H.exists_lipschitz_physCompetitorFamily hK hKf hLf hCW hW hT0 hα hslack
  refine continuousOn_uncurry_of_lipschitz (f := fun (σ : ℝ) (xi : EuclideanSpace ℝ (Fin d)) =>
    physCompetitorFamily (physProfile f0 F σ) α k xi) hLip0 ?_ ?_
  · intro t ht t' ht' y
    change ‖physCompetitorFamily (physProfile f0 F t) α k y
        - physCompetitorFamily (physProfile f0 F t') α k y‖ ≤ Lip * |t - t'|
    rcases le_total t' t with hle | hle
    · have hsub : Set.Icc t' t ⊆ Set.Ioo (0 : ℝ) T := fun x hx =>
        ⟨lt_of_lt_of_le ht'.1 hx.1, lt_of_le_of_lt hx.2 ht.2⟩
      have h := hLip t' t (hsub.trans Set.Ioo_subset_Ico_self) hle k y
      rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ t - t')]
      exact h
    · have hsub : Set.Icc t t' ⊆ Set.Ioo (0 : ℝ) T := fun x hx =>
        ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 ht'.2⟩
      have h := hLip t t' (hsub.trans Set.Ioo_subset_Ico_self) hle k y
      rw [norm_sub_rev, abs_of_nonpos (by linarith : t - t' ≤ (0 : ℝ)),
        show -(t - t') = t' - t from by ring]
      exact h
  · intro t ht
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
    have hcont := continuous_physMomentCoeff_fibre (K := K) (L := L) hα hslack
      (H.memPhysHkEll_physProfile htIcc) k
    have hfun : (fun xi : EuclideanSpace ℝ (Fin d) =>
          physCompetitorFamily (physProfile f0 F t) α k xi)
        = fun xi : EuclideanSpace ℝ (Fin d) =>
          (((fourierModeNormalization d : ℝ) : ℂ) * (-1 : ℂ) ^ (∑ i, α i))
            * physMomentCoeff (physProfile f0 F t) α k xi := by
      funext xi
      rw [physCompetitorFamily_apply]
    have hres : Continuous (fun xi : EuclideanSpace ℝ (Fin d) =>
        physCompetitorFamily (physProfile f0 F t) α k xi) := by
      rw [hfun]
      exact continuous_const.mul hcont
    exact hres

/-! ## The three evaluations the equation performs -/

/-- The **on-line trace** `t ↦ a(t, l, t·l)` is continuous on the open horizon. -/
theorem PhysicalCompetitor.continuousOn_bareTrace_time {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) (l : LatticeVec d) :
    ContinuousOn (fun σ : ℝ =>
        bareTrace (physCompetitorFamily (physProfile f0 F σ) 0) σ l) (Set.Ioo (0 : ℝ) T) := by
  have hLd : d < 2 * L := by
    have := hLf
    rw [physClassFloorL] at this
    omega
  have hzero : (∑ i, (0 : Fin d → ℕ) i) = 0 := by simp
  have hprod := H.continuousOn_physCompetitorFamily_prod hK hKf hLf hCW hW hT0
    (α := (0 : Fin d → ℕ)) (by rw [hzero]; exact Nat.zero_le L)
    (by rw [hzero]; simpa using hLd) l
  have hcurve : ContinuousOn (fun σ : ℝ =>
      ((σ, σ • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
        : ℝ × EuclideanSpace ℝ (Fin d))) (Set.Ioo (0 : ℝ) T) :=
    (continuous_id.prodMk (continuous_id.smul continuous_const)).continuousOn
  have hmaps : Set.MapsTo (fun σ : ℝ =>
      ((σ, σ • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
        : ℝ × EuclideanSpace ℝ (Fin d))) (Set.Ioo (0 : ℝ) T)
      (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun σ hσ => ⟨hσ, Set.mem_univ _⟩
  have heq : (fun σ : ℝ => bareTrace (physCompetitorFamily (physProfile f0 F σ) 0) σ l)
      = (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
            physCompetitorFamily (physProfile f0 F q.1) (0 : Fin d → ℕ) l q.2)
        ∘ fun σ : ℝ => ((σ, σ • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
            : ℝ × EuclideanSpace ℝ (Fin d)) := rfl
  rw [heq]
  exact hprod.comp hcurve hmaps

/-- The **field coefficient** is continuous in the time: it is the on-line trace times a
time-free symbol. -/
theorem PhysicalCompetitor.continuousOn_bareFieldCoeff_time {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) (l : LatticeVec d) (j : Fin d) :
    ContinuousOn (fun σ : ℝ =>
        bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j)
      (Set.Ioo (0 : ℝ) T) := by
  have heq : (fun σ : ℝ =>
        bareFieldCoeff W (physCompetitorFamily (physProfile f0 F σ) 0) σ l j)
      = fun σ : ℝ => (-Complex.I * ((l j : ℤ) : ℂ) * W l)
          * bareTrace (physCompetitorFamily (physProfile f0 F σ) 0) σ l := rfl
  rw [heq]
  exact continuousOn_const.mul
    (H.continuousOn_bareTrace_time hK hKf hLf hCW hW hT0 l)

/-- The **shifted evaluation** `t ↦ a(t, m, η − t·l)` is continuous on the open horizon: this is
the one the internal-mode sum performs, and the one that needs the joint statement. -/
theorem PhysicalCompetitor.continuousOn_physCompetitorFamily_shift {W : LatticeVec d → ℂ} {T : ℝ}
    {K L : ℕ} {n0 : ℂ} {f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ}
    {F : ℝ → X d → EuclideanSpace ℝ (Fin d) → ℂ} (H : PhysicalCompetitor W T K L n0 f0 F)
    (hK : 2 ≤ K) (hKf : physClassFloorK d ≤ K) (hLf : physClassFloorL d ≤ L) {C_W : ℝ}
    (hCW : 0 ≤ C_W)
    (hW : ∀ k : LatticeVec d, k ≠ 0 → ‖W k‖ ≤ C_W * latticeNorm k ^ (-(2 : ℝ)))
    (hT0 : 0 ≤ T) {α : Fin d → ℕ} (hα : (∑ i, α i) ≤ L) (hslack : d < 2 * (L - ∑ i, α i))
    (m : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) (l : LatticeVec d) :
    ContinuousOn (fun σ : ℝ => physCompetitorFamily (physProfile f0 F σ) α m
        (eta - σ • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))) (Set.Ioo (0 : ℝ) T) := by
  have hprod := H.continuousOn_physCompetitorFamily_prod hK hKf hLf hCW hW hT0 hα hslack m
  have hcurve : ContinuousOn (fun σ : ℝ =>
      ((σ, eta - σ • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
        : ℝ × EuclideanSpace ℝ (Fin d))) (Set.Ioo (0 : ℝ) T) :=
    (continuous_id.prodMk (continuous_const.sub (continuous_id.smul continuous_const))).continuousOn
  have hmaps : Set.MapsTo (fun σ : ℝ =>
      ((σ, eta - σ • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
        : ℝ × EuclideanSpace ℝ (Fin d))) (Set.Ioo (0 : ℝ) T)
      (Set.Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun σ hσ => ⟨hσ, Set.mem_univ _⟩
  have heq : (fun σ : ℝ => physCompetitorFamily (physProfile f0 F σ) α m
        (eta - σ • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d))))
      = (fun q : ℝ × EuclideanSpace ℝ (Fin d) =>
            physCompetitorFamily (physProfile f0 F q.1) α m q.2)
        ∘ fun σ : ℝ => ((σ, eta - σ • (latticeToEuclidean l : EuclideanSpace ℝ (Fin d)))
            : ℝ × EuclideanSpace ℝ (Fin d)) := rfl
  rw [heq]
  exact hprod.comp hcurve hmaps

end

end Limit

end LandauDamping
