import LiebThirring.Analysis.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# MK-14 · Classical Allen–Cahn comparison on moving domains

A compact track carries the closed space-time domain, and its open PDE region
stays in the track within the time slab. A positive weighted maximum must lie
in this open region. Openness provides a fixed-position backward time
variation as well as an open spatial slice. The Laplacian is nonpositive and
the spatial drift vanishes at the maximum. This proves comparison through the
final time. A continuous level-set function with bounded tube slices gives the
geometry for comparison of cubic Allen–Cahn sub- and supersolutions around a
moving interface. The coordinate and the classical differential inequalities
are supplied. The result covers the comparison step for such data.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nonpositive parabolic data propagate under a one-sided reaction bound on a compact
moving space-time track. The PDE region is open in space-time before time clipping. -/
theorem allenCahn_moving_domain_difference_comparison (f : ℝ × E → ℝ)
    (K U : Set (ℝ × E)) (D : ℝ × E → ℝ) (b : ℝ × E → E) (T L : ℝ)
    (hCompact : IsCompact K) (hOpen : IsOpen U)
    (hSlab : ∀ p ∈ K, p.1 ∈ Icc (0 : ℝ) T)
    (hTrack : ∀ p ∈ U, p.1 ∈ Icc (0 : ℝ) T → p ∈ K)
    (hD : ∀ p ∈ U, 0 ≤ D p) (hCont : ContinuousOn f K)
    (hTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (t, x) ∈ U →
      DifferentiableAt ℝ (fun s ↦ f (s, x)) t)
    (hSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (t, x) ∈ U →
      ContDiffAt ℝ 2 (fun y ↦ f (t, y)) x)
    (hInitial : ∀ x, (0, x) ∈ K → f (0, x) ≤ 0)
    (hBoundary : ∀ p ∈ K, p ∉ U → f p ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, (t, x) ∈ U → 0 < f (t, x) →
      deriv (fun s ↦ f (s, x)) t ≤ D (t, x) * (Δ (fun y ↦ f (t, y))) x +
        fderiv ℝ (fun y ↦ f (t, y)) x (b (t, x)) + L * f (t, x)) :
    ∀ p ∈ K, f p ≤ 0 := by
  intro p hp
  by_contra! hPos
  let g := fun q : ℝ × E ↦ Real.exp (-(L + 1) * q.1) * f q
  have hWeightedCont : ContinuousOn g K :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul hCont
  obtain ⟨⟨t, x⟩, htx, hMax⟩ := hCompact.exists_isMaxOn ⟨p, hp⟩ hWeightedCont
  have hPosMax : 0 < g (t, x) := (mul_pos (Real.exp_pos _) hPos).trans_le (hMax hp)
  have hFPos : 0 < f (t, x) := pos_of_mul_pos_right hPosMax (Real.exp_pos _).le
  have hSlabAt := hSlab (t, x) htx
  have ht : t ∈ Ioc (0 : ℝ) T := by
    refine ⟨lt_of_le_of_ne hSlabAt.1 ?_, hSlabAt.2⟩
    intro he
    subst t
    exact (hInitial x htx).not_gt hFPos
  have hInterior : (t, x) ∈ U := by
    by_contra hOutside
    exact (hBoundary (t, x) htx hOutside).not_gt hFPos
  have hTimeOpen : IsOpen {s : ℝ | (s, x) ∈ U} :=
    hOpen.preimage (continuous_id.prodMk continuous_const)
  have hTimeNear : ∀ᶠ s : ℝ in 𝓝 t, (s, x) ∈ U := hTimeOpen.mem_nhds hInterior
  have hTimeMax : IsLocalMaxOn (fun s ↦ g (s, x)) (Icc 0 T) t := by
    change ∀ᶠ s in 𝓝[Icc 0 T] t, g (s, x) ≤ g (t, x)
    filter_upwards [hTimeNear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hs hst
    exact hMax (hTrack (s, x) hs hst)
  have hCone : -t ∈ posTangentConeAt (Icc (0 : ℝ) T) t := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel, segment_eq_uIcc, uIcc_comm, uIcc_of_le ht.1.le]
    exact Icc_subset_Icc_right ht.2
  have hExpDeriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-(L + 1) * s))
      (Real.exp (-(L + 1) * t) * (-(L + 1))) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-(L + 1))).exp)
  have hBack := hTimeMax.hasFDerivWithinAt_nonpos
    (hExpDeriv.mul (hTime t ht x hInterior).hasDerivAt).hasFDerivAt.hasFDerivWithinAt hCone
  change (-t) * (Real.exp (-(L + 1) * t) * (-(L + 1)) * f (t, x) +
    Real.exp (-(L + 1) * t) * deriv (fun s ↦ f (s, x)) t) ≤ 0 at hBack
  have hWeighted := nonneg_of_mul_nonpos_right hBack (neg_neg_of_pos ht.1)
  have hFactor :
      Real.exp (-(L + 1) * t) * (-(L + 1)) * f (t, x) +
        Real.exp (-(L + 1) * t) * deriv (fun s ↦ f (s, x)) t =
      Real.exp (-(L + 1) * t) * (deriv (fun s ↦ f (s, x)) t - (L + 1) * f (t, x)) := by
    ring
  rw [hFactor] at hWeighted
  have hLower := nonneg_of_mul_nonneg_right hWeighted (Real.exp_pos _)
  have hSpaceOpen : IsOpen {y : E | (t, y) ∈ U} :=
    hOpen.preimage (continuous_const.prodMk continuous_id)
  have hSpatialMaxOn : IsMaxOn (fun y ↦ f (t, y)) {y : E | (t, y) ∈ U} x := by
    intro y hy
    have hAtY := hMax (hTrack (t, y) hy hSlabAt)
    exact le_of_mul_le_mul_left hAtY (Real.exp_pos _)
  have hSpatialMax := hSpatialMaxOn.isLocalMaxOn.isLocalMax (hSpaceOpen.mem_nhds hInterior)
  have hLap := LiebThirring.laplacian_nonpos_at_local_max (hSpace t ht x hInterior) hSpatialMax
  have hIneq := hPDE t ht x hInterior hFPos
  rw [hSpatialMax.fderiv_eq_zero, zero_apply, add_zero] at hIneq
  linarith only [hLower, hFPos, hIneq, mul_nonpos_of_nonneg_of_nonpos (hD (t, x) hInterior) hLap]

/-- Classical cubic Allen–Cahn sub- and supersolutions remain ordered in a bounded
moving level-set tube, with data ordered on the initial tube and its lateral levels. -/
theorem allenCahn_moving_tube_cubic_comparison (φ u v : ℝ × E → ℝ) (T r R D c : ℝ)
    (hφ : Continuous φ)
    (hBound : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (t, x)| ≤ r → ‖x‖ ≤ R)
    (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hu : ContinuousOn u {p | p.1 ∈ Icc (0 : ℝ) T ∧ |φ p| ≤ r})
    (hv : ContinuousOn v {p | p.1 ∈ Icc (0 : ℝ) T ∧ |φ p| ≤ r})
    (huTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hvTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (huSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x)
    (hvSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      ContDiffAt ℝ 2 (fun y ↦ v (t, y)) x)
    (hInitial : ∀ x, |φ (0, x)| ≤ r → u (0, x) ≤ v (0, x))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (t, x)| = r → u (t, x) ≤ v (t, x))
    (hSub : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      deriv (fun s ↦ u (s, x)) t ≤ D * (Δ (fun y ↦ u (t, y))) x +
        c * (u (t, x) - u (t, x) ^ 3))
    (hSuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x, |φ (t, x)| < r →
      D * (Δ (fun y ↦ v (t, y))) x + c * (v (t, x) - v (t, x) ^ 3) ≤
        deriv (fun s ↦ v (s, x)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |φ (t, x)| ≤ r → u (t, x) ≤ v (t, x) := by
  let K := {p : ℝ × E | p.1 ∈ Icc (0 : ℝ) T ∧ |φ p| ≤ r}
  let U := {p : ℝ × E | |φ p| < r}
  have hOpen : IsOpen U := isOpen_lt hφ.abs continuous_const
  have hClosed : IsClosed K :=
    (isClosed_Icc.preimage continuous_fst).inter (isClosed_le hφ.abs continuous_const)
  have hCompact : IsCompact K :=
    (isCompact_Icc.prod (isCompact_closedBall (0 : E) R)).of_isClosed_subset hClosed (by
      intro p hp
      exact ⟨hp.1, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hBound p.1 hp.1 p.2 hp.2⟩)
  have hCompare := allenCahn_moving_domain_difference_comparison (fun p ↦ u p - v p)
    K U (fun _ ↦ D) (fun _ ↦ 0) T c hCompact hOpen (fun _ hp ↦ hp.1)
    (fun _ hp ht ↦ ⟨ht, hp.le⟩) (fun _ _ ↦ hD) (hu.sub hv)
    (fun t ht x hx ↦ (huTime t ht x hx).sub (hvTime t ht x hx))
    (fun t ht x hx ↦ (huSpace t ht x hx).sub (hvSpace t ht x hx))
    (fun x hx ↦ sub_nonpos.mpr (hInitial x hx.2))
    (fun p hp hOutside ↦ sub_nonpos.mpr (hBoundary p.1 hp.1 p.2
      (le_antisymm hp.2 (le_of_not_gt hOutside)))) (by
      intro t ht x hx hPos
      change deriv (fun s ↦ u (s, x) - v (s, x)) t ≤
        D * (Δ ((fun y ↦ u (t, y)) - (fun y ↦ v (t, y)))) x +
          fderiv ℝ (fun y ↦ u (t, y) - v (t, y)) x 0 + c * (u (t, x) - v (t, x))
      rw [deriv_fun_sub (huTime t ht x hx) (hvTime t ht x hx),
        (huSpace t ht x hx).laplacian_sub (hvSpace t ht x hx), map_zero, add_zero]
      have hCubeMono : Monotone (fun a : ℝ ↦ a ^ 3) :=
        (Odd.strictMono_pow (by decide : Odd 3)).monotone
      have hCube := sub_nonneg.mpr (hCubeMono (sub_pos.mp hPos).le)
      linarith only [hSub t ht x hx, hSuper t ht x hx, mul_nonneg hc hCube])
  exact fun t ht x hx ↦ sub_nonpos.mp (hCompare (t, x) ⟨ht, hx⟩)

end Coelestis.Microstructure
