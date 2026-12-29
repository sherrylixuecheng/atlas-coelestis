import LiebThirring.Analysis.MaximumPrinciple
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Allen–Cahn comparison on a bounded open spatial domain (MK-14)

The spatial domain is a bounded open subset of a finite-dimensional real
inner-product space. The functions are continuous on the closed cylinder
and differentiable in time and twice continuously differentiable in space
at the interior spatial points where the PDE inequalities are imposed.
At a positive maximum of the exponentially weighted difference, a
backward time direction handles the final time, and the spatial Laplacian
has nonpositive sign by the local maximum principle. The cubic reaction
has a global one-sided slope bound, so ordered initial and lateral data
give ordered classical Allen–Cahn sub- and supersolutions. The domain may
have an irregular boundary. Moving domains, weak solutions, construction
of trapping barriers and the sharp-interface limit are outside this module.

Catalogue parent: MK-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Set InnerProductSpace
open scoped Topology Laplacian

namespace Coelestis.Microstructure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The parabolic maximum principle for a signed difference under a one-sided
reaction bound, up to and including the final time. -/
theorem allenCahn_bounded_domain_difference_comparison (f : ℝ × E → ℝ)
    (Ω : Set E) (T D L : ℝ) (hOpen : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    (hD : 0 ≤ D) (hCont : ContinuousOn f (Icc (0 : ℝ) T ×ˢ closure Ω))
    (hTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ f (s, x)) t)
    (hSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ f (t, y)) x)
    (hInitial : ∀ x ∈ closure Ω, f (0, x) ≤ 0)
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ frontier Ω, f (t, x) ≤ 0)
    (hPDE : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, 0 < f (t, x) →
      deriv (fun s ↦ f (s, x)) t ≤ D * (Δ (fun y ↦ f (t, y))) x + L * f (t, x)) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closure Ω, f (t, x) ≤ 0 := by
  intro t₀ ht₀ x₀ hx₀
  by_contra! hPos
  let S := Icc (0 : ℝ) T ×ˢ closure Ω
  let g := fun p : ℝ × E ↦ Real.exp (-(L + 1) * p.1) * f p
  have hC : ContinuousOn g S :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn).mul hCont
  have hPoint : (t₀, x₀) ∈ S := ⟨ht₀, hx₀⟩
  obtain ⟨⟨t, x⟩, htx, hMax⟩ := (isCompact_Icc.prod hBound.isCompact_closure).exists_isMaxOn
    ⟨(t₀, x₀), hPoint⟩ hC
  have hPosMax : 0 < g (t, x) := (mul_pos (Real.exp_pos _) hPos).trans_le (hMax hPoint)
  have hFPos : 0 < f (t, x) := pos_of_mul_pos_right hPosMax (Real.exp_pos _).le
  have ht : t ∈ Ioc (0 : ℝ) T := by
    refine ⟨lt_of_le_of_ne htx.1.1 ?_, htx.1.2⟩
    intro he
    exact (hInitial x htx.2).not_gt (by simpa only [← he] using hFPos)
  have hx : x ∈ Ω := by
    by_contra hOutside
    have hFrontier : x ∈ frontier Ω :=
      ⟨htx.2, by rwa [hOpen.interior_eq]⟩
    exact (hBoundary t htx.1 x hFrontier).not_gt hFPos
  have hTimeMax : IsMaxOn (fun s ↦ g (s, x)) (Icc 0 T) t :=
    fun s hs ↦ hMax (show (s, x) ∈ S from ⟨hs, htx.2⟩)
  have hCone : -t ∈ posTangentConeAt (Icc (0 : ℝ) T) t := by
    apply mem_posTangentConeAt_of_segment_subset
    rw [add_neg_cancel, segment_eq_uIcc, uIcc_comm, uIcc_of_le ht.1.le]
    exact Icc_subset_Icc_right ht.2
  have hExpDeriv : HasDerivAt (fun s : ℝ ↦ Real.exp (-(L + 1) * s))
      (Real.exp (-(L + 1) * t) * (-(L + 1))) t := by
    simpa using (((hasDerivAt_id' t).const_mul (-(L + 1))).exp)
  have hBack := hTimeMax.isLocalMaxOn.hasFDerivWithinAt_nonpos
    (hExpDeriv.mul (hTime t ht x hx).hasDerivAt).hasFDerivAt.hasFDerivWithinAt hCone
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
  have hSpatialMaxOn : IsMaxOn (fun y ↦ f (t, y)) Ω x := by
    intro y hy
    have hAtY := hMax (show (t, y) ∈ S from ⟨htx.1, subset_closure hy⟩)
    exact le_of_mul_le_mul_left hAtY (Real.exp_pos _)
  have hLap := LiebThirring.laplacian_nonpos_at_local_max (hSpace t ht x hx)
    (hSpatialMaxOn.isLocalMaxOn.isLocalMax (hOpen.mem_nhds hx))
  linarith only [hLower, hFPos, hPDE t ht x hx hFPos, mul_nonpos_of_nonneg_of_nonpos hD hLap]

/-- Ordered parabolic data propagate for classical cubic Allen–Cahn
subsolutions and supersolutions on an arbitrary bounded open domain. -/
theorem allenCahn_bounded_domain_cubic_comparison (u v : ℝ × E → ℝ)
    (Ω : Set E) (T D c : ℝ) (hOpen : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    (hD : 0 ≤ D) (hc : 0 ≤ c)
    (hu : ContinuousOn u (Icc (0 : ℝ) T ×ˢ closure Ω))
    (hv : ContinuousOn v (Icc (0 : ℝ) T ×ˢ closure Ω))
    (huTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hvTime : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (huSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ u (t, y)) x)
    (hvSpace : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, ContDiffAt ℝ 2 (fun y ↦ v (t, y)) x)
    (hInitial : ∀ x ∈ closure Ω, u (0, x) ≤ v (0, x))
    (hBoundary : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ frontier Ω, u (t, x) ≤ v (t, x))
    (hSub : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω, deriv (fun s ↦ u (s, x)) t ≤
      D * (Δ (fun y ↦ u (t, y))) x + c * (u (t, x) - u (t, x) ^ 3))
    (hSuper : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ Ω,
      D * (Δ (fun y ↦ v (t, y))) x + c * (v (t, x) - v (t, x) ^ 3) ≤
        deriv (fun s ↦ v (s, x)) t) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closure Ω, u (t, x) ≤ v (t, x) := by
  have hCompare := allenCahn_bounded_domain_difference_comparison (fun p ↦ u p - v p)
    Ω T D c hOpen hBound hD (hu.sub hv)
    (fun t ht x hx ↦ (huTime t ht x hx).sub (hvTime t ht x hx))
    (fun t ht x hx ↦ (huSpace t ht x hx).sub (hvSpace t ht x hx))
    (fun x hx ↦ sub_nonpos.mpr (hInitial x hx))
    (fun t ht x hx ↦ sub_nonpos.mpr (hBoundary t ht x hx)) (by
      intro t ht x hx hPos
      change deriv (fun s ↦ u (s, x) - v (s, x)) t ≤
        D * (Δ ((fun y ↦ u (t, y)) - (fun y ↦ v (t, y)))) x + c * (u (t, x) - v (t, x))
      rw [deriv_fun_sub (huTime t ht x hx) (hvTime t ht x hx),
        (huSpace t ht x hx).laplacian_sub (hvSpace t ht x hx)]
      have hCubeMono : Monotone (fun a : ℝ ↦ a ^ 3) :=
        (Odd.strictMono_pow (by decide : Odd 3)).monotone
      have hCube := sub_nonneg.mpr (hCubeMono (sub_pos.mp hPos).le)
      linarith only [hSub t ht x hx, hSuper t ht x hx, mul_nonneg hc hCube])
  exact fun t ht x hx ↦ sub_nonpos.mp (hCompare t ht x hx)

end Coelestis.Microstructure
