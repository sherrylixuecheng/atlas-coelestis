import Coelestis.Plasma.VlasovPhaseSpaceConservation

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Time localization inside a classical Vlasov horizon (PL-16)

A smooth time cutoff extends states from the open classical horizon to all times while
preserving the state and first derivatives on a compact subinterval. Multiplication by
this cutoff preserves periodicity in position.

Catalogue id: PL-16. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Filter
open scoped Topology

/-- Extend a state on an interior time window by a smooth time cutoff, preserving it
locally at every point of that window and preserving position periodicity. -/
theorem landauTime_localize {d : ℕ} {s t a b : ℝ}
    (hsa : s < a) (hab : a ≤ b) (hbt : b < t)
    (u : ℝ → VlasovPhaseSpace d → ℝ)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u)
      (Set.Ioo s t ×ˢ (Set.univ : Set (VlasovPhaseSpace d))))
    (hPer : ∀ r x v i, u r (x + Pi.single i 1, v) = u r (x, v)) :
    ∃ U : ℝ → VlasovPhaseSpace d → ℝ,
      ContDiff ℝ 1 (Function.uncurry U) ∧
      (∀ r ∈ Set.Icc a b, ∀ z, Function.uncurry U =ᶠ[𝓝 (r, z)] Function.uncurry u) ∧
      ∀ r x v i, U r (x + Pi.single i 1, v) = U r (x, v) := by
  let c := (a + b) / 2
  let δ := min (a - s) (t - b) / 3
  have hδ : 0 < δ := by
    dsimp only [δ]
    exact div_pos (lt_min (sub_pos.mpr hsa) (sub_pos.mpr hbt)) (by norm_num)
  have hδa : 2 * δ < a - s := by
    have h := min_le_left (a - s) (t - b)
    dsimp [δ]
    linarith
  have hδb : 2 * δ < t - b := by
    have h := min_le_right (a - s) (t - b)
    dsimp [δ]
    linarith
  let bump : ContDiffBump c :=
    ⟨(b - a) / 2 + δ, (b - a) / 2 + 2 * δ, by linarith, by linarith⟩
  have hInside (r : ℝ) (hr : r ∈ Metric.closedBall c bump.rOut) : r ∈ Set.Ioo s t := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hr
    dsimp only [bump, c] at hr
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hSmall (r : ℝ) (hr : r ∈ Set.Icc a b) : r ∈ Metric.ball c bump.rIn := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [bump, c]
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  let U (r : ℝ) (z : VlasovPhaseSpace d) := bump r * u r z
  refine ⟨U, ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p.1 ∈ Set.Ioo s t
    · have hOpen : IsOpen (Set.Ioo s t ×ˢ (Set.univ : Set (VlasovPhaseSpace d))) :=
        isOpen_Ioo.prod isOpen_univ
      have hU := (hu p ⟨hp, Set.mem_univ _⟩).contDiffAt (hOpen.mem_nhds ⟨hp, Set.mem_univ _⟩)
      exact (bump.contDiffAt.comp p contDiff_fst.contDiffAt).mul hU
    · have hp' : p.1 ∉ Metric.closedBall c bump.rOut := fun hp' => hp (hInside p.1 hp')
      have hNear : {q : ℝ × VlasovPhaseSpace d | q.1 ∈ (Metric.closedBall c bump.rOut)ᶜ}
          ∈ 𝓝 p := (Metric.isClosed_closedBall.isOpen_compl.preimage continuous_fst).mem_nhds hp'
      have hZero : Function.uncurry U =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
        filter_upwards [hNear] with q hq
        have hq' : bump.rOut ≤ dist q.1 c :=
          (not_le.mp (show ¬ dist q.1 c ≤ bump.rOut from hq)).le
        simp [Function.uncurry, U, bump.zero_of_le_dist hq']
      exact contDiff_const.contDiffAt.congr_of_eventuallyEq hZero
  · intro r hr z
    have hNear : {q : ℝ × VlasovPhaseSpace d | q.1 ∈ Metric.ball c bump.rIn}
        ∈ 𝓝 (r, z) := (Metric.isOpen_ball.preimage continuous_fst).mem_nhds (hSmall r hr)
    filter_upwards [hNear] with q hq
    simp [Function.uncurry, U, bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hq)]
  · intro r x v i
    simp only [U, hPer]

end Coelestis.Plasma
