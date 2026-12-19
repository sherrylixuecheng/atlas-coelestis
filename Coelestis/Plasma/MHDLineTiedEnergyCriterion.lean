import Mathlib

/-!
# PL-10 · Exact energy-sign criterion in the scalar line-tied tension sector

For a continuous scalar tension on a finite line, the quadratic
restoring energy is nonnegative on every smooth displacement fixed
at the ends exactly when the tension is pointwise nonnegative. A
negative tension anywhere produces a smooth displacement supported
in a negative-tension interval, with strictly negative energy. This
identifies the full energy sign on this scalar domain. Dynamical
spectral stability and the multidimensional pressure and current
terms remain separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open Set
open scoped ContDiff
/-- Localized line-tied displacements detect every negative interior tension. -/
theorem mhd_line_tied_negative_tension (L : ℝ) (hL : 0 < L) (T : ℝ → ℝ)
    (hT : Continuous T) (x : ℝ) (hx : x ∈ Ioo 0 L) (hNeg : T x < 0) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = 0 ∧ u L = 0 ∧
      (∫ s in (0 : ℝ)..L, T s * deriv u s ^ 2) < 0 := by
  let O : Set ℝ := Ioo 0 L ∩ {s | T s < 0}
  have hO : IsOpen O := isOpen_Ioo.inter (isOpen_lt hT continuous_const)
  obtain ⟨ε, hε, hBall⟩ := Metric.isOpen_iff.mp hO x ⟨hx, hNeg⟩
  let b : ContDiffBump x := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
  let u : ℝ → ℝ := b
  have hu : ContDiff ℝ ∞ u := b.contDiff
  have hs : tsupport u ⊆ O := by
    change tsupport (b : ℝ → ℝ) ⊆ O
    rw [b.tsupport_eq]
    intro t ht
    apply hBall
    exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp ht).trans_lt (by
      change ε / 2 < ε
      linarith))
  have hs0 : 0 ∉ tsupport u := fun h => (lt_irrefl (0 : ℝ)) (hs h).1.1
  have hsL : L ∉ tsupport u := fun h => (lt_irrefl L) (hs h).1.2
  have hu0 : u 0 = 0 := image_eq_zero_of_notMem_tsupport hs0
  have huL : u L = 0 := image_eq_zero_of_notMem_tsupport hsL
  have hCenter : u x = 1 := by
    apply b.one_of_mem_closedBall
    exact Metric.mem_closedBall_self b.rIn_pos.le
  let p := x + ε / 2
  have hp : x < p := by dsimp [p]; linarith
  have hEdge : u p = 0 := by
    apply b.zero_of_le_dist
    change ε / 2 ≤ dist p x
    rw [Real.dist_eq, show p - x = ε / 2 by dsimp [p]; ring, abs_of_pos (by positivity)]
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope u hp hu.continuous.continuousOn
    (hu.differentiable (by simp)).differentiableOn
  have hc' : deriv u c ≠ 0 := by
    rw [hc, hEdge, hCenter, zero_sub]
    exact div_ne_zero (by norm_num) (sub_pos.mpr hp).ne'
  have hcSupport : c ∈ tsupport u := by
    by_contra h
    exact hc' (deriv_of_notMem_tsupport h)
  let E := fun s => T s * deriv u s ^ 2
  have hE : Continuous E := hT.mul ((hu.continuous_deriv (by simp)).pow 2)
  have hEpos (s : ℝ) : 0 ≤ -E s := by
    by_cases hs' : s ∈ tsupport u
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (hs hs').2.le (sq_nonneg _))
    · simp [E, deriv_of_notMem_tsupport hs']
  have hcPos : 0 < -E c :=
    neg_pos.mpr (mul_neg_of_neg_of_pos (hs hcSupport).2 (sq_pos_of_ne_zero hc'))
  have hInt : 0 < ∫ s in (0 : ℝ)..L, -E s :=
    intervalIntegral.integral_pos hL hE.neg.continuousOn (fun s _ => hEpos s)
      ⟨c, ⟨(hs hcSupport).1.1.le, (hs hcSupport).1.2.le⟩, hcPos⟩
  rw [intervalIntegral.integral_neg] at hInt
  exact ⟨u, hu, hu0, huL, neg_pos.mp hInt⟩

/-- Nonnegative quadratic energy on the entire scalar line-tied domain
is equivalent to nonnegative tension. -/
theorem mhd_line_tied_energy_iff_tension (L : ℝ) (hL : 0 < L)
    (T : ℝ → ℝ) (hT : Continuous T) :
    (∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → u 0 = 0 → u L = 0 →
      0 ≤ ∫ s in (0 : ℝ)..L, T s * deriv u s ^ 2) ↔
      ∀ s ∈ Icc 0 L, 0 ≤ T s := by
  constructor
  · intro h
    have hIn : Ioo (0 : ℝ) L ⊆ {s | 0 ≤ T s} := by
      intro x hx
      change 0 ≤ T x
      by_contra! hNeg
      obtain ⟨u, hu, hu0, huL, hEnergy⟩ :=
        mhd_line_tied_negative_tension L hL T hT x hx hNeg
      exact (not_lt_of_ge (h u hu hu0 huL)) hEnergy
    have hAll := closure_minimal hIn (isClosed_le continuous_const hT)
    rw [closure_Ioo hL.ne] at hAll
    exact fun s hs => hAll hs
  · intro h u _ _ _
    exact intervalIntegral.integral_nonneg hL.le fun s hs => mul_nonneg (h s hs) (sq_nonneg _)

end Coelestis.Plasma
