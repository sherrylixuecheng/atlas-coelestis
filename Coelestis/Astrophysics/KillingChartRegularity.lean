import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# The C¹ hypothesis of the Killing-orbit chart cannot be dropped (AC-36)

AC-36.1 obtains a local chart on the translation section only if the section map is C¹ at the base
point. The worldline `c(t) = t + 2 t² sin (1/t)`, `c(0) = 0`, along the time axis of flat space is
differentiable everywhere with `c'(0) = 1`, and `c' = -1` at the points `1/(2πk)`. It is injective
on no neighbourhood of `0`. Every section map with `F(t, x₀) = γ(c t)` near `t = 0` therefore fails
to be a local homeomorphism there; in AC-36.1 the conclusion `F(t, 0) = c t` has this form.

Setting: one real variable, then an arbitrary topological target. The flat Killing data are given
in the accompanying note, not here.
Proof sketch: a continuous injective function on an interval is strictly monotone, which is
incompatible with derivatives `1` and `-1` in the interval.
Catalogue id: AC-36. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

open Set Filter Topology

namespace Coelestis.Astrophysics

/-- Differentiable clock with derivative one at zero that is not monotone near zero. -/
noncomputable def oscillatingClock (t : ℝ) : ℝ := t + 2 * t ^ 2 * Real.sin t⁻¹

/-- The clock has unit derivative at zero. -/
theorem oscillatingClock_hasDerivAt_zero : HasDerivAt oscillatingClock 1 0 := by
  have hCorrection : HasDerivAt (fun t : ℝ => 2 * t ^ 2 * Real.sin t⁻¹) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hBound : ∀ t : ℝ, ‖slope (fun t : ℝ => 2 * t ^ 2 * Real.sin t⁻¹) 0 t‖ ≤ 2 * |t| := by
      intro t
      rw [slope_def_field, Real.norm_eq_abs]
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · have hEq : (2 * t ^ 2 * Real.sin t⁻¹ - 2 * (0 : ℝ) ^ 2 * Real.sin (0 : ℝ)⁻¹) / (t - 0) =
            2 * t * Real.sin t⁻¹ := by
          field_simp
          ring
        rw [hEq, abs_mul, abs_mul, abs_two]
        have := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t⁻¹)
          (mul_nonneg zero_le_two (abs_nonneg t))
        linarith
    refine squeeze_zero_norm hBound ?_
    have hCont : Continuous fun t : ℝ => 2 * |t| := continuous_const.mul continuous_abs
    exact (hCont.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  exact ((hasDerivAt_id' (0 : ℝ)).fun_add hCorrection).congr_deriv (by norm_num)

/-- The derivative of the clock away from zero. -/
theorem oscillatingClock_hasDerivAt {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt oscillatingClock (1 + 4 * t * Real.sin t⁻¹ - 2 * Real.cos t⁻¹) t := by
  have hSquare : HasDerivAt (fun s : ℝ => 2 * s ^ 2) (4 * t) t :=
    (((hasDerivAt_id' t).fun_pow 2).const_mul 2).congr_deriv (by norm_num; ring)
  have hSine : HasDerivAt (fun s : ℝ => Real.sin s⁻¹) (Real.cos t⁻¹ * (-(t ^ 2)⁻¹)) t :=
    (hasDerivAt_inv ht).sin
  refine ((hasDerivAt_id' t).fun_add (hSquare.fun_mul hSine)).congr_deriv ?_
  field_simp
  ring

/-- The clock runs backwards at the points `1/(2πk)`. -/
theorem oscillatingClock_deriv_neg {k : ℕ} (hk : 0 < k) :
    HasDerivAt oscillatingClock (-1) ((k : ℝ) * (2 * Real.pi))⁻¹ := by
  have hPos : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) :=
    mul_pos (Nat.cast_pos.mpr hk) Real.two_pi_pos
  refine (oscillatingClock_hasDerivAt (inv_pos.mpr hPos).ne').congr_deriv ?_
  have hSin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  rw [inv_inv, hSin, Real.cos_nat_mul_two_pi]
  norm_num

/-- The clock is differentiable everywhere. -/
theorem oscillatingClock_differentiable : Differentiable ℝ oscillatingClock := by
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · exact oscillatingClock_hasDerivAt_zero.differentiableAt
  · exact (oscillatingClock_hasDerivAt ht).differentiableAt

/-- The clock is injective on no neighbourhood of zero. -/
theorem oscillatingClock_not_injOn {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ)) :
    ¬ InjOn oscillatingClock s := by
  intro hInjective
  obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp hs
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  have hNPos : (0 : ℝ) < N := (div_pos two_pos hε).trans hN
  have hNat : 0 < N := Nat.cast_pos.mp hNPos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = ((N : ℝ) * (2 * Real.pi))⁻¹ := ⟨_, rfl⟩
  have hxPos : 0 < x := by
    rw [hx]
    exact inv_pos.mpr (mul_pos hNPos Real.two_pi_pos)
  have hxSmall : x < ε / 2 := by
    rw [hx, inv_lt_comm₀ (mul_pos hNPos Real.two_pi_pos) (half_pos hε), inv_div]
    nlinarith [Real.pi_gt_three]
  have hSubset : Icc (-(ε / 2)) (ε / 2) ⊆ s := by
    intro t ht
    apply hBall
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hOrder : -(ε / 2) < ε / 2 := by linarith
  have hZeroMem : (0 : ℝ) ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, by linarith⟩
  have hxMem : x ∈ Icc (-(ε / 2)) (ε / 2) := ⟨by linarith, hxSmall.le⟩
  have hUnique := uniqueDiffOn_Icc hOrder
  have hAtZero : derivWithin oscillatingClock (Icc (-(ε / 2)) (ε / 2)) 0 = 1 :=
    oscillatingClock_hasDerivAt_zero.hasDerivWithinAt.derivWithin (hUnique 0 hZeroMem)
  have hAtX : derivWithin oscillatingClock (Icc (-(ε / 2)) (ε / 2)) x = -1 := by
    have h := oscillatingClock_deriv_neg hNat
    rw [← hx] at h
    exact h.hasDerivWithinAt.derivWithin (hUnique x hxMem)
  rcases oscillatingClock_differentiable.continuous.continuousOn.strictMonoOn_of_injOn_Icc'
    hOrder.le (hInjective.mono hSubset) with hMono | hAnti
  · have h : 0 ≤ derivWithin oscillatingClock (Icc (-(ε / 2)) (ε / 2)) x :=
      hMono.monotoneOn.derivWithin_nonneg
    linarith
  · have h : derivWithin oscillatingClock (Icc (-(ε / 2)) (ε / 2)) 0 ≤ 0 :=
      hAnti.antitoneOn.derivWithin_nonpos
    linarith

/-- No section map that follows the clock along the time axis is a local homeomorphism at the
base point. -/
theorem no_local_chart_along_oscillatingClock {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : ℝ × X → Y} {γ : ℝ → Y} {x₀ : X}
    (hAxis : ∀ᶠ t in 𝓝 (0 : ℝ), F (t, x₀) = γ (oscillatingClock t))
    (e : OpenPartialHomeomorph (ℝ × X) Y) (hSource : (0, x₀) ∈ e.source) :
    (e : ℝ × X → Y) ≠ F := by
  intro hEq
  have hSlice : Continuous fun t : ℝ => (t, x₀) := continuous_id.prodMk continuous_const
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), (t, x₀) ∈ e.source :=
    hSlice.continuousAt.eventually (e.open_source.mem_nhds hSource)
  have hBoth := hNear.and hAxis
  refine oscillatingClock_not_injOn (s := {t | (t, x₀) ∈ e.source ∧
    F (t, x₀) = γ (oscillatingClock t)}) hBoth ?_
  intro a ha b hb hab
  have hValue : e (a, x₀) = e (b, x₀) := by
    rw [hEq, ha.2, hb.2, hab]
  exact congrArg Prod.fst (e.injOn ha.1 hb.1 hValue)

end Coelestis.Astrophysics
