import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# AM-07 · Underdamped evolution with one exponential memory kernel

In the real resonant exponential-kernel model, let the memory rate be
`2d > 0` and let `γ(2d) = d² + ω²` with `ω > 0`. The amplitude and
the auxiliary lag solving `c′ = -γ z`, `z′ = 2d(c - z)` with initial data
`(1,0)` then have a damped sinusoidal form. The weighted sum of squares
of the differences of two trajectories is nonincreasing, giving
uniqueness on every supplied forward time interval. The exponential
memory model is an input rather than a microscopic continuum derivation.
-/

set_option autoImplicit false

open Set

namespace Coelestis.AMOPhysics

/-- The real underdamped amplitude with vanishing initial derivative. -/
noncomputable def weisskopfWignerOscillatoryAmplitude (d ω t : ℝ) : ℝ :=
  Real.exp (-d * t) * (Real.cos (ω * t) + d / ω * Real.sin (ω * t))

/-- The auxiliary exponential memory lag for the underdamped solution. -/
noncomputable def weisskopfWignerOscillatoryLag (d ω t : ℝ) : ℝ :=
  Real.exp (-d * t) * ((2 * d / ω) * Real.sin (ω * t))

/-- The explicit amplitude and lag satisfy the two first-order memory equations. -/
theorem weisskopfWigner_oscillatory_memory_solves (d ω γ : ℝ) (hω : 0 < ω)
    (hDisp : γ * (2 * d) = d ^ 2 + ω ^ 2) (t : ℝ) :
    HasDerivAt (weisskopfWignerOscillatoryAmplitude d ω)
      (-γ * weisskopfWignerOscillatoryLag d ω t) t ∧
    HasDerivAt (weisskopfWignerOscillatoryLag d ω)
      ((2 * d) * (weisskopfWignerOscillatoryAmplitude d ω t -
        weisskopfWignerOscillatoryLag d ω t)) t := by
  have hExp := ((hasDerivAt_id' t).const_mul (-d)).exp
  have hCos := ((hasDerivAt_id' t).const_mul ω).cos
  have hSin := ((hasDerivAt_id' t).const_mul ω).sin
  constructor
  · apply (hExp.mul (hCos.add (hSin.const_mul (d / ω)))).congr_deriv
    unfold weisskopfWignerOscillatoryLag
    simp only [Pi.add_apply]
    rw [show -γ * (Real.exp (-d * t) * (2 * d / ω * Real.sin (ω * t))) =
        -Real.exp (-d * t) * ((γ * (2 * d)) / ω) * Real.sin (ω * t) by ring, hDisp]
    field_simp [hω.ne'] <;> ring
  · apply (hExp.mul (hSin.const_mul (2 * d / ω))).congr_deriv
    unfold weisskopfWignerOscillatoryAmplitude weisskopfWignerOscillatoryLag
    field_simp [hω.ne'] <;> ring

/-- The damped sinusoid is unique among classical forward trajectories with the given initial data. -/
theorem weisskopfWigner_oscillatory_memory_unique (d ω γ T : ℝ) (c z : ℝ → ℝ)
    (hd : 0 < d) (hω : 0 < ω) (hγ : 0 < γ) (hDisp : γ * (2 * d) = d ^ 2 + ω ^ 2)
    (hc : ∀ s ∈ Icc 0 T, HasDerivAt c (-γ * z s) s)
    (hz : ∀ s ∈ Icc 0 T, HasDerivAt z ((2 * d) * (c s - z s)) s)
    (hc₀ : c 0 = 1) (hz₀ : z 0 = 0) (t : ℝ) (ht : t ∈ Icc 0 T) :
    c t = weisskopfWignerOscillatoryAmplitude d ω t ∧
      z t = weisskopfWignerOscillatoryLag d ω t := by
  let C := weisskopfWignerOscillatoryAmplitude d ω
  let Z := weisskopfWignerOscillatoryLag d ω
  let u (s : ℝ) := c s - C s
  let w (s : ℝ) := z s - Z s
  let E (s : ℝ) := (2 * d) * u s ^ 2 + γ * w s ^ 2
  have hU (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt u (-γ * w s) s := by
    apply ((hc s hs).sub (weisskopfWigner_oscillatory_memory_solves d ω γ hω hDisp s).1).congr_deriv
    dsimp [w, Z]
    ring
  have hW (s : ℝ) (hs : s ∈ Icc 0 T) : HasDerivAt w ((2 * d) * (u s - w s)) s := by
    apply ((hz s hs).sub (weisskopfWigner_oscillatory_memory_solves d ω γ hω hDisp s).2).congr_deriv
    dsimp [u, w, C, Z]
    ring
  have hE (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt E (-(4 * d * γ) * w s ^ 2) s := by
    apply ((((hU s hs).fun_pow 2).const_mul (2 * d)).add
      (((hW s hs).fun_pow 2).const_mul γ)).congr_deriv
    norm_num <;> ring
  have hAnti : AntitoneOn E (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun s hs ↦ (hE s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hE s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [(hE s (interior_subset hs)).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hInit : E 0 = 0 := by simp [E, u, w, C, Z, weisskopfWignerOscillatoryAmplitude,
    weisskopfWignerOscillatoryLag, hc₀, hz₀]
  have hEnd : E t ≤ 0 := (hAnti h0 ht ht.1).trans_eq hInit
  have huBound : (2 * d) * u t ^ 2 ≤ 0 :=
    (le_add_of_nonneg_right (mul_nonneg hγ.le (sq_nonneg _))).trans hEnd
  have hwBound : γ * w t ^ 2 ≤ 0 :=
    (le_add_of_nonneg_left (mul_nonneg (by positivity) (sq_nonneg _))).trans hEnd
  have huZero : u t = 0 := eq_zero_of_pow_eq_zero (le_antisymm
    (nonpos_of_mul_nonpos_right huBound (by positivity)) (sq_nonneg _))
  have hwZero : w t = 0 := eq_zero_of_pow_eq_zero (le_antisymm
    (nonpos_of_mul_nonpos_right hwBound hγ) (sq_nonneg _))
  exact ⟨sub_eq_zero.mp huZero, sub_eq_zero.mp hwZero⟩

end Coelestis.AMOPhysics
