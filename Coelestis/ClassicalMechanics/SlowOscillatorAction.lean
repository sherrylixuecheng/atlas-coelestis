import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Adiabatic action of a slowly driven oscillator without an action-angle chart (CM-23)

Theory. Adiabatic invariance of `J = H/ω` for `q' = p`, `p' = -ω(t)² q`.

Assumptions. `ω > 0` differentiable, `g = ω'/(2 ω²)` differentiable with derivative `g'`; bounds
`|g| ≤ b ≤ 1/2` and `|g'| ≤ c` for `t ≥ 0`. For `ω(t) = Ω(ε t)` one has `b = O(ε)`, `c = O(ε²)`.

Main results.
* `corrected_action_hasDerivAt`: `(J + g q p)' = g' q p` exactly.
* `slow_oscillator_action_drift`: for `0 ≤ τ`,
  `|J(τ) - J(0)| ≤ (b (1 + 3 E) + 3 c τ E) J(0)` with `E = exp (2 c τ)`. No confinement of the
  trajectory and no smallness of the amplitude is assumed. With `τ = T/ε` this is `O(ε)`.
* `zero_frequency_drift`: for the perturbed action-angle flow of `CM-23` with frequency
  identically zero the drift at time `T/ε` equals `T`, so no bound `C ε` holds. The nonvanishing
  frequency in `adiabatic_action_drift_of_perturbation` cannot be dropped.

Proof sketch. Direct differentiation; `|q p| ≤ J`; Gronwall for `J + g q p`; mean value bound.

Not covered: general one-degree-of-freedom systems (Liouville-Arnold chart), all-order
invariants, turning points of `ω`.

Catalogue id: CM-23. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- Oscillator action `H/ω` at state `(q, p)` and frequency `w`. -/
noncomputable def oscillatorAction (w q p : ℝ) : ℝ :=
  (p ^ 2 / w + w * q ^ 2) / 2

/-- The action dominates the correction term. -/
theorem abs_mul_le_oscillatorAction {w : ℝ} (hw : 0 < w) (q p : ℝ) :
    |q * p| ≤ oscillatorAction w q p := by
  have hForm : oscillatorAction w q p = (p ^ 2 + w ^ 2 * q ^ 2) / (2 * w) := by
    unfold oscillatorAction
    field_simp
  have h2w : 0 < 2 * w := by linarith
  rw [hForm, abs_le]
  constructor
  · rw [neg_le, ← neg_mul, le_div_iff₀ h2w]
    nlinarith [sq_nonneg (p + w * q)]
  · rw [le_div_iff₀ h2w]
    nlinarith [sq_nonneg (p - w * q)]

/-- **Exact corrected action.** -/
theorem corrected_action_hasDerivAt (ω ω' g g' q p : ℝ → ℝ) (t : ℝ) (hω0 : ω t ≠ 0)
    (hω : HasDerivAt ω (ω' t) t) (hg : HasDerivAt g (g' t) t)
    (hgForm : g t = ω' t / (2 * ω t ^ 2))
    (hq : HasDerivAt q (p t) t) (hp : HasDerivAt p (-(ω t ^ 2 * q t)) t) :
    HasDerivAt (fun s => oscillatorAction (ω s) (q s) (p s) + g s * (q s * p s))
      (g' t * (q t * p t)) t := by
  have hqq : HasDerivAt (fun s => q s ^ 2) (2 * q t * p t) t := by
    have hFun : (fun s => q s ^ 2) = fun s => q s * q s := funext fun s => sq _
    rw [hFun]
    exact (hq.fun_mul hq).congr_deriv (by ring)
  have hpp : HasDerivAt (fun s => p s ^ 2) (2 * p t * -(ω t ^ 2 * q t)) t := by
    have hFun : (fun s => p s ^ 2) = fun s => p s * p s := funext fun s => sq _
    rw [hFun]
    exact (hp.fun_mul hp).congr_deriv (by ring)
  have hAction := ((hpp.fun_div hω hω0).fun_add (hω.fun_mul hqq)).div_const 2
  have hCorrection := hg.fun_mul (hq.fun_mul hp)
  refine (hAction.fun_add hCorrection).congr_deriv ?_
  rw [hgForm]
  field_simp <;> ring

/-- **Drift bound without a chart or a confinement hypothesis.** -/
theorem slow_oscillator_action_drift (ω ω' g g' q p : ℝ → ℝ) {b c τ : ℝ}
    (hωPos : ∀ t, 0 < ω t) (hω : ∀ t, HasDerivAt ω (ω' t) t)
    (hg : ∀ t, HasDerivAt g (g' t) t) (hgForm : ∀ t, g t = ω' t / (2 * ω t ^ 2))
    (hq : ∀ t, HasDerivAt q (p t) t) (hp : ∀ t, HasDerivAt p (-(ω t ^ 2 * q t)) t)
    (hb : ∀ t, 0 ≤ t → |g t| ≤ b) (hbHalf : b ≤ 1 / 2)
    (hc : ∀ t, 0 ≤ t → |g' t| ≤ c) (hτ : 0 ≤ τ) :
    |oscillatorAction (ω τ) (q τ) (p τ) - oscillatorAction (ω 0) (q 0) (p 0)| ≤
      (b * (1 + 3 * Real.exp (2 * c * τ)) + 3 * c * τ * Real.exp (2 * c * τ)) *
        oscillatorAction (ω 0) (q 0) (p 0) := by
  let J : ℝ → ℝ := fun t => oscillatorAction (ω t) (q t) (p t)
  let G : ℝ → ℝ := fun t => J t + g t * (q t * p t)
  have hc0 : 0 ≤ c := (abs_nonneg _).trans (hc 0 le_rfl)
  have hb0 : 0 ≤ b := (abs_nonneg _).trans (hb 0 le_rfl)
  have hPair (t : ℝ) : |q t * p t| ≤ J t := abs_mul_le_oscillatorAction (hωPos t) _ _
  have hJ0 (t : ℝ) : 0 ≤ J t := (abs_nonneg _).trans (hPair t)
  have hG (t : ℝ) : HasDerivAt G (g' t * (q t * p t)) t :=
    corrected_action_hasDerivAt ω ω' g g' q p t (hωPos t).ne' (hω t) (hg t) (hgForm t)
      (hq t) (hp t)
  have hCorrection (t : ℝ) (ht : 0 ≤ t) : |g t * (q t * p t)| ≤ b * J t := by
    rw [abs_mul]
    exact mul_le_mul (hb t ht) (hPair t) (abs_nonneg _) hb0
  have hRate (t : ℝ) (ht : 0 ≤ t) : |g' t * (q t * p t)| ≤ c * J t := by
    rw [abs_mul]
    exact mul_le_mul (hc t ht) (hPair t) (abs_nonneg _) hc0
  have hHalf (t : ℝ) : b * J t ≤ 1 / 2 * J t := mul_le_mul_of_nonneg_right hbHalf (hJ0 t)
  have hUpper (t : ℝ) (ht : 0 ≤ t) : J t ≤ 2 * G t := by
    have h := (abs_le.mp (hCorrection t ht)).1
    change J t ≤ 2 * (J t + g t * (q t * p t))
    linarith [hHalf t]
  have hInitial : G 0 ≤ 3 / 2 * J 0 := by
    have h := (abs_le.mp (hCorrection 0 le_rfl)).2
    change J 0 + g 0 * (q 0 * p 0) ≤ _
    linarith [hHalf 0]
  -- Gronwall: `G exp (-2 c t)` is antitone on `[0, ∞)`
  have hWeighted (t : ℝ) : HasDerivAt (fun s => G s * Real.exp (-(2 * c * s)))
      ((g' t * (q t * p t) - 2 * c * G t) * Real.exp (-(2 * c * t))) t := by
    have hExp : HasDerivAt (fun s : ℝ => Real.exp (-(2 * c * s)))
        (Real.exp (-(2 * c * t)) * -(2 * c * 1)) t :=
      (((hasDerivAt_id' t).const_mul (2 * c)).fun_neg).exp
    exact ((hG t).fun_mul hExp).congr_deriv (by ring)
  have hAnti : AntitoneOn (fun s => G s * Real.exp (-(2 * c * s))) (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t _ => (hWeighted t).continuousAt.continuousWithinAt)
      (fun t _ => (hWeighted t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [(hWeighted t).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have h1 := (abs_le.mp (hRate t ht0)).2
    have h2 := mul_le_mul_of_nonneg_left (hUpper t ht0) hc0
    linarith
  have hGrowth (t : ℝ) (ht : 0 ≤ t) (htτ : t ≤ τ) : J t ≤ 3 * J 0 * Real.exp (2 * c * τ) := by
    have h := hAnti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
    dsimp only at h
    rw [mul_zero, neg_zero, Real.exp_zero, mul_one] at h
    have hUnit : Real.exp (-(2 * c * t)) * Real.exp (2 * c * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hGt : G t ≤ G 0 * Real.exp (2 * c * t) := by
      calc G t = G t * Real.exp (-(2 * c * t)) * Real.exp (2 * c * t) := by
            rw [mul_assoc, hUnit, mul_one]
        _ ≤ G 0 * Real.exp (2 * c * t) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    have hExpMono : Real.exp (2 * c * t) ≤ Real.exp (2 * c * τ) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htτ (by linarith))
    have hStep1 : G 0 * Real.exp (2 * c * t) ≤ 3 / 2 * J 0 * Real.exp (2 * c * t) :=
      mul_le_mul_of_nonneg_right hInitial (Real.exp_pos _).le
    have hStep2 : 3 / 2 * J 0 * Real.exp (2 * c * t) ≤ 3 / 2 * J 0 * Real.exp (2 * c * τ) :=
      mul_le_mul_of_nonneg_left hExpMono (mul_nonneg (by norm_num) (hJ0 0))
    have hJt := hUpper t ht
    linarith
  have hMean : |G τ - G 0| ≤ c * (3 * J 0 * Real.exp (2 * c * τ)) * (τ - 0) := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := τ) (f := G)
      (C := c * (3 * J 0 * Real.exp (2 * c * τ)))
      (fun t _ => (hG t).hasDerivWithinAt)
      (fun t ht => by
        rw [Real.norm_eq_abs]
        exact (hRate t ht.1).trans
          (mul_le_mul_of_nonneg_left (hGrowth t ht.1 ht.2.le) hc0))
      τ (right_mem_Icc.mpr hτ)
    rwa [Real.norm_eq_abs] at h
  have hCτ := hCorrection τ hτ
  have hC0 := hCorrection 0 le_rfl
  have hJτ := mul_le_mul_of_nonneg_left (hGrowth τ hτ le_rfl) hb0
  change |J τ - J 0| ≤ (b * (1 + 3 * Real.exp (2 * c * τ)) +
    3 * c * τ * Real.exp (2 * c * τ)) * J 0
  have hMean' : |J τ + g τ * (q τ * p τ) - (J 0 + g 0 * (q 0 * p 0))| ≤
      c * (3 * J 0 * Real.exp (2 * c * τ)) * (τ - 0) := hMean
  rw [abs_le] at hMean' hCτ hC0 ⊢
  constructor
  · linarith [hMean'.1, hCτ.2, hC0.1]
  · linarith [hMean'.2, hCτ.1, hC0.2]

/-- **Counterexample at zero frequency.** For the angle-dependent perturbation `K = cos θ` with
unperturbed frequency identically zero, `I' = ε sin θ`, `θ' = 0`, `s' = ε`. For every constant `C`
and horizon `T > 0` there are `ε ∈ (0, 1]` and a trajectory whose action drift at time `T/ε`
exceeds `C ε`. -/
theorem zero_frequency_drift (C T : ℝ) (hT : 0 < T) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∃ z : ℝ → ℝ × ℝ × ℝ,
      (∀ t, HasDerivAt z (ε * Real.sin (z t).2.1, 0 + ε * 0, ε) t) ∧
        C * ε < |(z (T / ε)).1 - (z 0).1| := by
  have hDen : 0 < |C| + 1 := by positivity
  have hRatio : 0 < T / (|C| + 1) := div_pos hT hDen
  refine ⟨min 1 (T / (|C| + 1)), lt_min one_pos hRatio, min_le_left _ _,
    fun t => (min 1 (T / (|C| + 1)) * t, Real.pi / 2, min 1 (T / (|C| + 1)) * t), ?_, ?_⟩
  · intro t
    have hLine : HasDerivAt (fun s : ℝ => min 1 (T / (|C| + 1)) * s)
        (min 1 (T / (|C| + 1)) * 1) t := (hasDerivAt_id' t).const_mul _
    refine (hLine.prodMk ((hasDerivAt_const t (Real.pi / 2)).prodMk hLine)).congr_deriv ?_
    simp [Real.sin_pi_div_two]
  · set ε := min 1 (T / (|C| + 1))
    have hε : 0 < ε := lt_min one_pos hRatio
    have hεle : ε ≤ T / (|C| + 1) := min_le_right _ _
    have hTravel : ε * (T / ε) = T := mul_div_cancel₀ T hε.ne'
    change C * ε < |ε * (T / ε) - ε * 0|
    rw [hTravel, mul_zero, sub_zero, abs_of_pos hT]
    rw [le_div_iff₀ hDen] at hεle
    have hAbs := mul_le_mul_of_nonneg_right (le_abs_self C) hε.le
    linarith

end Coelestis.ClassicalMechanics
