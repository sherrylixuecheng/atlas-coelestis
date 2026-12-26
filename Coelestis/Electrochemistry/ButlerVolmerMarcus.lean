import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic
import Stoodfast.Chemistry.ButlerVolmer

/-!
# EC-01 · Butler–Volmer kinetics against Marcus barriers

**Theory.** `u = F η/(R T)` is the anodic-positive reduced overpotential and `lam` the reduced
reorganisation energy. Marcus barriers `(lam ∓ u)²/(4 lam)` give the net current
`marcusNet lam u`, in units of the prefactor.

**Results.**
* `marcusNet_eq`: exactly, `marcusNet = e^{-lam/4} e^{-u²/(4 lam)} · (e^{u/2} - e^{-u/2})`, the
  symmetric Butler–Volmer current times a Gaussian factor.
* `marcusNet_tendsto_zero`, `marcusNet_ne_butlerVolmer`: the current tends to `0`, so it is no
  Butler–Volmer current with positive coefficients.
* `butlerVolmer_rate_unique`: if the two partial rates obey detailed balance, the net current is
  Butler–Volmer (with `αa + αc = 1`) only when the forward rate is `j₀ e^{α u}`, that is, when
  the barrier is affine.
* `butlerVolmer_net_nonlinear_barrier`: without detailed balance the net current does not
  determine the barriers.

**Proof sketch.** Complete the square; a Gaussian tail; cancel `1 - e^{-u} ≠ 0`.

**Not covered.** Integration over metal states (EC-09), which removes the decay.
Catalogue id: EC-01 (counterexample). Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.Electrochemistry

open Real Filter Topology

/-- Net current of two Marcus branches, in units of the common prefactor. -/
noncomputable def marcusNet (lam u : ℝ) : ℝ :=
  exp (-((lam - u) ^ 2 / (4 * lam))) - exp (-((lam + u) ^ 2 / (4 * lam)))

/-- Marcus current as a symmetric Butler–Volmer current times a Gaussian factor. -/
theorem marcusNet_eq {lam : ℝ} (hLam : 0 < lam) (u : ℝ) :
    marcusNet lam u =
      exp (-(lam / 4)) * exp (-(u ^ 2 / (4 * lam))) * (exp (u / 2) - exp (-(u / 2))) := by
  have hne : lam ≠ 0 := hLam.ne'
  have h1 : -((lam - u) ^ 2 / (4 * lam)) = -(lam / 4) + -(u ^ 2 / (4 * lam)) + u / 2 := by
    field_simp
    ring
  have h2 : -((lam + u) ^ 2 / (4 * lam)) = -(lam / 4) + -(u ^ 2 / (4 * lam)) + -(u / 2) := by
    field_simp
    ring
  unfold marcusNet
  rw [h1, h2, exp_add, exp_add, exp_add]
  ring

/-- The Marcus net current vanishes at large overpotential. -/
theorem marcusNet_tendsto_zero {lam : ℝ} (hLam : 0 < lam) :
    Tendsto (marcusNet lam) atTop (𝓝 0) := by
  have hBound : ∀ u : ℝ,
      exp (-((lam - u) ^ 2 / (4 * lam))) ≤ exp (-(u / 2) + lam) ∧
        exp (-((lam + u) ^ 2 / (4 * lam))) ≤ exp (-(u / 2) + lam) := by
    intro u
    constructor
    · apply exp_le_exp.mpr
      have h : u / 2 - lam ≤ (lam - u) ^ 2 / (4 * lam) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (u - 2 * lam), mul_pos hLam hLam]
      linarith
    · apply exp_le_exp.mpr
      have h : u / 2 - lam ≤ (lam + u) ^ 2 / (4 * lam) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg u, mul_pos hLam hLam]
      linarith
  have hLin : Tendsto (fun u : ℝ => -(u / 2) + lam) atTop atBot := by
    have h1 : Tendsto (fun u : ℝ => u / 2) atTop atTop :=
      tendsto_id.atTop_div_const two_pos
    exact tendsto_atBot_add_const_right atTop lam (tendsto_neg_atTop_atBot.comp h1)
  have hTail : Tendsto (fun u : ℝ => exp (-(u / 2) + lam)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp hLin
  refine squeeze_zero_norm (fun u => ?_) hTail
  obtain ⟨h1, h2⟩ := hBound u
  have h3 := exp_pos (-((lam - u) ^ 2 / (4 * lam)))
  have h4 := exp_pos (-((lam + u) ^ 2 / (4 * lam)))
  rw [Real.norm_eq_abs, abs_le]
  unfold marcusNet
  constructor <;> linarith

/-- No Butler–Volmer current with positive exchange current and transfer coefficients equals the
Marcus net current. -/
theorem marcusNet_ne_butlerVolmer {lam : ℝ} (hLam : 0 < lam) :
    ¬ ∃ j₀ αa αc : ℝ, 0 < j₀ ∧ 0 < αa ∧ 0 < αc ∧
      ∀ u, marcusNet lam u = j₀ * Stoodfast.Chemistry.ButlerVolmer.bv αa αc u := by
  rintro ⟨j₀, αa, αc, hj, ha, hc, hEq⟩
  have h1 : Tendsto (fun u => j₀ * Stoodfast.Chemistry.ButlerVolmer.bv αa αc u) atTop atTop :=
    (Stoodfast.Chemistry.ButlerVolmer.bv_tendsto_atTop ha hc).const_mul_atTop hj
  have h2 : Tendsto (fun u => j₀ * Stoodfast.Chemistry.ButlerVolmer.bv αa αc u) atTop (𝓝 0) :=
    (marcusNet_tendsto_zero hLam).congr hEq
  obtain ⟨u, hu1, hu2⟩ :=
    ((h1.eventually (eventually_ge_atTop 1)).and (h2.eventually (gt_mem_nhds one_pos))).exists
  linarith

/-- With detailed balance `kc = e^{-u} ka`, a Butler–Volmer net current with `αa = α`,
`αc = 1 - α` forces the exponential forward rate at every nonzero overpotential. -/
theorem butlerVolmer_rate_unique {ka kc : ℝ → ℝ} {j₀ α : ℝ}
    (hBalance : ∀ u, kc u = exp (-u) * ka u)
    (hNet : ∀ u, ka u - kc u = j₀ * (exp (α * u) - exp (-((1 - α) * u)))) {u : ℝ}
    (hu : u ≠ 0) : ka u = j₀ * exp (α * u) := by
  have h1 : exp (-((1 - α) * u)) = exp (α * u) * exp (-u) := by
    rw [← exp_add]
    congr 1
    ring
  have h2 : ka u * (1 - exp (-u)) = j₀ * exp (α * u) * (1 - exp (-u)) := by
    have h := hNet u
    rw [hBalance, h1] at h
    linarith
  have h3 : 1 - exp (-u) ≠ 0 := by
    intro h
    have h4 : exp (-u) = 1 := by linarith
    have h5 : -u = 0 := exp_eq_one_iff.mp h4
    exact hu (by linarith)
  exact mul_right_cancel₀ h3 h2

/-- Without detailed balance, positive rates whose barrier `-log ka` is not affine can still give
the exact symmetric Butler–Volmer net current. -/
theorem butlerVolmer_net_nonlinear_barrier :
    ∃ ka kc : ℝ → ℝ, (∀ u, 0 < ka u ∧ 0 < kc u) ∧
      (∀ u, ka u - kc u = exp (u / 2) - exp (-(u / 2))) ∧
      ¬ ∃ a b : ℝ, ∀ u, -log (ka u) = a * u + b := by
  refine ⟨fun u => exp (u / 2) + 1, fun u => exp (-(u / 2)) + 1,
    fun u => ⟨add_pos (exp_pos _) one_pos, add_pos (exp_pos _) one_pos⟩,
    fun u => add_sub_add_right_eq_sub _ _ _, ?_⟩
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have hp := h 2
  have hm := h (-2)
  simp only at h0 hp hm
  have hP : 0 < exp ((2 : ℝ) / 2) + 1 := by positivity
  have hM : 0 < exp ((-2 : ℝ) / 2) + 1 := by positivity
  have hZ : 0 < exp ((0 : ℝ) / 2) + 1 := by positivity
  have hSum : log ((exp ((2 : ℝ) / 2) + 1) * (exp ((-2 : ℝ) / 2) + 1)) =
      log ((exp ((0 : ℝ) / 2) + 1) * (exp ((0 : ℝ) / 2) + 1)) := by
    rw [log_mul hP.ne' hM.ne', log_mul hZ.ne' hZ.ne']
    linarith
  have hEq := log_injOn_pos (Set.mem_Ioi.mpr (mul_pos hP hM)) (Set.mem_Ioi.mpr (mul_pos hZ hZ))
    hSum
  have hInv : exp ((2 : ℝ) / 2) * exp ((-2 : ℝ) / 2) = 1 := by
    rw [← exp_add]
    norm_num
  have hOne : exp ((0 : ℝ) / 2) = 1 := by norm_num
  rw [hOne] at hEq
  have hBig : 2 ≤ exp ((2 : ℝ) / 2) := by
    have := add_one_le_exp ((2 : ℝ) / 2)
    linarith
  have hSmall := exp_pos ((-2 : ℝ) / 2)
  nlinarith

end Coelestis.Electrochemistry
