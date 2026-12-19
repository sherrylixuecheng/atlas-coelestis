import Coelestis.QuantumFieldTheory.MasslessCallanSymanzik
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Callan–Symanzik equation with one-loop running for a given beta function (QF-13)

Reading fixed by the project owner on 2026-12-18: QF-13 is the Callan–Symanzik
equation and the one-loop running of the coupling for a given beta function.

Setting. Logarithmic scale `t`, one real coupling `g(t)` and the one-loop beta
function `β(g) = b g³` with a given real coefficient `b`. External kinematics are
fixed and a renormalized scalar correlator is written `G(t, g)`; `z` is the logarithm
of the positive per-field normalization and `n` the number of fields.

Assumptions. On an interval `[a, c]` containing the reference scale `0`:
* the coupling obeys `dg/dt = b g³` with `g 0 = g₀`;
* `1 − 2 b g₀² t > 0` (the branch before the Landau pole);
* the bare correlator `exp(n z(t)) G(t, g(t))` is constant near every scale,
  with `z` and `G` differentiable there (as in QF-125).

Results.
* `oneLoopRunningCoupling_hasDerivAt`: `g₀ / √(1 − 2 b g₀² t)` solves the flow.
* `oneLoopRunningCoupling_unique`: every solution with the same initial value equals it
  on `[a, c]` (Lipschitz uniqueness for the cubic field on a bounded set).
* `callanSymanzik_oneLoopRunning`: along such a trajectory the coupling is the explicit
  one-loop running and the massless Callan–Symanzik equation holds with
  `β = b g(t)³`.

Proof sketch. The explicit derivative is the chain rule on `1 / √φ` with `φ` affine.
For uniqueness, both curves are continuous on the compact interval, hence bounded by some
`R`, and `x ↦ b x³` is `3 |b| R²`-Lipschitz on `[−R, R]`; Mathlib's ODE uniqueness on
`[0, c]` and `[a, 0]` closes it. The equation itself is QF-125
(`massless_callan_symanzik_of_fixed_bare`).

Not covered: deriving `b` from diagrams (the QED value `1/(12π²)` is a separate
version), mass-dependent and multi-coupling equations, higher loops, and deriving
bare-correlator invariance from a regulated theory.
-/

open Filter Set Metric
open scoped Topology NNReal

namespace Coelestis.QuantumFieldTheory

set_option autoImplicit false

/-- One-loop running coupling `g₀ / √(1 − 2 b g₀² t)` for `β(g) = b g³`. -/
noncomputable def oneLoopRunningCoupling (b g₀ t : ℝ) : ℝ :=
  g₀ / Real.sqrt (1 - 2 * b * g₀ ^ 2 * t)

/-- On the branch `1 − 2 b g₀² t > 0` the explicit running coupling solves
`dg/dt = b g³`. -/
theorem oneLoopRunningCoupling_hasDerivAt (b g₀ t : ℝ)
    (hBranch : 0 < 1 - 2 * b * g₀ ^ 2 * t) :
    HasDerivAt (oneLoopRunningCoupling b g₀)
      (b * oneLoopRunningCoupling b g₀ t ^ 3) t := by
  have hφ : HasDerivAt (fun s : ℝ => 1 - 2 * b * g₀ ^ 2 * s) (-(2 * b * g₀ ^ 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (2 * b * g₀ ^ 2)).const_sub 1
  have hS : Real.sqrt (1 - 2 * b * g₀ ^ 2 * t) ≠ 0 := (Real.sqrt_pos.2 hBranch).ne'
  have h := (hasDerivAt_const t g₀).div (hφ.sqrt hBranch.ne') hS
  unfold oneLoopRunningCoupling
  apply h.congr_deriv
  field_simp
  ring

/-- The cubic beta function is Lipschitz on a closed ball. -/
private theorem cubic_lipschitzOnWith (b R : ℝ) (hR : 0 ≤ R) :
    LipschitzOnWith (Real.toNNReal (3 * |b| * R ^ 2)) (fun x : ℝ => b * x ^ 3)
      (closedBall 0 R) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hx hy
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have hfac : b * x ^ 3 - b * y ^ 3 = b * (x ^ 2 + x * y + y ^ 2) * (x - y) := by ring
  rw [hfac, abs_mul, abs_mul]
  have hq : |x ^ 2 + x * y + y ^ 2| ≤ 3 * R ^ 2 := by
    have hxy : |x * y| ≤ R ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hR
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have hy2 : y ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
    rw [abs_le]
    constructor <;> nlinarith [abs_le.1 hxy, sq_nonneg x, sq_nonneg y]
  have hb := abs_nonneg b
  have hd := abs_nonneg (x - y)
  calc |b| * |x ^ 2 + x * y + y ^ 2| * |x - y| ≤ |b| * (3 * R ^ 2) * |x - y| := by
        gcongr
    _ = 3 * |b| * R ^ 2 * |x - y| := by ring

/-- Uniqueness of one-loop running: on an interval `[a, c]` around the reference scale on
which `1 − 2 b g₀² t > 0`, every solution of `dg/dt = b g³` with `g 0 = g₀` is the explicit
running coupling. -/
theorem oneLoopRunningCoupling_unique (b g₀ a c : ℝ) (g : ℝ → ℝ)
    (ha : a ≤ 0) (hc : 0 ≤ c)
    (hBranch : ∀ t ∈ Icc a c, 0 < 1 - 2 * b * g₀ ^ 2 * t)
    (hFlow : ∀ t ∈ Icc a c, HasDerivAt g (b * g t ^ 3) t)
    (hInit : g 0 = g₀) :
    ∀ t ∈ Icc a c, g t = oneLoopRunningCoupling b g₀ t := by
  set G := oneLoopRunningCoupling b g₀ with hGdef
  have hG' : ∀ t ∈ Icc a c, HasDerivAt G (b * G t ^ 3) t := fun t ht =>
    oneLoopRunningCoupling_hasDerivAt b g₀ t (hBranch t ht)
  have hgc : ContinuousOn g (Icc a c) := fun t ht => (hFlow t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Icc a c) := fun t ht => (hG' t ht).continuousAt.continuousWithinAt
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hgc
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  set R := max (max C₁ C₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hgs : ∀ t ∈ Icc a c, g t ∈ closedBall (0 : ℝ) R := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact (hC₁ t ht).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hGs : ∀ t ∈ Icc a c, G t ∈ closedBall (0 : ℝ) R := fun t ht => by
    rw [mem_closedBall_zero_iff]
    exact (hC₂ t ht).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hInitG : g 0 = G 0 := by
    rw [hInit, hGdef, oneLoopRunningCoupling]; simp
  have hLip := cubic_lipschitzOnWith b R hR
  have hRight : EqOn g G (Icc 0 c) := by
    have hsub : Icc 0 c ⊆ Icc a c := Icc_subset_Icc_left ha
    exact ODE_solution_unique_of_mem_Icc_right (v := fun _ x => b * x ^ 3)
      (s := fun _ => closedBall 0 R) (fun _ _ => hLip)
      (hgc.mono hsub)
      (fun t ht => (hFlow t (hsub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => hgs t (hsub (Ico_subset_Icc_self ht)))
      (hGc.mono hsub)
      (fun t ht => (hG' t (hsub (Ico_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => hGs t (hsub (Ico_subset_Icc_self ht))) hInitG
  have hLeft : EqOn g G (Icc a 0) := by
    have hsub : Icc a 0 ⊆ Icc a c := Icc_subset_Icc_right hc
    exact ODE_solution_unique_of_mem_Icc_left (v := fun _ x => b * x ^ 3)
      (s := fun _ => closedBall 0 R) (fun _ _ => hLip)
      (hgc.mono hsub)
      (fun t ht => (hFlow t (hsub (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => hgs t (hsub (Ioc_subset_Icc_self ht)))
      (hGc.mono hsub)
      (fun t ht => (hG' t (hsub (Ioc_subset_Icc_self ht))).hasDerivWithinAt)
      (fun t ht => hGs t (hsub (Ioc_subset_Icc_self ht))) hInitG
  intro t ht
  rcases le_total t 0 with h | h
  · exact hLeft ⟨ht.1, h⟩
  · exact hRight ⟨h, ht.2⟩

/-- Callan–Symanzik equation with one-loop running for the given beta function
`β(g) = b g³`: along a trajectory with invariant bare correlator, the coupling is the
explicit one-loop running coupling and the massless Callan–Symanzik equation holds at every
scale of the interval with `β = b g(t)³`. -/
theorem callanSymanzik_oneLoopRunning (n : ℕ) (b g₀ a c bare : ℝ)
    (g z γ : ℝ → ℝ) (G : ℝ × ℝ → ℝ) (DG : ℝ → (ℝ × ℝ) →L[ℝ] ℝ)
    (ha : a ≤ 0) (hc : 0 ≤ c)
    (hBranch : ∀ t ∈ Icc a c, 0 < 1 - 2 * b * g₀ ^ 2 * t)
    (hFlow : ∀ t ∈ Icc a c, HasDerivAt g (b * g t ^ 3) t)
    (hInit : g 0 = g₀)
    (hField : ∀ t ∈ Icc a c, HasDerivAt z (γ t) t)
    (hCorrelator : ∀ t ∈ Icc a c, HasFDerivAt G (DG t) (t, g t))
    (hFixedBare : ∀ t ∈ Icc a c,
      (fun s => Real.exp ((n : ℝ) * z s) * G (s, g s)) =ᶠ[𝓝 t] fun _ => bare) :
    ∀ t ∈ Icc a c, g t = oneLoopRunningCoupling b g₀ t ∧
      DG t (1, 0) + b * g t ^ 3 * DG t (0, 1) + (n : ℝ) * γ t * G (t, g t) = 0 := by
  intro t ht
  exact ⟨oneLoopRunningCoupling_unique b g₀ a c g ha hc hBranch hFlow hInit t ht,
    massless_callan_symanzik_of_fixed_bare n t (b * g t ^ 3) (γ t) bare g z G (DG t)
      (hFlow t ht) (hField t ht) (hCorrelator t ht) (hFixedBare t ht)⟩

end Coelestis.QuantumFieldTheory
