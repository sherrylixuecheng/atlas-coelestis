import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# First-order adiabatic action in a regular one-degree-of-freedom chart (CM-23)

Use a given canonical action-angle chart and a real lift of the angle. The slow coordinate
satisfies `s(t) = s(0) + ε t`.
For a Hamiltonian of the form `H₀(I,s) + ε K(I,θ,s)`, the velocities are
`I' = ε f`, `θ' = ω + ε g`, `s' = ε`, with `f = -∂θ K`, `ω = ∂I H₀`
and `g = ∂I K`. The normalized frozen action is `I = (2π)⁻¹ ∮ p dq`.

The chart, trajectory and a bounded differentiable correction `Q` solving the first-order
equation `ω ∂θ Q = f` are supplied. For differentiable periodic `K` and smooth nonvanishing
`ω` independent of the angle, the intended correction is `Q = -K/ω`. The correction changes
the action derivative to order `ε²`; a derivative bound and endpoint estimates yield an
explicit drift bound uniform up to time `T/ε`. The theorem is conditional on these chart
data and bounds. It does not construct the chart, establish its validity up to the target
time, or treat separatrix crossings.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- Subtracting the first-order correction bounds the action drift over a fixed
interval in slow time. The constants `B` and `M` respectively bound the correction and its
directional derivative along the slow part of the velocity. -/
theorem adiabatic_action_drift
    (z : ℝ → ℝ × ℝ × ℝ) (f g : ℝ × ℝ × ℝ → ℝ) (ω : ℝ × ℝ → ℝ)
    (Q : ℝ × ℝ × ℝ → ℝ) (DQ : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ))
    {ε T B M t : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (ht : t ∈ Icc 0 (T / ε))
    (hFlow : ∀ u ∈ Icc 0 t, HasDerivAt z
      (ε * f (z u), ω ((z u).1, (z u).2.2) + ε * g (z u), ε) u)
    (hQ : ∀ u ∈ Icc 0 t, HasFDerivAt Q (DQ (z u)) (z u))
    (hFast : ∀ u ∈ Icc 0 t, DQ (z u) (0, ω ((z u).1, (z u).2.2), 0) = f (z u))
    (hSize : ∀ u ∈ Icc 0 t, |Q (z u)| ≤ B)
    (hSlow : ∀ u ∈ Icc 0 t, |DQ (z u) (f (z u), g (z u), 1)| ≤ M) :
    |(z t).1 - (z 0).1| ≤ ε * (2 * B + M * T) := by
  let J := fun u => (z u).1 - ε * Q (z u)
  let R := fun u => DQ (z u) (f (z u), g (z u), 1)
  have hJ (u : ℝ) (hu : u ∈ Icc 0 t) : HasDerivAt J (-(ε ^ 2) * R u) u := by
    have hChain := (hQ u hu).comp_hasDerivAt u (hFlow u hu)
    have hSplit :
        (ε * f (z u), ω ((z u).1, (z u).2.2) + ε * g (z u), ε) =
          (0, ω ((z u).1, (z u).2.2), 0) + ε • (f (z u), g (z u), (1 : ℝ)) := by
      simp
    rw [hSplit, map_add, map_smul, hFast u hu, smul_eq_mul] at hChain
    have hProjection : HasFDerivAt (fun x : ℝ × ℝ × ℝ => x.1)
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (z u) := hasFDerivAt_fst
    have hAction : HasDerivAt (fun v => (z v).1) (ε * f (z u)) u :=
      hProjection.comp_hasDerivAt u (hFlow u hu)
    have h := hAction.sub (hChain.const_mul ε)
    have hCancel : ε * f (z u) - ε * (f (z u) + ε * R u) = -(ε ^ 2) * R u := by
      ring
    exact hCancel ▸ h
  have hJBound : |J t - J 0| ≤ ε ^ 2 * M * t := by
    rw [← Real.norm_eq_abs]
    have hNorm := norm_image_sub_le_of_norm_deriv_le_segment'
      (a := 0) (b := t) (C := ε ^ 2 * M)
      (fun u hu => (hJ u hu).hasDerivWithinAt) (fun u hu => ?_) t
      (right_mem_Icc.mpr ht.1)
    · simpa using hNorm
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_mul_of_nonneg_left (hSlow u (Ico_subset_Icc_self hu)) (sq_nonneg ε)
  have hT : ε * t ≤ T := by
    simpa [mul_comm] using (le_div_iff₀ hε).mp ht.2
  have hDiff : (z t).1 - (z 0).1 = (J t - J 0) + ε * (Q (z t) - Q (z 0)) := by
    dsimp [J]
    ring
  have hCorrection : |Q (z t) - Q (z 0)| ≤ B + B :=
    (abs_sub _ _).trans (add_le_add (hSize t (right_mem_Icc.mpr ht.1))
      (hSize 0 (left_mem_Icc.mpr ht.1)))
  rw [hDiff]
  calc
    _ ≤ |J t - J 0| + |ε * (Q (z t) - Q (z 0))| := abs_add_le _ _
    _ ≤ ε ^ 2 * M * t + ε * (B + B) := by
      rw [abs_mul, abs_of_pos hε]
      exact add_le_add hJBound (mul_le_mul_of_nonneg_left hCorrection hε.le)
    _ = ε * M * (ε * t) + ε * (B + B) := by ring
    _ ≤ ε * M * T + ε * (B + B) :=
      add_le_add (mul_le_mul_of_nonneg_left hT (mul_nonneg hε.le hM)) le_rfl
    _ = _ := by ring

end Coelestis.ClassicalMechanics
