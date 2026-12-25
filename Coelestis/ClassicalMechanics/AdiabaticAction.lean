import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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

/-!
## CM-23 · The first-order adiabatic corrector `Q = −K/ω` solves the homological equation

**Theory.** Adiabatic invariance of the action for a slowly varying one-degree-of-freedom
system: for `H₀(I, s) + ε K(I, θ, s)` with slow time `s = ε t`, the action changes by `O(ε)`
up to times `T/ε`.

**What changes against CM-23.1 (`adiabatic_action_drift`).** There a differentiable corrector
`Q` with derivative `DQ` solving the first-order (homological) equation `ω ∂θ Q = f` is
supplied by hypothesis (`hQ`, `hFast`). Here the corrector is *constructed* from the
perturbation: with `f = −∂θ K` and frequency `ω(I, s) ≠ 0` independent of the angle,
`Q = −K/ω`, its Fréchet derivative is computed (`hasFDerivAt_adiabaticCorrector`) and it
solves `DQ (0, ω, 0) = f` (`adiabaticCorrector_homological`). The drift bound then holds with
only the size bounds on this explicit `Q` and its slow derivative remaining as hypotheses
(`adiabatic_action_drift_of_perturbation`).

**Setting.** Coordinates `(I, θ, s)` on `ℝ × ℝ × ℝ` (lifted angle), a perturbation `K` with
Fréchet derivative `DK`, a frequency `ω` of `(I, s)` with derivative `Dω` and no zero. The
velocities are `I' = ε f`, `θ' = ω + ε ∂I K`, `s' = ε`.

**Proof sketch.** Chain, inverse and product rules give `DQ`. Along `(0, ω, 0)` the slow
projection `(I, s)` vanishes, so the derivative of `1/ω` drops out and
`DQ (0, ω, 0) = −ω⁻¹ · ω ∂θ K = f`. Then apply `adiabatic_action_drift`.

Not covered: bounds on `Q` and its slow derivative from periodicity and compactness (a
2π-periodic `K` on a compact slow range would give them), the action-angle chart itself, and
separatrix crossing.

Catalogue id: CM-23. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- The slow projection `(I, θ, s) ↦ (I, s)`. -/
noncomputable def adiabaticSlowProjection : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The action forcing `f = −∂θ K`. -/
noncomputable def adiabaticForcing (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ))
    (x : ℝ × ℝ × ℝ) : ℝ :=
  -(DK x (0, 1, 0))

/-- The first-order frequency shift `g = ∂I K`. -/
noncomputable def adiabaticFrequencyShift (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ))
    (x : ℝ × ℝ × ℝ) : ℝ :=
  DK x (1, 0, 0)

/-- The first-order corrector `Q = −K/ω`. -/
noncomputable def adiabaticCorrector (K : ℝ × ℝ × ℝ → ℝ) (ω : ℝ × ℝ → ℝ)
    (x : ℝ × ℝ × ℝ) : ℝ :=
  -(K x * (ω (x.1, x.2.2))⁻¹)

/-- The Fréchet derivative of `Q = −K/ω` from the derivatives of `K` and `ω`. -/
noncomputable def adiabaticCorrectorDeriv (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (x : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ :=
  -(K x • ((ContinuousLinearMap.toSpanSingleton ℝ (-(ω (x.1, x.2.2) ^ 2)⁻¹)).comp
      ((Dω (x.1, x.2.2)).comp adiabaticSlowProjection)) +
    (ω (x.1, x.2.2))⁻¹ • DK x)

/-- `Q = −K/ω` has the derivative `adiabaticCorrectorDeriv`. -/
theorem hasFDerivAt_adiabaticCorrector (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hK : ∀ x, HasFDerivAt K (DK x) x) (hω : ∀ y, HasFDerivAt ω (Dω y) y)
    (hω0 : ∀ y, ω y ≠ 0) (x : ℝ × ℝ × ℝ) :
    HasFDerivAt (adiabaticCorrector K ω) (adiabaticCorrectorDeriv K DK ω Dω x) x := by
  have hProj : HasFDerivAt (fun y : ℝ × ℝ × ℝ => (y.1, y.2.2)) adiabaticSlowProjection x :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.snd
  have hW : HasFDerivAt (fun y : ℝ × ℝ × ℝ => ω (y.1, y.2.2))
      ((Dω (x.1, x.2.2)).comp adiabaticSlowProjection) x :=
    (hω (x.1, x.2.2)).comp x hProj
  have hInv : HasFDerivAt (fun y : ℝ × ℝ × ℝ => (ω (y.1, y.2.2))⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(ω (x.1, x.2.2) ^ 2)⁻¹)).comp
        ((Dω (x.1, x.2.2)).comp adiabaticSlowProjection)) x :=
    (hasFDerivAt_inv (hω0 (x.1, x.2.2))).comp x hW
  exact ((hK x).fun_mul hInv).fun_neg

/-- **Homological equation.** `Q = −K/ω` solves `DQ (0, ω, 0) = f = −∂θ K`. -/
theorem adiabaticCorrector_homological (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (hω0 : ∀ y, ω y ≠ 0) (x : ℝ × ℝ × ℝ) :
    adiabaticCorrectorDeriv K DK ω Dω x (0, ω (x.1, x.2.2), 0) = adiabaticForcing DK x := by
  have hLine : ((0, ω (x.1, x.2.2), 0) : ℝ × ℝ × ℝ) =
      ω (x.1, x.2.2) • ((0, 1, 0) : ℝ × ℝ × ℝ) := by
    simp
  have hProj : adiabaticSlowProjection ((0, ω (x.1, x.2.2), 0) : ℝ × ℝ × ℝ) = 0 := by
    simp [adiabaticSlowProjection]
  simp only [adiabaticCorrectorDeriv, adiabaticForcing, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, hProj, map_zero, zero_add, smul_eq_mul]
  rw [hLine, map_smul, smul_eq_mul, inv_mul_cancel_left₀ (hω0 (x.1, x.2.2))]
  ring

/-- **First-order adiabatic drift with the constructed corrector.** Along the perturbed flow,
with `Q = −K/ω` bounded by `B` and its slow derivative bounded by `M` on the trajectory, the
action drifts by at most `ε (2B + M T)` up to time `T/ε`. -/
theorem adiabatic_action_drift_of_perturbation
    (z : ℝ → ℝ × ℝ × ℝ) (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    {ε T B M t : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (ht : t ∈ Icc 0 (T / ε))
    (hK : ∀ x, HasFDerivAt K (DK x) x) (hω : ∀ y, HasFDerivAt ω (Dω y) y)
    (hω0 : ∀ y, ω y ≠ 0)
    (hFlow : ∀ u ∈ Icc 0 t, HasDerivAt z
      (ε * adiabaticForcing DK (z u),
        ω ((z u).1, (z u).2.2) + ε * adiabaticFrequencyShift DK (z u), ε) u)
    (hSize : ∀ u ∈ Icc 0 t, |adiabaticCorrector K ω (z u)| ≤ B)
    (hSlow : ∀ u ∈ Icc 0 t, |adiabaticCorrectorDeriv K DK ω Dω (z u)
      (adiabaticForcing DK (z u), adiabaticFrequencyShift DK (z u), 1)| ≤ M) :
    |(z t).1 - (z 0).1| ≤ ε * (2 * B + M * T) :=
  adiabatic_action_drift z (adiabaticForcing DK) (adiabaticFrequencyShift DK) ω
    (adiabaticCorrector K ω) (adiabaticCorrectorDeriv K DK ω Dω) hε hM ht hFlow
    (fun u _ => hasFDerivAt_adiabaticCorrector K DK ω Dω hK hω hω0 (z u))
    (fun u _ => adiabaticCorrector_homological K DK ω Dω hω0 (z u)) hSize hSlow

end Coelestis.ClassicalMechanics

/-!
## CM-23 · Periodic perturbation: the corrector bounds from compactness (CM-23.4)

**What changes against CM-23.3.** There the bounds `|Q| ≤ B` and `|DQ (f, g, 1)| ≤ M` on the
constructed corrector `Q = −K/ω` along the trajectory are hypotheses (`hSize`, `hSlow`). Here
they are derived. If `K` is `2π`-periodic in the angle with continuous derivative `DK`, and
`ω` is nonvanishing with continuous derivative `Dω`, then for every compact slow range `S` of
`(I, s)` there are constants `B` and `M`, fixed before the rate `ε`, the time horizon and the
trajectory, such that every trajectory whose slow projection stays in `S` up to time
`t ≤ T/ε` drifts by at most `ε (2B + M T)`. This is the uniform `O(ε)` statement.

**Proof sketch.** Periodicity of `K` gives periodicity of `DK` by uniqueness of the derivative.
Every point then has a representative with angle in `[0, 2π)` on which `Q` and `DQ (f, g, 1)`
take the same values. These representatives lie in the compact image of `S × [0, 2π]`, where
the continuous functions `Q` and `DQ (f, g, 1)` are bounded. Then apply CM-23.3.

Not covered: that the trajectory stays in the slow range `S` (confinement to the chart is
still a hypothesis), the action-angle chart itself, and separatrix crossing.

Catalogue id: CM-23. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalMechanics

open Set

/-- A perturbation `2π`-periodic in the angle has a `2π`-periodic derivative. -/
theorem adiabaticPerturbationDeriv_periodic (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (hK : ∀ x, HasFDerivAt K (DK x) x)
    (hPeriodic : ∀ I θ s, K (I, θ + 2 * Real.pi, s) = K (I, θ, s)) (I θ s : ℝ) :
    DK (I, θ + 2 * Real.pi, s) = DK (I, θ, s) := by
  set c : ℝ × ℝ × ℝ := (0, 2 * Real.pi, 0)
  set x : ℝ × ℝ × ℝ := (I, θ, s)
  have hShift : HasFDerivAt (fun y : ℝ × ℝ × ℝ => y + c) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).add_const c
  have hComp := (hK (x + c)).comp x hShift
  have hEq : (K ∘ fun y : ℝ × ℝ × ℝ => y + c) = K := by
    funext y
    obtain ⟨a, b, d⟩ := y
    simp [c, hPeriodic]
  rw [hEq] at hComp
  have hU := hComp.unique (hK x)
  have hxc : x + c = (I, θ + 2 * Real.pi, s) := by simp [x, c]
  simpa [hxc] using hU

/-- Angle reduction: every point has a representative with angle in `[0, 2π)` on which the
perturbation and its derivative take the same values. -/
theorem adiabaticPerturbation_reduce (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (hK : ∀ x, HasFDerivAt K (DK x) x)
    (hPeriodic : ∀ I θ s, K (I, θ + 2 * Real.pi, s) = K (I, θ, s)) (x : ℝ × ℝ × ℝ) :
    ∃ θ ∈ Ico 0 (2 * Real.pi), K (x.1, θ, x.2.2) = K x ∧ DK (x.1, θ, x.2.2) = DK x := by
  have hPer : Function.Periodic (fun θ : ℝ => (K (x.1, θ, x.2.2), DK (x.1, θ, x.2.2)))
      (2 * Real.pi) := fun θ => by
    simp only [hPeriodic, adiabaticPerturbationDeriv_periodic K DK hK hPeriodic]
  obtain ⟨θ, hθ, hEq⟩ := hPer.exists_mem_Ico₀ Real.two_pi_pos x.2.1
  refine ⟨θ, hθ, ?_, ?_⟩
  · exact (congrArg Prod.fst hEq).symm
  · exact (congrArg Prod.snd hEq).symm

/-- The slow derivative of the corrector along `(f, g, 1)`, written out. -/
theorem adiabaticCorrectorDeriv_apply (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ)) (x v : ℝ × ℝ × ℝ) :
    adiabaticCorrectorDeriv K DK ω Dω x v =
      -(K x * (Dω (x.1, x.2.2) (v.1, v.2.2) * -(ω (x.1, x.2.2) ^ 2)⁻¹) +
        (ω (x.1, x.2.2))⁻¹ * DK x v) := by
  simp [adiabaticCorrectorDeriv, adiabaticSlowProjection, smul_eq_mul]

/-- **First-order adiabatic invariance with periodic perturbation (CM-23.4).** For
`H₀(I, s) + ε K(I, θ, s)` with `K` continuously differentiable and `2π`-periodic in the angle,
and a continuously differentiable nonvanishing frequency `ω(I, s)`, there are constants
`B` and `M`, depending only on `K`, `ω` and a compact slow range `S`, such that every
trajectory of the perturbed flow whose slow projection `(I, s)` stays in `S` up to time
`t ≤ T/ε` has action drift at most `ε (2B + M T)`. -/
theorem adiabatic_action_drift_of_periodic_perturbation (K : ℝ × ℝ × ℝ → ℝ)
    (DK : ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ →L[ℝ] ℝ)) (ω : ℝ × ℝ → ℝ)
    (Dω : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ))
    (hK : ∀ x, HasFDerivAt K (DK x) x) (hω : ∀ y, HasFDerivAt ω (Dω y) y)
    (hDKCont : Continuous DK) (hDωCont : Continuous Dω) (hω0 : ∀ y, ω y ≠ 0)
    (hPeriodic : ∀ I θ s, K (I, θ + 2 * Real.pi, s) = K (I, θ, s))
    {S : Set (ℝ × ℝ)} (hS : IsCompact S) :
    ∃ B M : ℝ, 0 ≤ M ∧ ∀ (z : ℝ → ℝ × ℝ × ℝ) (ε T t : ℝ), 0 < ε → t ∈ Icc 0 (T / ε) →
      (∀ u ∈ Icc 0 t, HasDerivAt z
        (ε * adiabaticForcing DK (z u),
          ω ((z u).1, (z u).2.2) + ε * adiabaticFrequencyShift DK (z u), ε) u) →
      (∀ u ∈ Icc 0 t, ((z u).1, (z u).2.2) ∈ S) →
      |(z t).1 - (z 0).1| ≤ ε * (2 * B + M * T) := by
  have hKCont : Continuous K := continuous_iff_continuousAt.2 fun x => (hK x).continuousAt
  have hωCont : Continuous ω := continuous_iff_continuousAt.2 fun y => (hω y).continuousAt
  have hSlowCont : Continuous fun x : ℝ × ℝ × ℝ => (x.1, x.2.2) :=
    continuous_fst.prodMk continuous_snd.snd
  set C : Set (ℝ × ℝ × ℝ) :=
    (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.2, p.1.2)) '' (S ×ˢ Icc 0 (2 * Real.pi)) with hCdef
  have hC : IsCompact C := (hS.prod isCompact_Icc).image (by fun_prop)
  have hQCont : Continuous (adiabaticCorrector K ω) := by
    unfold adiabaticCorrector
    exact (hKCont.mul ((hωCont.comp hSlowCont).inv₀ fun x => hω0 _)).neg
  have hRCont : Continuous fun x => adiabaticCorrectorDeriv K DK ω Dω x
      (adiabaticForcing DK x, adiabaticFrequencyShift DK x, 1) := by
    simp only [adiabaticCorrectorDeriv_apply, adiabaticForcing, adiabaticFrequencyShift]
    have hW := hωCont.comp hSlowCont
    have hF : Continuous fun x : ℝ × ℝ × ℝ => DK x (0, 1, 0) := hDKCont.clm_apply continuous_const
    have hG : Continuous fun x : ℝ × ℝ × ℝ => DK x (1, 0, 0) := hDKCont.clm_apply continuous_const
    refine ((hKCont.mul (((hDωCont.comp hSlowCont).clm_apply
      (hF.neg.prodMk continuous_const)).mul ((hW.pow 2).inv₀ fun x => ?_).neg)).add
      ((hW.inv₀ fun x => hω0 _).mul
        (hDKCont.clm_apply (hF.neg.prodMk (hG.prodMk continuous_const))))).neg
    exact pow_ne_zero 2 (hω0 _)
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hQCont.continuousOn
  obtain ⟨M₀, hM₀⟩ := hC.exists_bound_of_continuousOn hRCont.continuousOn
  have hReduce (x : ℝ × ℝ × ℝ) (hx : (x.1, x.2.2) ∈ S) :
      |adiabaticCorrector K ω x| ≤ B ∧
        |adiabaticCorrectorDeriv K DK ω Dω x
          (adiabaticForcing DK x, adiabaticFrequencyShift DK x, 1)| ≤ M₀ := by
    obtain ⟨θ, hθ, hKθ, hDKθ⟩ := adiabaticPerturbation_reduce K DK hK hPeriodic x
    have hyC : ((x.1, θ, x.2.2) : ℝ × ℝ × ℝ) ∈ C :=
      ⟨((x.1, x.2.2), θ), ⟨hx, Ico_subset_Icc_self hθ⟩, rfl⟩
    have hQ := hB _ hyC
    have hR := hM₀ _ hyC
    simp only [Real.norm_eq_abs] at hQ hR
    simp only [adiabaticCorrector, adiabaticCorrectorDeriv_apply, adiabaticForcing,
      adiabaticFrequencyShift, hKθ, hDKθ] at hQ hR ⊢
    exact ⟨hQ, hR⟩
  refine ⟨B, max M₀ 0, le_max_right _ _, ?_⟩
  intro z ε T t hε ht hFlow hStay
  exact adiabatic_action_drift_of_perturbation z K DK ω Dω hε (le_max_right _ _) ht hK hω hω0
    hFlow (fun u hu => (hReduce (z u) (hStay u hu)).1)
    (fun u hu => (hReduce (z u) (hStay u hu)).2.trans (le_max_left _ _))

end Coelestis.ClassicalMechanics
