module

public import AsteroidPairs.GuardedFirstExit

public section

/-!
# Exclusion Windows: a bootstrapped initial-data force certificate

The result below composes:
  (1) a fixed-ball Lipschitz certificate L (explicitly proved at each time),
  (2) a uniform force-at-anchor bound A₀,
  (3) the first-exit theorem deriving rather than assuming tube invariance,
  (4) the previously verified angular-momentum exclusion inequality.

In contrast to CertifiedForceWindow, NO tube-invariance hypothesis
appears in this theorem. The acceleration and torque bounds on the
*entire connecting interval* are a consequence of first exit.

The price is an independently checkable short-horizon tube gap:
  (‖v₀‖₂ + (A₀ + L*D)*T)*T < D.
The angular gap then excludes separation below R.

This is conditional on a differentiable, globally continuous relative
trajectory already being defined across the interval and obeying the
specified equation of motion. Such an ODE continuation theorem, a
physical Newtonian/NG force certificate, uncertainty coverage, and a
real asteroid-pair application remain future tasks.

The Euclidean Lipschitz certificate is NOT silently identified with
R058's Cartesian coefficient or Palomar's optional sharp coefficient.
This is not a new numbered research result or R059.
-/

open Matrix

namespace AsteroidPairs

/-- Exclusion from initial velocity/angular momentum and a certified
time-uniform force field on a fixed physical Euclidean ball, with no
assumption that the trajectory stays in the ball.

Let T = t₁ - t₀, B = A₀ + L*D, and Q = ‖q(t₀)‖₂ + D.

Hypothesis 1: (‖v(t₀)‖₂ + B*T)*T < D.
This forces the path to remain in the ball by a first-exit argument.

Hypothesis 2:
  R*(‖v(t₀)‖₂ + B*T) + Q*B*T < ‖q(t₀) × v(t₀)‖₂.
This then excludes all separations at or below R on the target
window, even if the target is disjoint from the initial epoch.

No a priori uniform speed bound, uniform torque bound along a
pre-certified trajectory, or tube-invariance assumption is required.
A solution already existing on the connecting interval is required. -/
theorem euclidean_excludes_close_of_initial_force_certificate
    (F : ℝ → PhysicalVec3 → PhysicalVec3)
    (q v a : ℝ → Vec3)
    (target : Set ℝ)
    (t₀ t₁ R D A₀ : ℝ) (L : NNReal)
    (htimes : t₀ ≤ t₁)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hA₀ : 0 ≤ A₀)
    (hcont : Continuous (fun t => toPhysicalVec3 (q t)))
    (hq : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt v (a t) t)
    (hmodel : ∀ t ∈ Set.Icc t₀ t₁,
      toPhysicalVec3 (a t) = F t (toPhysicalVec3 (q t)))
    (hanchor : ∀ t ∈ Set.Icc t₀ t₁,
      ‖F t (toPhysicalVec3 (q t₀))‖ ≤ A₀)
    (hL : ∀ t ∈ Set.Icc t₀ t₁,
      LipschitzOnWith L (F t)
        (Metric.closedBall (toPhysicalVec3 (q t₀)) D))
    (htarget : target ⊆ Set.Icc t₀ t₁)
    (htubeGap :
      (‖toPhysicalVec3 (v t₀)‖ +
          (A₀ + (L : ℝ) * D) * (t₁ - t₀)) *
        (t₁ - t₀) < D)
    (hangularGap :
      R * (‖toPhysicalVec3 (v t₀)‖ +
          (A₀ + (L : ℝ) * D) * (t₁ - t₀)) +
        ((‖toPhysicalVec3 (q t₀)‖ + D) *
          (A₀ + (L : ℝ) * D)) * (t₁ - t₀) <
        ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖) :
    ∀ t ∈ target, R < ‖toPhysicalVec3 (q t)‖ := by
  let T : ℝ := t₁ - t₀
  let B : ℝ := A₀ + (L : ℝ) * D
  have hT : 0 ≤ T := sub_nonneg.mpr htimes
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg hA₀ (mul_nonneg (NNReal.coe_nonneg L) hD)
  have hguarded : ∀ t ∈ Set.Icc t₀ t₁,
      dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀)) ≤ D →
        ‖toPhysicalVec3 (a t)‖ ≤ B := by
    intro t ht hdist
    have hball :
        toPhysicalVec3 (q t) ∈
          Metric.closedBall (toPhysicalVec3 (q t₀)) D :=
      Metric.mem_closedBall.mpr hdist
    have hforce :=
      physical_force_norm_le_of_lipschitz
        (F t) (toPhysicalVec3 (q t₀)) (toPhysicalVec3 (q t))
        D A₀ L hD (hanchor t ht) (hL t ht) hball
    calc
      ‖toPhysicalVec3 (a t)‖ =
          ‖F t (toPhysicalVec3 (q t))‖ := by rw [hmodel t ht]
      _ ≤ B := hforce
  have hstay : ∀ t ∈ Set.Icc t₀ t₁,
      dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀)) < D :=
    euclidean_tube_invariant_of_guarded_acceleration
      q v a t₀ t₁ D B
      htimes hB hcont hq hv hguarded htubeGap
  have hhorizon : ∀ t ∈ Set.Icc t₀ t₁, ‖t - t₀‖ ≤ T := by
    intro t ht
    have hnonneg : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    calc
      ‖t - t₀‖ = t - t₀ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ ≤ T := by
        dsimp [T]
        linarith only [ht.2]
  exact euclidean_excludes_close_of_certified_force_tube
    F q v a (Set.Icc t₀ t₁) target
    t₀ R D A₀ T L hR hD hA₀ hT
    (convex_Icc t₀ t₁)
    hq hv hmodel hanchor hL
    (fun t ht => le_of_lt (hstay t ht))
    ⟨le_refl _, htimes⟩ htarget hhorizon hangularGap

end AsteroidPairs
