module

public import AsteroidPairs.CertifiedInitialWindow
public import AsteroidPairs.CartesianRegularity

public section

/-!
# Exclusion Windows with actual mutual Newtonian gravity

This module joins the first-exit/acceleration method to the exact
mutual Newtonian central field of RelativeModel and its tidal and
non-gravitational differential accelerations.

The initial Euclidean ball of radius D is required to remain
geometrically clear of collision by a lower radius rho > 0. This
condition concerns the *fixed certification domain*, not the path.
The first-exit theorem itself then establishes path containment in
that ball from a quantitative initial-state travel budget; neither
noncollision nor tube containment of the path is assumed.

Crucially, central Newtonian gravity contributes to the acceleration
budget but NOT to the angular-momentum/torque budget. That fact is
proved by the exact central-force cross-product cancellation, rather
than by treating the total acceleration as a perturbation.

The time-dependent external differential force must come with a
uniform anchor-norm bound and a genuine Euclidean Lipschitz certificate
on the fixed ball. L remains abstract and Palomar's optional sharp
coefficient is not imported. R058's Cartesian coefficient cannot be
inserted without an explicit norm-correct transport proof.

The solution is already required to exist and satisfy the totalized
Cartesian Newtonian ODE across the specified connecting interval.
The completed exclusion proves that the solution remains in the
nonsingular domain, where this totalized field agrees with the
original model. Shared ODE continuation, admissible uncertainty
families, actual source/NG force envelopes, and real asteroid data
are not proved by this theorem. No R059 is registered here.
-/

open Matrix

namespace AsteroidPairs

/-- On a strictly positive Euclidean clearance rho, the exact
mutual Newtonian acceleration has magnitude at most mu/rho².
This uses the physical Euclidean norm, not the Cartesian sup norm.
The gravitational parameter must be nonnegative. -/
theorem physicalNewtonianAcceleration_norm_le_of_clearance
    (μ ρ : ℝ) (x : PhysicalVec3)
    (hμ : 0 ≤ μ) (hρ : 0 < ρ)
    (hclear : ρ ≤ ‖x‖) :
    ‖physicalNewtonianAcceleration μ x‖ ≤ μ / ρ ^ 2 := by
  have hr : 0 < ‖x‖ := lt_of_lt_of_le hρ hclear
  have hnorm :
      ‖physicalNewtonianAcceleration μ x‖ = μ / ‖x‖ ^ 2 := by
    rw [physicalNewtonianAcceleration_eq_smul, norm_smul, Real.norm_eq_abs]
    rw [abs_div, abs_neg, abs_of_nonneg hμ,
      abs_of_nonneg (pow_nonneg (norm_nonneg x) 3)]
    field_simp [ne_of_gt hr]
  have hsq : ρ ^ 2 ≤ ‖x‖ ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hρ) hclear 2
  rw [hnorm]
  apply (div_le_div_iff₀ (pow_pos hr 2) (pow_pos hρ 2)).2
  exact mul_le_mul_of_nonneg_left hsq hμ

/-- A fixed Euclidean ball at q0 whose center has radius at least
rho + D lies entirely outside the collision sphere of radius rho.
No hypothesis about the trajectory is needed here. -/
theorem euclidean_clearance_from_ball
    (x₀ x : PhysicalVec3) (D ρ : ℝ)
    (hgeom : ρ + D ≤ ‖x₀‖)
    (hdist : dist x x₀ ≤ D) :
    ρ ≤ ‖x‖ := by
  have hdx : ‖x₀ - x‖ ≤ D := by
    calc
      ‖x₀ - x‖ = ‖x - x₀‖ := norm_sub_rev _ _
      _ ≤ D := by simpa only [dist_eq_norm] using hdist
  have htriangle : ‖x₀‖ ≤ ‖x₀ - x‖ + ‖x‖ := by
    calc
      ‖x₀‖ = ‖(x₀ - x) + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖x₀ - x‖ + ‖x‖ := norm_add_le _ _
  linarith only [hgeom, hdx, htriangle]

/-- Initial-data exclusion for the project's actual central
Newtonian acceleration plus differential tidal and NG forces.

Define
  mu = G * (m1 + m2),
  E = A0 + L*D,     B = mu/rho² + E,
  Q = ‖q0‖₂ + D,    T = t1 - t0.

The geometric domain certificate rho + D ≤ ‖q0‖₂, rho > 0
makes the entire fixed ball noncolliding.

The short-time gap (‖v0‖₂ + B*T)*T < D then implies, by the
first-exit theorem, that every point of the trajectory lies in
that ball. The independent angular gap
  R*(‖v0‖₂ + B*T) + Q*E*T < ‖q0 × v0‖₂
excludes r(t) ≤ R throughout the target.

The crucial Q*E*T budget includes ONLY the tidal and differential NG
torques: mutual central gravity cancels exactly, even though its
mu/rho² acceleration is included in B.

The Lipschitz and anchor certificates are for the *actual* external
force expression of RelativeModel, interpreted in physical L².
Only existence and regularity of a solution on the connecting interval
remain as trajectory premises. The statement does not postulate
tube containment, noncollision, or a uniform velocity bound. -/
theorem RelativeModel.euclidean_excludes_close_of_newtonian_initial_certificate
    (p : RelativeModel)
    (q v a : ℝ → Vec3)
    (target : Set ℝ)
    (t₀ t₁ R D ρ A₀ : ℝ) (L : NNReal)
    (htimes : t₀ ≤ t₁)
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hρ : 0 < ρ)
    (hA₀ : 0 ≤ A₀)
    (hgeom : ρ + D ≤ ‖toPhysicalVec3 (q t₀)‖)
    (hcont : Continuous (fun t => toPhysicalVec3 (q t)))
    (hq : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt q (v t) t)
    (hv : ∀ t ∈ Set.Icc t₀ t₁, HasDerivAt v (a t) t)
    (hmodel : ∀ t ∈ Set.Icc t₀ t₁,
      a t = p.cartesianNewtonianField (q t) +
        (p.tidal t (q t) + (p.ngSecond t - p.ngFirst t)))
    (hanchor : ∀ t ∈ Set.Icc t₀ t₁,
      ‖toPhysicalVec3
        (p.tidal t (q t₀) + (p.ngSecond t - p.ngFirst t))‖ ≤ A₀)
    (hL : ∀ t ∈ Set.Icc t₀ t₁,
      LipschitzOnWith L
        (fun x : PhysicalVec3 => toPhysicalVec3
          (p.tidal t (WithLp.ofLp x) + (p.ngSecond t - p.ngFirst t)))
        (Metric.closedBall (toPhysicalVec3 (q t₀)) D))
    (htarget : target ⊆ Set.Icc t₀ t₁)
    (htubeGap :
      (‖toPhysicalVec3 (v t₀)‖ +
          ((p.gravitationalConstant * (p.firstMass + p.secondMass)) /
            ρ ^ 2 + A₀ + (L : ℝ) * D) * (t₁ - t₀)) *
        (t₁ - t₀) < D)
    (hangularGap :
      R * (‖toPhysicalVec3 (v t₀)‖ +
          ((p.gravitationalConstant * (p.firstMass + p.secondMass)) /
            ρ ^ 2 + A₀ + (L : ℝ) * D) * (t₁ - t₀)) +
        ((‖toPhysicalVec3 (q t₀)‖ + D) *
          (A₀ + (L : ℝ) * D)) * (t₁ - t₀) <
        ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖) :
    ∀ t ∈ target, R < ‖toPhysicalVec3 (q t)‖ := by
  let μ : ℝ := p.gravitationalConstant * (p.firstMass + p.secondMass)
  let E : ℝ := A₀ + (L : ℝ) * D
  let B : ℝ := μ / ρ ^ 2 + E
  let Q : ℝ := ‖toPhysicalVec3 (q t₀)‖ + D
  let T : ℝ := t₁ - t₀
  let ext : ℝ → Vec3 → Vec3 :=
    fun t x => p.tidal t x + (p.ngSecond t - p.ngFirst t)
  let F : ℝ → PhysicalVec3 → PhysicalVec3 :=
    fun t x => toPhysicalVec3 (ext t (WithLp.ofLp x))
  have hμ : 0 ≤ μ :=
    mul_nonneg p.gravitationalConstant_nonneg
      (add_nonneg p.firstMass_nonneg p.secondMass_nonneg)
  have hE : 0 ≤ E := by
    dsimp [E]
    exact add_nonneg hA₀ (mul_nonneg (NNReal.coe_nonneg L) hD)
  have hB : 0 ≤ B := by
    dsimp [B]
    exact add_nonneg (div_nonneg hμ (sq_nonneg ρ)) hE
  have hQ : 0 ≤ Q := by
    dsimp [Q]
    exact add_nonneg (norm_nonneg _) hD
  have hT : 0 ≤ T := sub_nonneg.mpr htimes
  have hF : ∀ t ∈ Set.Icc t₀ t₁,
      dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀)) ≤ D →
        ‖toPhysicalVec3 (ext t (q t))‖ ≤ E := by
    intro t ht hdist
    have hball :
        toPhysicalVec3 (q t) ∈
          Metric.closedBall (toPhysicalVec3 (q t₀)) D :=
      Metric.mem_closedBall.mpr hdist
    have hanchor' :
        ‖F t (toPhysicalVec3 (q t₀))‖ ≤ A₀ := by
      simpa only [F, ext, ofLp_toPhysicalVec3] using hanchor t ht
    have hL' :
        LipschitzOnWith L (F t)
          (Metric.closedBall (toPhysicalVec3 (q t₀)) D) := by
      simpa only [F, ext] using hL t ht
    have hcert :=
      physical_force_norm_le_of_lipschitz
        (F t) (toPhysicalVec3 (q t₀)) (toPhysicalVec3 (q t))
        D A₀ L hD hanchor' hL' hball
    simpa only [F, ext, ofLp_toPhysicalVec3, E] using hcert
  have hguarded : ∀ t ∈ Set.Icc t₀ t₁,
      dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀)) ≤ D →
        ‖toPhysicalVec3 (a t)‖ ≤ B := by
    intro t ht hdist
    have hr :
        ρ ≤ ‖toPhysicalVec3 (q t)‖ :=
      euclidean_clearance_from_ball
        (toPhysicalVec3 (q t₀)) (toPhysicalVec3 (q t))
        D ρ hgeom hdist
    have hc :
        ‖toPhysicalVec3 (p.cartesianNewtonianField (q t))‖
          ≤ μ / ρ ^ 2 := by
      rw [p.toPhysicalVec3_cartesianNewtonianField]
      exact physicalNewtonianAcceleration_norm_le_of_clearance
        μ ρ (toPhysicalVec3 (q t)) hμ hρ hr
    have hmodelnorm :
        ‖toPhysicalVec3 (a t)‖ ≤
          ‖toPhysicalVec3 (p.cartesianNewtonianField (q t))‖ +
            ‖toPhysicalVec3 (ext t (q t))‖ := by
      calc
        ‖toPhysicalVec3 (a t)‖ =
            ‖toPhysicalVec3 (p.cartesianNewtonianField (q t)) +
              toPhysicalVec3 (ext t (q t))‖ := by
                rw [hmodel t ht, toPhysicalVec3_add]
        _ ≤ _ := norm_add_le _ _
    have he := hF t ht hdist
    dsimp [B]
    linarith only [hmodelnorm, hc, he]
  have htubeGap' :
      (‖toPhysicalVec3 (v t₀)‖ + B * T) * T < D := by
    simpa only [B, E, μ, T, add_assoc] using htubeGap
  have hstay : ∀ t ∈ Set.Icc t₀ t₁,
      dist (toPhysicalVec3 (q t)) (toPhysicalVec3 (q t₀)) < D :=
    euclidean_tube_invariant_of_guarded_acceleration
      q v a t₀ t₁ D B
      htimes hB hcont hq hv hguarded htubeGap'
  have hacc : ∀ t ∈ Set.Icc t₀ t₁,
      ‖toPhysicalVec3 (a t)‖ ≤ B := by
    intro t ht
    exact hguarded t ht (le_of_lt (hstay t ht))
  have hext : ∀ t ∈ Set.Icc t₀ t₁,
      ‖toPhysicalVec3 (ext t (q t))‖ ≤ E := by
    intro t ht
    exact hF t ht (le_of_lt (hstay t ht))
  have hrad : ∀ t ∈ Set.Icc t₀ t₁,
      ‖toPhysicalVec3 (q t)‖ ≤ Q := by
    intro t ht
    have hdist :
        ‖toPhysicalVec3 (q t) - toPhysicalVec3 (q t₀)‖ ≤ D := by
      simpa only [dist_eq_norm] using (le_of_lt (hstay t ht))
    have htriangle :
        ‖toPhysicalVec3 (q t)‖ ≤
          ‖toPhysicalVec3 (q t) - toPhysicalVec3 (q t₀)‖ +
            ‖toPhysicalVec3 (q t₀)‖ := by
      calc
        ‖toPhysicalVec3 (q t)‖ =
            ‖(toPhysicalVec3 (q t) - toPhysicalVec3 (q t₀)) +
              toPhysicalVec3 (q t₀)‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    dsimp [Q]
    linarith only [hdist, htriangle]
  have hcentral : ∀ t,
      q t ⨯₃ p.cartesianNewtonianField (q t) = 0 := by
    intro t
    rw [p.cartesianNewtonianField_eq_formula]
    exact central_gravity_torque_zero (q t)
      p.gravitationalConstant p.firstMass p.secondMass
      (euclideanRadius (q t))
  have hcross : ∀ t ∈ Set.Icc t₀ t₁,
      q t ⨯₃ a t = q t ⨯₃ ext t (q t) := by
    intro t ht
    rw [hmodel t ht, map_add, hcentral t, zero_add]
  have htorque : ∀ t ∈ Set.Icc t₀ t₁,
      ‖toPhysicalVec3 (q t ⨯₃ ext t (q t))‖ ≤ Q * E := by
    intro t ht
    have hcrossbound :=
      euclidean_cross_norm_le_cartesian (q t) (ext t (q t))
    have hproduct :
        ‖toPhysicalVec3 (q t)‖ *
          ‖toPhysicalVec3 (ext t (q t))‖ ≤ Q * E :=
      mul_le_mul (hrad t ht) (hext t ht) (norm_nonneg _) hQ
    exact le_trans hcrossbound hproduct
  have hK : 0 ≤ Q * E := mul_nonneg hQ hE
  have hhorizon : ∀ t ∈ Set.Icc t₀ t₁, ‖t - t₀‖ ≤ T := by
    intro t ht
    have hnonneg : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
    calc
      ‖t - t₀‖ = t - t₀ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      _ ≤ T := by
        dsimp [T]
        linarith only [ht.2]
  have hangularGap' :
      R * (‖toPhysicalVec3 (v t₀)‖ + B * T) +
        (Q * E) * T < ‖toPhysicalVec3 (q t₀ ⨯₃ v t₀)‖ := by
    simpa only [B, E, Q, μ, T, add_assoc] using hangularGap
  exact euclidean_excludes_close_from_acceleration_and_torque
    q v a (fun t => q t ⨯₃ ext t (q t))
    (Set.Icc t₀ t₁) target t₀ R B (Q * E) T
    hR hB hK hT (convex_Icc t₀ t₁) hq hv hacc
    hcross htorque ⟨le_refl _, htimes⟩ htarget
    hhorizon hangularGap'

end AsteroidPairs
