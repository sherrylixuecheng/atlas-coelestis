import Coelestis.ClassicalMechanics.LagrangeDAlembert

/-!
# CM-04 · Tests for Lagrange's equations from d'Alembert's principle

Model: one bead (`N = 1`) of mass `2` on a straight wire that slides along its own direction
`e = (1, 0, 0)` with unit speed, so `r(q, t) = (q₀ + t) e` with one generalised coordinate
(`k = 1`). The constraint is time dependent (rheonomic).

1. **The hypotheses can hold together** (the statements are not vacuous): `r` and the uniform
   motion `q(t) = c t` are `C²` and the zero potential is differentiable, so
   `dAlembert_iff_eulerLagrange` applies; with no applied force, the uniform motion satisfies
   d'Alembert's principle, and therefore Lagrange's equations (`dAlembert_iff_lagrange`).
2. **Known answers**: `∂r/∂q₀ = e`; the velocity is `ṙ(q, q̇, t) = (q̇₀ + 1) e`; the kinetic energy
   is `T = ½ · 2 · (q̇₀ + 1)² = (q̇₀ + 1)²`; and `∂T/∂q̇₀ = 2 (q̇₀ + 1)`, the momentum of the bead in
   the lab frame along `e`.
-/

open scoped InnerProductSpace

namespace Coelestis.ClassicalMechanics.LagrangeTest

open Coelestis.ClassicalMechanics

private noncomputable def e : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1

/-- The bead on a uniformly sliding wire, `r(q, t) = (q₀ + t) e`. -/
private noncomputable def wire : Fin 1 → (Fin 1 → ℝ) → ℝ → EuclideanSpace ℝ (Fin 3) :=
  fun _ q t => (q 0 + t) • e

private theorem norm_e : ‖e‖ = 1 := by simp [e]

private theorem wire_contDiff (i : Fin 1) :
    ContDiff ℝ 2 (fun p : (Fin 1 → ℝ) × ℝ => wire i p.1 p.2) := by
  unfold wire
  fun_prop

private theorem hasFDerivAt_wire_q (q : Fin 1 → ℝ) (t : ℝ) :
    HasFDerivAt (fun q' => wire 0 q' t)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).smulRight e) q := by
  have := ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) q).add_const t).smul_const e
  exact this

private theorem hasDerivAt_wire_t (q : Fin 1 → ℝ) (t : ℝ) :
    HasDerivAt (fun t' => wire 0 q t') e t := by
  simpa [wire] using ((hasDerivAt_id t).const_add (q 0)).smul_const e

/-- Test 2: `∂r/∂q₀ = e`. -/
private theorem wire_constraintTangent (q : Fin 1 → ℝ) (t : ℝ) :
    constraintTangent wire 0 q t 0 = e := by
  rw [constraintTangent, (hasFDerivAt_wire_q q t).fderiv]
  simp

/-- Test 2: `ṙ(q, q̇, t) = (q̇₀ + 1) e`. -/
private theorem wire_velocity (q qdot : Fin 1 → ℝ) (t : ℝ) :
    constrainedVelocity wire 0 q qdot t = (qdot 0 + 1) • e := by
  rw [constrainedVelocity, (hasFDerivAt_wire_q q t).fderiv, (hasDerivAt_wire_t q t).deriv]
  simp [add_smul]

/-- Test 2: `T = ½ · 2 · (q̇₀ + 1)² = (q̇₀ + 1)²`. -/
private theorem wire_kineticEnergy (q qdot : Fin 1 → ℝ) (t : ℝ) :
    constrainedKineticEnergy (fun _ => 2) wire q qdot t = (qdot 0 + 1) ^ 2 := by
  simp [constrainedKineticEnergy, wire_velocity, norm_smul, norm_e]

/-- Test 2: `∂T/∂q̇₀ = 2 (q̇₀ + 1)`, using `∂ṙ/∂q̇ = ∂r/∂q` inside the proof of the library. -/
private theorem wire_momentum (q qdot : Fin 1 → ℝ) (t : ℝ) :
    partialQDot (constrainedKineticEnergy (fun _ => 2) wire) q qdot t 0 = 2 * (qdot 0 + 1) := by
  have h : HasDerivAt (fun x : ℝ => (x + 1) ^ 2) (2 * (qdot 0 + 1)) (qdot 0) := by
    simpa using ((hasDerivAt_id (qdot 0)).add_const 1).fun_pow 2
  have hF := h.comp_hasFDerivAt (f := fun qd' : Fin 1 → ℝ => qd' 0) qdot
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) qdot)
  simp only [partialQDot, wire_kineticEnergy]
  rw [show (fun qd' : Fin 1 → ℝ => (qd' 0 + 1) ^ 2) = (fun x : ℝ => (x + 1) ^ 2) ∘
    (fun qd' : Fin 1 → ℝ => qd' 0) from rfl, hF.fderiv]
  simp

/-- The uniform motion `q(t) = c t` on the wire. -/
private def uniform (c : ℝ) : ℝ → Fin 1 → ℝ := fun s _ => c * s

private theorem uniform_contDiff (c : ℝ) : ContDiff ℝ 2 (uniform c) := by
  unfold uniform
  fun_prop

/-- Test 1: the hypotheses of `dAlembert_iff_eulerLagrange` hold together (bead on the sliding
wire, uniform motion, zero potential). -/
private theorem wire_hypotheses (c t : ℝ) :
    DAlembertPrinciple (fun _ => 2) wire
        (fun i => -particleGradient (fun _ _ => 0) (fun i => wire i (uniform c t) t) t i)
        (uniform c) t ↔
      EulerLagrangeEquations (constrainedLagrangian (fun _ => 2) wire (fun _ _ => 0))
        (uniform c) t :=
  dAlembert_iff_eulerLagrange wire_contDiff (uniform_contDiff c) (differentiableAt_const _)

/-- Test 1: with no applied force, the uniform motion has zero acceleration and satisfies
d'Alembert's principle, hence (by the theorem) Lagrange's equations. -/
private theorem wire_uniform_lagrange (c t : ℝ) :
    LagrangeEquations (fun _ => 2) wire (fun _ => 0) (uniform c) t := by
  have hpos : deriv (fun s => wire 0 (uniform c s) s) = fun _ => (c + 1) • e := by
    funext s
    have : HasDerivAt (fun s => wire 0 (uniform c s) s) ((c + 1) • e) s := by
      have := (((hasDerivAt_id s).const_mul c).add (hasDerivAt_id s)).smul_const e
      simpa [wire, uniform] using this
    exact this.deriv
  have hdA : DAlembertPrinciple (fun _ => 2) wire (fun _ => 0) (uniform c) t := by
    intro j
    simp [hpos]
  exact (dAlembert_iff_lagrange wire_contDiff (uniform_contDiff c) _ t).mp hdA

end Coelestis.ClassicalMechanics.LagrangeTest
