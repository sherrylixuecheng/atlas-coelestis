import Coelestis.ParticlePhysics.YangMillsGaugeCovariance

/-! PP-01 draft tests. Draft author: Claude Opus 5.6. Unbuilt. -/

set_option autoImplicit false
namespace Coelestis.ParticlePhysics.Test

-- Known answer in the commutative ring ℤ with g = h = 1: a pure-gauge connection A = 0 with
-- symmetric second derivatives has zero curvature.
example (G : Fin 3 → ℤ) :
    ymJetCurvature (ymGaugeConnection 1 1 G 0)
      (ymGaugeConnectionDerivative 1 1 G 0 (fun _ _ => 5) 0) 0 1 = 0 := by
  rw [(ym_curvature_covariant_iff_mixed_eq (1 : ℤ) 1 G 0 (fun _ _ => 5) 0 (by norm_num) 0 1).mpr
    rfl]
  simp [ymJetCurvature]

-- Counterexample to dropping mixed-derivative symmetry: S₀₁ = 1, S₁₀ = 0.
example : ymJetCurvature (ymGaugeConnection (1 : ℤ) 1 0 0)
    (ymGaugeConnectionDerivative 1 1 0 0 (fun i j => if i = 0 ∧ j = 1 then 1 else 0) 0) 0 1 ≠
      1 * ymJetCurvature (0 : Fin 3 → ℤ) 0 0 1 * 1 := by
  intro h
  have hMixed := (ym_curvature_covariant_iff_mixed_eq (1 : ℤ) 1 0 0
    (fun i j => if i = 0 ∧ j = 1 then 1 else 0) 0 (by norm_num) 0 1).mp h
  norm_num at hMixed

end Coelestis.ParticlePhysics.Test
