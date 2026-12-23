import Coelestis.ParticlePhysics.PionWeylTrace
import Coelestis.ParticlePhysics.PionPhaseJacobian

/-!
# PP-16 · Normalized tree-level leptonic pion width

Use the left-handed time-current Weyl spin density in the pion rest frame.
The chiral-current normalization gives 2 G_F² f_π² times the Weyl trace
contraction. Integrate the spin-summed amplitude against the radial shell
Jacobian and dφ dcos θ, with two-body factor (2π)⁻² and initial flux 1/(2M).
This yields G_F² f_π² M m² (1−m²/M²)²/(8π) with a massless neutrino.
The weak effective vertex and the Weyl spin-density prescription are inputs.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace Coelestis.ParticlePhysics

/-- The rest-frame squared matrix element in the effective weak-current
and Weyl spin-density convention. -/
noncomputable def pionWeakAmplitudeSq (G f M E p x y z : ℝ) : ℝ :=
  2 * G ^ 2 * f ^ 2 * (((M : ℂ) ^ 2 *
    Matrix.trace (pionWeylBlock E x y z * pionWeylBlock p (-x) (-y) (-z))).re)

/-- Full angular integration of the Weyl spin-summed rest-frame decay rate. -/
theorem pion_leptonic_normalized_width (G f M m p : ℝ) (hM : 0 < M) (hp : 0 < p)
    (hShell : pionRadialEnergy m p = M) (x y z : ℝ → ℝ → ℝ)
    (hk : ∀ a b, (x a b) ^ 2 + (y a b) ^ 2 + (z a b) ^ 2 = p ^ 2) :
    let E := Real.sqrt (m ^ 2 + p ^ 2)
    let D := deriv (pionRadialEnergy m) p
    (1 / (2 * M)) * (∫ a in Icc (-1 : ℝ) 1, ∫ b in Icc (0 : ℝ) (2 * Real.pi),
      pionWeakAmplitudeSq G f M E p (x a b) (y a b) (z a b) *
        (p ^ 2 / (4 * E * p) / D) / (2 * Real.pi) ^ 2) =
      G ^ 2 * f ^ 2 * M * m ^ 2 * (1 - m ^ 2 / M ^ 2) ^ 2 / (8 * Real.pi) := by
  let E := Real.sqrt (m ^ 2 + p ^ 2)
  have hE : E + p = M := hShell
  have hEsq : E ^ 2 = p ^ 2 + m ^ 2 := by
    simpa [E, add_comm] using Real.sq_sqrt (show 0 ≤ m ^ 2 + p ^ 2 by positivity)
  obtain ⟨hDeriv, hJac⟩ := pion_radial_shell M m p hM hp hShell
  have hAmp (a b : ℝ) : pionWeakAmplitudeSq G f M E p (x a b) (y a b) (z a b) =
      2 * G ^ 2 * f ^ 2 * (2 * M * p * m ^ 2) := by
    unfold pionWeakAmplitudeSq
    rw [pion_weyl_helicity M m E p (x a b) (y a b) (z a b) hE hEsq (hk a b)]
    simp only [Complex.ofReal_re]
  have hpEq := pion_radial_shell_root M m p hM hShell
  dsimp only [E] at hAmp
  dsimp only
  simp only [hDeriv.deriv, hJac, hAmp, setIntegral_const, smul_eq_mul,
    Real.volume_real_Icc_of_le (show (0 : ℝ) ≤ 2 * Real.pi by positivity),
    Real.volume_real_Icc_of_le (show (-1 : ℝ) ≤ 1 by norm_num), sub_zero]
  rw [hpEq]
  field_simp [hM.ne', Real.pi_ne_zero]
  <;> ring

end Coelestis.ParticlePhysics
