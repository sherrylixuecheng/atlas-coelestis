import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PP-35 · Hypercharge branches from local anomalies without Yukawa hypotheses

For one Standard Model generation without a right-handed neutrino, q,u,d,l,e
are left-handed hypercharges, so u,d,e are charges of conjugate singlets.
The mixed color, weak and gravitational equations determine d,l,e in terms of
q,u. The cubic U(1) equation factors as q(u+4q)(u−2q)=0. Thus for q≠0 the
quark singlet charges are fixed up to exchange, without imposing Yukawa
charge relations. The q=0 branch remains algebraically distinct.
-/

namespace Coelestis.ParticlePhysics

/-- The four local anomaly equations determine the nonzero-doublet branch up to scale and exchange. -/
theorem sm_hypercharge_local_anomaly_branches (q u d l e : ℚ)
    (hColor : 2 * q + u + d = 0) (hWeak : 3 * q + l = 0)
    (hGrav : 6 * q + 3 * u + 3 * d + 2 * l + e = 0)
    (hCube : 6 * q ^ 3 + 3 * u ^ 3 + 3 * d ^ 3 + 2 * l ^ 3 + e ^ 3 = 0) :
    l = -3 * q ∧ e = 6 * q ∧
      ((q = 0 ∧ d = -u) ∨ (u = -4 * q ∧ d = 2 * q) ∨ (u = 2 * q ∧ d = -4 * q)) := by
  have hl : l = -3 * q := by linarith
  have he : e = 6 * q := by linarith
  have hd : d = -2 * q - u := by linarith
  rw [hl, he, hd] at hCube
  have hf : q * ((u + 4 * q) * (u - 2 * q)) = 0 := by
    linear_combination -(1 / 18 : ℚ) * hCube
  refine ⟨hl, he, ?_⟩
  rcases mul_eq_zero.mp hf with hq | hUD
  · exact Or.inl ⟨hq, by linarith⟩
  rcases mul_eq_zero.mp hUD with hu | hu
  · exact Or.inr (Or.inl ⟨by linarith, by linarith⟩)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith⟩)

end Coelestis.ParticlePhysics
