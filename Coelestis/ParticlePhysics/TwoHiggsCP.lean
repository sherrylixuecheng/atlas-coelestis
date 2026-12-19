import Physlib.Particles.BeyondTheStandardModel.TwoHDM.Potential

/-!
# PP-33 · Conventional CP invariance of the real-coefficient 2HDM potential

Conventional CP complex-conjugates the two scalar doublets at the reflected
coordinate. At the level of local invariants it preserves each norm and
exchanges the two off-diagonal inner products. For real m₁₂² and λ₅,λ₆,λ₇,
the imported potential is invariant under this exchange. This is a sufficient
condition for conventional CP symmetry in the chosen basis.
-/

namespace Coelestis.ParticlePhysics

open InnerProductSpace TwoHiggsDoublet
open scoped InnerProductSpace ComplexConjugate

/-- The 2HDM potential is unchanged by conjugating the overlap in a real coupling basis. -/
theorem two_higgs_potential_cp_invariant (P : PotentialParameters) (H G : TwoHiggsDoublet)
    (hm : conj P.m₁₂2 = P.m₁₂2) (h5 : conj P.𝓵₅ = P.𝓵₅)
    (h6 : conj P.𝓵₆ = P.𝓵₆) (h7 : conj P.𝓵₇ = P.𝓵₇)
    (h₁ : ‖G.Φ1‖ = ‖H.Φ1‖) (h₂ : ‖G.Φ2‖ = ‖H.Φ2‖)
    (hCross : ⟪G.Φ1, G.Φ2⟫_ℂ = ⟪H.Φ2, H.Φ1⟫_ℂ) :
    potential P G = potential P H := by
  have hOther : ⟪G.Φ2, G.Φ1⟫_ℂ = ⟪H.Φ1, H.Φ2⟫_ℂ := by
    rw [← inner_conj_symm G.Φ2 G.Φ1, hCross, inner_conj_symm]
  have hNorm : ‖⟪H.Φ2, H.Φ1⟫_ℂ‖ = ‖⟪H.Φ1, H.Φ2⟫_ℂ‖ := by
    rw [← inner_conj_symm H.Φ2 H.Φ1, Complex.norm_conj]
  simp only [potential, massTerm, quarticTerm, h₁, h₂, hCross, hOther, hNorm, hm, h5, h6, h7,
    Complex.add_re]
  ring

end Coelestis.ParticlePhysics
