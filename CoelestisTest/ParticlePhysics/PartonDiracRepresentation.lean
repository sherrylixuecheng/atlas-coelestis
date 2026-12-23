import Coelestis.ParticlePhysics.PartonDiracRepresentation

set_option autoImplicit false
namespace Coelestis.ParticlePhysics

open scoped Lorentz.Vector

example : partonSlash (0 : Lorentz.Vector) = 0 := by
  simp [partonSlash]


example : Matrix.trace (partonSlash (0 : Lorentz.Vector) * partonSlash 0) = 0 := by
  simp [partonSlash]

/-! Non-zero momenta: a timelike `v = 3 e₀` (`v² = 9`) and a spacelike `w = e₁` (`w² = −1`),
orthogonal to each other. -/

private noncomputable def vT : Lorentz.Vector := (3 : ℝ) • Lorentz.Vector.basis (Sum.inl 0)
private noncomputable def wS : Lorentz.Vector := Lorentz.Vector.basis (Sum.inr 0)

private lemma vT_sq : ⟪vT, vT⟫ₘ = 9 := by
  rw [vT, Lorentz.Vector.minkowskiProduct_smul_self]
  simp
  norm_num

private lemma wS_sq : ⟪wS, wS⟫ₘ = -1 := by
  simp [wS]

private lemma vT_wS : ⟪vT, wS⟫ₘ = 0 := by
  simp [vT, wS]

private lemma wS_vT : ⟪wS, vT⟫ₘ = 0 := by
  simp [vT, wS]

/-- Known answer: `v̸ v̸ + v̸ v̸ = 2 v² = 18`. -/
example : partonSlash vT * partonSlash vT + partonSlash vT * partonSlash vT = (18 : ℂ) • 1 := by
  rw [parton_slash_anticomm, vT_sq]
  norm_num

/-- Orthogonal momenta anticommute. -/
example : partonSlash vT * partonSlash wS + partonSlash wS * partonSlash vT = 0 := by
  rw [parton_slash_anticomm, vT_wS]
  simp

/-- Known answer: `tr(v̸ w̸ v̸ w̸) = 4(0 − v² w² + 0) = 36`. -/
example : Matrix.trace (partonSlash vT * partonSlash wS * partonSlash vT * partonSlash wS) = 36 := by
  rw [parton_dirac_current_trace, vT_wS, wS_vT, vT_sq, wS_sq]
  push_cast
  norm_num

end Coelestis.ParticlePhysics
