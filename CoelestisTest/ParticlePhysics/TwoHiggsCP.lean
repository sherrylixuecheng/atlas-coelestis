import Coelestis.ParticlePhysics.TwoHiggsCP

open Coelestis.ParticlePhysics

open TwoHiggsDoublet
open scoped InnerProductSpace ComplexConjugate

example : potential (0 : PotentialParameters) (⟨0, 0⟩ : TwoHiggsDoublet) =
    potential 0 (⟨0, 0⟩ : TwoHiggsDoublet) :=
  two_higgs_potential_cp_invariant 0 ⟨0, 0⟩ ⟨0, 0⟩
    (by simp) (by simp) (by simp) (by simp) rfl rfl (by simp)

/-- Known answer: with only `m₁₁² = 1` switched on, the potential at `(u, 0)` is `‖u‖²`. -/
example (u : StandardModel.HiggsVec) :
    potential ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ (⟨u, 0⟩ : TwoHiggsDoublet) = ‖u‖ ^ 2 := by
  simp [potential, massTerm, quarticTerm]

/-- Nonzero real couplings, including the CP-sensitive `m₁₂²`, `λ₅`, `λ₆`, `λ₇`. -/
private noncomputable def cpReal : PotentialParameters := ⟨1, 2, 3, 1, 1, 1, 1, -1, 4, 2⟩

private theorem cpReal_m₁₂2 : conj cpReal.m₁₂2 = cpReal.m₁₂2 := by change (3 : ℂ) = 3 <;> rfl
private theorem cpReal_𝓵₅ : conj cpReal.𝓵₅ = cpReal.𝓵₅ := by change conj (-1 : ℂ) = -1; norm_num
private theorem cpReal_𝓵₆ : conj cpReal.𝓵₆ = cpReal.𝓵₆ := by change conj (4 : ℂ) = 4; exact map_ofNat _ 4
private theorem cpReal_𝓵₇ : conj cpReal.𝓵₇ = cpReal.𝓵₇ := by change conj (2 : ℂ) = 2; exact map_ofNat _ 2

/-- PP-31 applied to the doublet pair `(u, i u)` and its CP image `(u, -i u)`, whose
off-diagonal overlaps `⟪u, i u⟫ = i ‖u‖²` and `⟪i u, u⟫ = -i ‖u‖²` are exchanged. -/
example (u : StandardModel.HiggsVec) :
    potential cpReal ⟨u, -(Complex.I • u)⟩ = potential cpReal ⟨u, Complex.I • u⟩ :=
  two_higgs_potential_cp_invariant cpReal ⟨u, Complex.I • u⟩ ⟨u, -(Complex.I • u)⟩
    cpReal_m₁₂2 cpReal_𝓵₅ cpReal_𝓵₆ cpReal_𝓵₇ rfl (norm_neg _)
    (by
      show ⟪u, -(Complex.I • u)⟫_ℂ = ⟪Complex.I • u, u⟫_ℂ
      rw [inner_neg_right, inner_smul_right, inner_smul_left, Complex.conj_I]
      ring)
