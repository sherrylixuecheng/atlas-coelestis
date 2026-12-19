import Coelestis.QuantumFieldTheory.HaagSmearedFieldEquation

/-! QF-08 · A scalar model with a nonzero field and a nontrivial residual
test map. Scalar multiplication gives a dense vacuum orbit. -/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

private def scalarField (f : ℂ × ℂ) : (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] ℂ :=
  f.1 • (⊤ : Submodule ℂ ℂ).subtype

private def scalarResidual (f : ℂ × ℂ) : ℂ × ℂ := (0, f.2)

private def scalarVacuum : (⊤ : Submodule ℂ ℂ) := ⟨1, by simp⟩

example : scalarField (2, 3) scalarVacuum = 2 := by
  simp [scalarField, scalarVacuum, smul_eq_mul]

example (f : ℂ × ℂ) (x : (⊤ : Submodule ℂ ℂ)) :
    scalarField (scalarResidual f) x = 0 := by
  let φref : (ℂ × ℂ) → ℂ →ₗ[ℂ] ℂ := fun f => f.1 • LinearMap.id
  let orbit : ℂ → (⊤ : Submodule ℂ ℂ) →ₗ[ℂ] (⊤ : Submodule ℂ ℂ) :=
    fun z => z • LinearMap.id
  let act : ℂ → ℂ →ₗ[ℂ] ℂ := fun z => z • LinearMap.id
  have hDense : DenseRange (fun a => ((orbit a scalarVacuum : (⊤ : Submodule ℂ ℂ)) : ℂ)) :=
    Function.Surjective.denseRange (fun y => ⟨y, by simp [orbit, scalarVacuum, smul_eq_mul]⟩)
  have hClosed (g : ℂ × ℂ) :
      (⟨⊤, scalarField (scalarResidual g)⟩ : ℂ →ₗ.[ℂ] ℂ).IsClosed := by
    unfold LinearPMap.IsClosed
    suffices he : (↑(LinearPMap.graph (⟨⊤, scalarField (scalarResidual g)⟩ :
        ℂ →ₗ.[ℂ] ℂ)) : Set (ℂ × ℂ)) = Prod.snd ⁻¹' {0} by
      rw [he]
      exact isClosed_singleton.preimage continuous_snd
    ext p
    rcases p with ⟨a, b⟩
    change (a, b) ∈ (⟨⊤, scalarField (scalarResidual g)⟩ : ℂ →ₗ.[ℂ] ℂ).graph ↔ _
    rw [LinearPMap.mem_graph_iff]
    change (∃ y : (⊤ : Submodule ℂ ℂ), (y : ℂ) = a ∧
      scalarField (scalarResidual g) y = b) ↔ b ∈ ({0} : Set ℂ)
    constructor
    · rintro ⟨_, _, hb⟩
      simpa [scalarField, scalarResidual, eq_comm] using hb
    · intro hb
      have hb0 : b = 0 := by simpa only [Set.mem_singleton_iff] using hb
      exact ⟨⟨a, by simp⟩, rfl, by simp [scalarField, scalarResidual, hb0]⟩
  exact haag_field_equation_of_two_point ⊤ scalarVacuum 1 scalarResidual scalarField φref
    orbit act hDense (fun _ => rfl) (fun _ => by simp [φref, scalarResidual])
    (fun _ _ _ => by simp [scalarField, scalarResidual, act])
    (fun g => (hClosed g).isClosable) f x

end Coelestis.QuantumFieldTheory
