import Coelestis.Astrophysics.KillingOrbitSection
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.StdBasis

/-! AC-36.1 flat coordinate checks for the rank and regularity of the translation section. -/

set_option autoImplicit false

noncomputable section

namespace Coelestis.Astrophysics

open Lightlike.SpaceForm

private abbrev Spacetime := ℝ × (Fin 3 → ℝ)

/-- Time and the three coordinate translations have the required rank in the flat model. -/
example : Module.finrank ℝ Spacetime = 4 ∧ LinearIndependent ℝ
    (Sum.elim (fun _ : Unit => ((1, 0) : Spacetime))
      (fun i : Fin 3 => ((0, Pi.single i 1) : Spacetime))) := by
  constructor
  · rw [Module.finrank_prod, Module.finrank_pi]
    simp
  · convert ((Module.Basis.singleton Unit ℝ).prod (Pi.basisFun ℝ (Fin 3))).linearIndependent using 1
    funext i
    cases i <;> simp [Module.Basis.prod_apply, Pi.basisFun_apply]

/-- The exact flat orbit projection restricts to the identity chart. -/
example :
    let Φ : ℝ × (Idx → ℝ) → Spacetime := fun p => (p.1, p.2 ∘ Sum.inl)
    let F : Spacetime → Spacetime := fun p => Φ (p.1, Sum.elim p.2 (fun _ => 0))
    ContDiffAt ℝ 1 F 0 ∧ fderiv ℝ F 0 = ContinuousLinearMap.id ℝ Spacetime := by
  dsimp only
  have hIdentity :
      (fun p : Spacetime => (p.1, Sum.elim p.2 (fun _ : Fin 3 × Fin 3 => (0 : ℝ)) ∘ Sum.inl)) =
        id := by
    funext p
    rfl
  rw [hIdentity]
  exact ⟨contDiffAt_id, (hasFDerivAt_id (0 : Spacetime)).fderiv⟩

end Coelestis.Astrophysics
