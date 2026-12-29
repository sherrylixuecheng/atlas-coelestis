import CoelestisShared.Graetz.ModeExistence

/-!
# CE-10 · Graetz FirstModeUnique

Shared definitions and their proofs for the radial Graetz problem on the unit interval.
These are extracted from the original Graetz modules so both sides use the same
proofs in the operator, Hilbert basis and inlet-vector constructions.
-/

set_option autoImplicit false
open Set

namespace Coelestis.ChemicalEngineering

def IsGraetzPositiveMode (q : ℝ) (R J : ℝ → ℝ) : Prop :=
  Continuous R ∧ Continuous J ∧ J 0 = 0 ∧ R 1 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < R r) ∧
    ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt R (J r / r) r ∧
      HasDerivAt J (-q * (r * (1 - r ^ 2)) * R r) r

theorem graetz_lagrange_identity_shared (q₁ q₂ r : ℝ) (R₁ J₁ R₂ J₂ : ℝ → ℝ)
    (hR₁ : HasDerivAt R₁ (J₁ r / r) r)
    (hJ₁ : HasDerivAt J₁ (-q₁ * (r * (1 - r ^ 2)) * R₁ r) r)
    (hR₂ : HasDerivAt R₂ (J₂ r / r) r)
    (hJ₂ : HasDerivAt J₂ (-q₂ * (r * (1 - r ^ 2)) * R₂ r) r) :
    HasDerivAt (fun x => R₁ x * J₂ x - R₂ x * J₁ x)
      ((q₁ - q₂) * (r * (1 - r ^ 2) * R₁ r * R₂ r)) r := by
  have h := (hR₁.mul hJ₂).sub (hR₂.mul hJ₁)
  convert h using 1
  ring

end Coelestis.ChemicalEngineering
