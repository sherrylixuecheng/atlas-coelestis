import Coelestis.SolidElectronic.EffectiveMassBandLeakage
import Coelestis.SolidElectronic.EffectiveMassBlochOverlap

/-! BS-09 assembly: finite complement leakage plus Bloch-frame overlap control. -/
set_option autoImplicit false
open scoped InnerProductSpace
namespace Coelestis.SolidElectronic
variable {H K : Type*} [Fintype K] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem effective_mass_leakage_with_lipschitz_overlap
    (p : K → ℝ) (ε : ℝ → ℝ) (V : ℝ → ℂ) (u ψ : K → H)
    (hu : ∀ k, ‖u k‖ = 1) {L : NNReal} (hLip : LipschitzWith L (fun x : ℝ => u x))
    (energy g : ℝ) (hg : 0 < g) (A : K → H →ₗ[ℂ] H)
    (hA : ∀ k, (A k).IsSymmetric)
    (hband : ∀ k, A k (u k) = (ε (p k) : ℂ) • u k)
    (hgap : ∀ k (v : H), ⟪u k, v⟫_ℂ = 0 → g * ‖v‖ ≤ ‖A k v - (energy : ℂ) • v‖)
    (hEq : ∀ k, A k (ψ k) + ∑ q, V (p k - p q) • ψ q = (energy : ℂ) • ψ k)
    (k : K) :
    ‖effectiveMassLeakage (u k) (ψ k)‖ ≤
      (∑ q, ‖V (p k - p q)‖ * ‖ψ q‖) / g :=
  (effective_mass_finite_leakage p ε V u ψ hu energy g hg A hA hband hgap hEq k).1
end Coelestis.SolidElectronic
