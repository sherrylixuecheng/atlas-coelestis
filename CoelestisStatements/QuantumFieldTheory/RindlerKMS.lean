import Hilbert6.AQFT.HaagKastler.RegionAlgebra
import Hilbert6.AQFT.HaagKastler.Wedges
import Hilbert6.Operators.Modular.TakesakiKMS

/-!
# Right-wedge KMS temperature from exact boost–modular identification (QF-132)

A positive rescaling of time rescales the KMS strip by the inverse factor.
For a represented right-wedge algebra with a cyclic and separating unit
vector, Takesaki's theorem gives a unit strip for reverse modular time.
Assume that its modular unitaries equal the supplied representation of boosts
of rapidity `-2πt`. Evolution by that representation at rapidity `a * τ`
then has strip width `2π/a` for `a > 0`, in natural units.
The hypotheses do not establish vacuum invariance or covariance of the net
under the supplied representation. Identifying it with the physical geometric
action and deriving free-field mode thermality remain outside this result.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Hilbert6.AQFT Hilbert6.AQFT.HaagKastler Hilbert6.GNS Hilbert6.Modular

/-- Rescale the analytic strip and both boundary correlations by positive time scaling. -/
theorem isKMSState_rescale {A : Type*} [CStarAlgebra A]
    {α : ℝ → A ≃⋆ₐ[ℂ] A} {β k : ℝ} {ω : State A}
    (hk : 0 < k) (hKMS : IsKMSState α β ω) :
    IsKMSState (fun t => α (k * t)) (β / k) ω := by
  sorry

open scoped ComplexConjugate

/-- When the modular unitaries equal the supplied representation of boosts,
the vector state is KMS at inverse time parameter `2π/a`. The automorphisms
in the conclusion are implemented by that representation on wedge observables. -/
theorem rightWedge_kms_of_modular_boost
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    (U : InhomogeneousLorentzGroup →* (H ≃ₗᵢ[ℂ] H))
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    (a : ℝ) (ha : 0 < a)
    (hBoost : ∀ t : ℝ,
      modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t =
        U (wedgeBoost (-(2 * Real.pi * t)))) :
    ∃ α : ℝ → (modularAlgebra (N.regionVonNeumann π rightWedge) ≃⋆ₐ[ℂ]
        modularAlgebra (N.regionVonNeumann π rightWedge)),
      IsOneParameterAut α ∧
      (∀ t x ψ, (α t x : H →L[ℂ] H) ψ =
        U (wedgeBoost (a * t)) ((x : H →L[ℂ] H) (U (wedgeBoost (-(a * t))) ψ))) ∧
      IsKMSState α (2 * Real.pi / a)
        (vectorState (modularAlgebra (N.regionVonNeumann π rightWedge)) Ω hΩ1) := by
  sorry

end Coelestis.QuantumFieldTheory
