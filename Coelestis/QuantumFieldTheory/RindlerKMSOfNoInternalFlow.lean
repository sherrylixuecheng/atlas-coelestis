import Coelestis.QuantumFieldTheory.RindlerKMS
import Coelestis.QuantumFieldTheory.BisognanoWichmannExact

/-!
# Right-wedge KMS temperature from the no-internal-flow form of Bisognano–Wichmann (QF-142)

Composition of QF-140 and QF-132. Setting: a Haag–Kastler net on 3+1-dimensional Minkowski
spacetime with a covariant vacuum representation `(π, Ω, U)` (`IsCovariantVacuumRep`), a unit
vacuum vector `Ω` cyclic and separating for the right-wedge algebra `R(W_R)`, and an involutive
reference antiunitary `C` naming the modular objects. Assume right-wedge modular covariance and
that every strongly continuous one-parameter group of internal symmetries commuting with all
translations and wedge boosts is trivial. QF-140 then gives `Δ_{W_R}^{it} = U(b(-2πt))`; QF-132
turns that exact identification into the KMS condition for the boost flow
`x ↦ U(b(aτ)) x U(b(-aτ))` on `R(W_R)` at inverse temperature `2π/a` for `a > 0`, in natural
units (the Unruh temperature `a/2π` of the uniformly accelerated observer).

Conventions agree between the two inputs: both use Hilbert6 `modularUnitaryGroup` for `Δ^{it}`,
the same `wedgeBoost` rapidity `-(2πt)`, and the same `regionVonNeumann π rightWedge`. QF-132
takes `U` as a monoid homomorphism; here it is assembled from `IsCovariantVacuumRep.map_one` and
`map_mul`.

Not covered: the no-internal-flow and modular-covariance hypotheses are assumptions (see QF-140);
free-field mode thermality and detector response (QF-24) are not addressed.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Hilbert6 Hilbert6.AQFT Hilbert6.AQFT.HaagKastler Hilbert6.GNS Hilbert6.Modular
open Hilbert6.Spectral.Stone (IsOneParameterUnitaryGroup IsStronglyContinuous)

set_option maxHeartbeats 800000 in
/-- Right-wedge KMS at inverse proper-time temperature `2π/a` under the QF-140 hypotheses: for a
covariant vacuum representation with right-wedge modular covariance and no nontrivial internal
flow commuting with translations and wedge boosts, the unit vacuum state on `R(W_R)` is KMS for
the boost flow `x ↦ U(b(aτ)) x U(b(-aτ))` at inverse temperature `2π/a`, `a > 0`. -/
theorem rightWedge_kms_of_noInternalFlow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}
    (hRep : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x) (hΩ1 : ‖Ω‖ = 1)
    (hMC : N.IsWedgeModularCovariant π hΩ C hC)
    (hNoInternalFlow : ∀ X : ℝ → (H ≃ₗᵢ[ℂ] H), IsOneParameterUnitaryGroup X →
      IsStronglyContinuous X → (∀ t, N.IsInternalSymmetry π Ω (X t)) →
      (∀ (t : ℝ) (a : SpacetimeModel) (ψ : H),
        X t (U (translationSub a) ψ) = U (translationSub a) (X t ψ)) →
      (∀ (t s : ℝ) (ψ : H), X t (U (wedgeBoost s) ψ) = U (wedgeBoost s) (X t ψ)) →
      ∀ t, X t = LinearIsometryEquiv.refl ℂ H)
    (a : ℝ) (ha : 0 < a) :
    ∃ α : ℝ → (modularAlgebra (N.regionVonNeumann π rightWedge) ≃⋆ₐ[ℂ]
        modularAlgebra (N.regionVonNeumann π rightWedge)),
      IsOneParameterAut α ∧
      (∀ t x ψ, (α t x : H →L[ℂ] H) ψ =
        U (wedgeBoost (a * t)) ((x : H →L[ℂ] H) (U (wedgeBoost (-(a * t))) ψ))) ∧
      IsKMSState α (2 * Real.pi / a)
        (vectorState (modularAlgebra (N.regionVonNeumann π rightWedge)) Ω hΩ1) := by
  let Uhom : InhomogeneousLorentzGroup →* (H ≃ₗᵢ[ℂ] H) :=
    { toFun := U
      map_one' := hRep.map_one
      map_mul' := fun g h => hRep.map_mul h g }
  exact rightWedge_kms_of_modular_boost Uhom hΩ C hC hΩ1 a ha
    (modularFlow_eq_boost_of_noInternalFlow hRep hΩ C hC hMC hNoInternalFlow)

end Coelestis.QuantumFieldTheory
