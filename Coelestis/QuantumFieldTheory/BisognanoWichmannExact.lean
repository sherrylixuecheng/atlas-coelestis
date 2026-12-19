import Hilbert6.AQFT.HaagKastler.BisognanoWichmann
import Hilbert6.Operators.Modular.VanDaele

/-!
# Exact Bisognano–Wichmann boosts and wedge duality from explicit hypotheses (QF-140)

Local extension of the imported-partial entry QF-15 (Hilbert6,
`Hilbert6.AQFT.HaagKastler.BisognanoWichmann`). Setting: a Haag–Kastler net on 3+1-dimensional
Minkowski spacetime with a covariant vacuum representation `(π, Ω, U)`
(`IsCovariantVacuumRep`), the right-wedge algebra `R(W_R)` with `Ω` cyclic and separating, and
an involutive reference antiunitary `C` naming the modular objects. Upstream proves that, under
right-wedge modular covariance (MC), `Δ^{it} = Z(t) U(b(-2πt))` with `Z` a strongly continuous
one-parameter group of internal symmetries commuting with translations and boosts.

This file closes the remaining gap under explicitly stated hypotheses.

1. **Exact boost equality.** Assume (MC) and that every strongly continuous one-parameter unitary
   group of internal symmetries commuting with all translations and wedge boosts is trivial
   (`hNoInternalFlow`). Then `Δ_{W_R}^{it} = U(b(-2πt))` for all real `t`. A sufficient condition is
   that the only internal symmetry commuting with translations is the identity.
2. **Converse.** If `Δ_{W_R}^{it} = U(b(-2πt))` and `U` implements the net covariantly, (MC) holds.
   Under `hNoInternalFlow`, (MC) is therefore equivalent to the exact equality.
3. **Every wedge.** The exact right-wedge equality transports to `Δ_{gW_R}^{it} = U(b_g(-2πt))`,
   with `b_g(s) = g b(s) g⁻¹`.
4. **Wedge duality.** If the right-wedge modular conjugation maps `R(W_R)` into the left-wedge
   algebra `R(W_L)`, then `R(W_L) = R(W_R)'`, `R(W_R) = R(W_L)'` and `J R(W_R) J = R(W_L)`. The
   proof uses Tomita's theorem and wedge locality.

Not covered: the triviality of internal flows is an assumption. It fails for theories with a
connected global gauge group, where Brunetti–Guido–Longo remove the defect by cohomological
arguments. The geometric action of `J` on `R(W_R)` (the CPT half of Bisognano–Wichmann) is an
assumption. Wedge duality is not derived from the exact boost equality alone, which would need
Takesaki's invariant-subalgebra theorem. The Wightman scalar-field theorem is not addressed.

Proof sketch: (1) instantiate the hypothesis with the upstream defect `Z(t)`, which
`wedgeModularDefect_properties` and `bisognanoWichmann_internal` show to be such a flow, so
`Z(t) = 1` and `Δ^{it} = Z(t) U(b(-2πt)) = U(b(-2πt))`. (2) Rewrite the modular unitary as the
boost and apply covariance of local algebras (`lieConj_image_localVonNeumann`). (3) Combine
upstream modular covariance `U(g) Δ_{W_R}^{it} U(g)⁻¹ = Δ_{gW_R}^{it}` with the group law of `U`.
(4) Locality gives `R(W_L) ⊆ R(W_R)'`, Tomita gives `R(W_R)' = J R(W_R) J ⊆ R(W_L)`, and the
bicommutant property of `R(W_R)` gives the second equality.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

open Hilbert6 Hilbert6.AQFT Hilbert6.AQFT.HaagKastler Hilbert6.Modular
open scoped Pointwise
open Hilbert6.Spectral.Stone (IsOneParameterUnitaryGroup IsStronglyContinuous)

/-- The conjugate `V a V⁻¹` of a bounded operator `a` by a unitary `V`. -/
local notation "conj[" V "] " a =>
  ContinuousLinearMap.comp (LinearIsometry.toContinuousLinearMap
    (LinearIsometryEquiv.toLinearIsometry V))
    (ContinuousLinearMap.comp a (LinearIsometry.toContinuousLinearMap
      (LinearIsometryEquiv.toLinearIsometry (LinearIsometryEquiv.symm V))))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Exact Bisognano–Wichmann for the right wedge: under right-wedge modular covariance and the
absence of nontrivial strongly continuous internal flows commuting with translations and wedge
boosts, `Δ_{W_R}^{it} = U(b(-2πt))` for every real `t`. -/
theorem modularFlow_eq_boost_of_noInternalFlow
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}
    (hRep : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hMC : N.IsWedgeModularCovariant π hΩ C hC)
    (hNoInternalFlow : ∀ X : ℝ → (H ≃ₗᵢ[ℂ] H), IsOneParameterUnitaryGroup X →
      IsStronglyContinuous X → (∀ t, N.IsInternalSymmetry π Ω (X t)) →
      (∀ (t : ℝ) (a : SpacetimeModel) (ψ : H),
        X t (U (translationSub a) ψ) = U (translationSub a) (X t ψ)) →
      (∀ (t s : ℝ) (ψ : H), X t (U (wedgeBoost s) ψ) = U (wedgeBoost s) (X t ψ)) →
      ∀ t, X t = LinearIsometryEquiv.refl ℂ H) :
    ∀ t : ℝ,
      modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t =
        U (wedgeBoost (-(2 * Real.pi * t))) := by
  obtain ⟨hBW, -⟩ := hRep.bisognanoWichmann_internal hΩ C hC hMC
  obtain ⟨hGrp, hCont, -, hProps⟩ := hRep.wedgeModularDefect_properties hΩ C hC
  have hZ := hNoInternalFlow (N.wedgeModularDefect π U hΩ C hC) hGrp hCont
    (fun t => (hBW t).2.1) (fun t => (hBW t).2.2) (fun t => (hProps t).2.2.2)
  intro t
  refine LinearIsometryEquiv.ext fun ψ => ?_
  exact ((hBW t).1 ψ).trans
    (congrArg (fun Y : H ≃ₗᵢ[ℂ] H => Y (U (wedgeBoost (-(2 * Real.pi * t))) ψ)) (hZ t))

/-- Exact Bisognano–Wichmann for the right wedge when the only internal symmetry commuting with
all translations is the identity. -/
theorem modularFlow_eq_boost_of_noInternalSymmetry
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}
    (hRep : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hMC : N.IsWedgeModularCovariant π hΩ C hC)
    (hNoInternal : ∀ X : H ≃ₗᵢ[ℂ] H, N.IsInternalSymmetry π Ω X →
      (∀ (a : SpacetimeModel) (ψ : H), X (U (translationSub a) ψ) = U (translationSub a) (X ψ)) →
      X = LinearIsometryEquiv.refl ℂ H) :
    ∀ t : ℝ,
      modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t =
        U (wedgeBoost (-(2 * Real.pi * t))) := by
  exact modularFlow_eq_boost_of_noInternalFlow hRep hΩ C hC hMC
    fun X _ _ hInt hTr _ t => hNoInternal (X t) (hInt t) (hTr t)

/-- Converse: if the right-wedge modular unitaries are the boosts `U(b(-2πt))` and `U` implements
the net covariantly, right-wedge modular covariance holds. -/
theorem wedgeModularCovariant_of_modularFlow_eq_boost
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    (U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H))
    (hCov : ∀ (g : InhomogeneousLorentzGroup) (a : N.quasilocal.carrier) (x : H),
      U g (π a ((U g).symm x)) = π (N.action g a) x)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hBoost : ∀ t : ℝ,
      modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t =
        U (wedgeBoost (-(2 * Real.pi * t)))) :
    N.IsWedgeModularCovariant π hΩ C hC := by
  intro t B hB
  rw [hBoost t]
  have hfun : (fun a : H →L[ℂ] H => conj[U (wedgeBoost (-(2 * Real.pi * t)))] a) =
      Hilbert6.lieConj (U (wedgeBoost (-(2 * Real.pi * t)))) := by
    funext a; ext x; simp
  rw [hfun]
  exact N.lieConj_image_localVonNeumann π (U (wedgeBoost (-(2 * Real.pi * t))))
    (wedgeBoost (-(2 * Real.pi * t))) hB (hCov _)

/-- Under the no-internal-flow hypothesis, right-wedge modular covariance is equivalent to the
exact equality `Δ_{W_R}^{it} = U(b(-2πt))`. -/
theorem wedgeModularCovariant_iff_modularFlow_eq_boost
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}
    (hRep : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hNoInternalFlow : ∀ X : ℝ → (H ≃ₗᵢ[ℂ] H), IsOneParameterUnitaryGroup X →
      IsStronglyContinuous X → (∀ t, N.IsInternalSymmetry π Ω (X t)) →
      (∀ (t : ℝ) (a : SpacetimeModel) (ψ : H),
        X t (U (translationSub a) ψ) = U (translationSub a) (X t ψ)) →
      (∀ (t s : ℝ) (ψ : H), X t (U (wedgeBoost s) ψ) = U (wedgeBoost s) (X t ψ)) →
      ∀ t, X t = LinearIsometryEquiv.refl ℂ H) :
    N.IsWedgeModularCovariant π hΩ C hC ↔
      ∀ t : ℝ,
        modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t =
          U (wedgeBoost (-(2 * Real.pi * t))) := by
  exact ⟨fun hMC => modularFlow_eq_boost_of_noInternalFlow hRep hΩ C hC hMC hNoInternalFlow,
    wedgeModularCovariant_of_modularFlow_eq_boost U hRep.covariant hΩ C hC⟩

/-- The exact right-wedge equality transports to every wedge `g W_R`:
`Δ_{gW_R}^{it} = U(b_g(-2πt))` with `b_g(s) = g b(s) g⁻¹`. -/
theorem modularFlow_eq_boostAlong_of_eq_boost
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    {U : InhomogeneousLorentzGroup → (H ≃ₗᵢ[ℂ] H)}
    (hRep : N.IsCovariantVacuumRep π Ω U)
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (g : InhomogeneousLorentzGroup)
    (hΩg : IsCyclicSeparatingVector (N.regionVonNeumann π (g • rightWedge)) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hBoost : ∀ t : ℝ,
      modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC t =
        U (wedgeBoost (-(2 * Real.pi * t)))) :
    ∀ t : ℝ,
      modularUnitaryGroup (N.regionVonNeumann_isVonNeumannSet π (g • rightWedge)).2 hΩg C hC t =
        U (wedgeBoostAlong g (-(2 * Real.pi * t))) := by
  obtain ⟨-, -, -, hU, -⟩ := hRep.wedge_modular_covariance (W := rightWedge)
    ⟨1, (one_smul _ _).symm⟩ g hΩ hΩg C C hC hC
  have hinv : ∀ x, U g⁻¹ x = (U g).symm x := fun x => by
    apply (U g).injective
    rw [LinearIsometryEquiv.apply_symm_apply, ← LinearIsometryEquiv.trans_apply, ← hRep.map_mul,
      mul_inv_cancel, hRep.map_one]
    rfl
  intro t
  refine LinearIsometryEquiv.ext fun ψ => ?_
  have hmul : U (wedgeBoostAlong g (-(2 * Real.pi * t))) ψ =
      U g (U (wedgeBoost (-(2 * Real.pi * t))) (U g⁻¹ ψ)) := by
    rw [wedgeBoostAlong, hRep.map_mul g⁻¹ (g * wedgeBoost (-(2 * Real.pi * t))),
      hRep.map_mul (wedgeBoost (-(2 * Real.pi * t))) g, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.trans_apply]
  rw [← hU t ψ, hBoost t, hmul, hinv]

/-- Wedge duality from the geometric action of the right-wedge modular conjugation: if
`J R(W_R) J ⊆ R(W_L)`, then `R(W_L) = R(W_R)'`, `R(W_R) = R(W_L)'` and `J R(W_R) J = R(W_L)`. -/
theorem wedgeDuality_of_modularConjugation_subset
    {N : HaagKastlerNet} {π : N.quasilocal.carrier →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H}
    (hΩ : IsCyclicSeparatingVector (N.regionVonNeumann π rightWedge) Ω)
    (C : H ≃ₗᵢ⋆[ℂ] H) (hC : ∀ x, C (C x) = x)
    (hJGeom : (fun x => modularConjugationConj
        (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC x) ''
          N.regionVonNeumann π rightWedge ⊆ N.regionVonNeumann π leftWedge) :
    N.regionVonNeumann π leftWedge = Set.centralizer (N.regionVonNeumann π rightWedge) ∧
      N.regionVonNeumann π rightWedge = Set.centralizer (N.regionVonNeumann π leftWedge) ∧
      (fun x => modularConjugationConj
        (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC x) ''
          N.regionVonNeumann π rightWedge = N.regionVonNeumann π leftWedge := by
  have hT := (tomita_theorem (N.regionVonNeumann_isVonNeumannSet π rightWedge).2 hΩ C hC).1
  have hLoc : N.regionVonNeumann π leftWedge ⊆
      Set.centralizer (N.regionVonNeumann π rightWedge) := fun x hx => by
    rw [Set.mem_centralizer_iff]
    intro y hy
    exact ((N.regionVonNeumann_oppositeWedge_subset_centralizer π).2 hy x hx).symm
  have hL : N.regionVonNeumann π leftWedge = Set.centralizer (N.regionVonNeumann π rightWedge) :=
    subset_antisymm hLoc (by rw [← hT]; exact hJGeom)
  refine ⟨hL, ?_, ?_⟩
  · rw [hL, (N.regionVonNeumann_isVonNeumannSet π rightWedge).2.2]
  · rw [hT]
    exact hL.symm

end Coelestis.QuantumFieldTheory
