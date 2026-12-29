import CoelestisStatements.Electromagnetism.BiotSavart

/-!
# EL-17 · Coulomb gauge and vector Poisson equation for the Newton potential of a current

Statements only. `Electromagnetism.BiotSavart` assumes that the Newton vector potential
`A = magnetostaticPotential μ₀ K J` is C² (`hA`), in Coulomb gauge (`hGauge`) and solves the vector
Poisson equation (`hPoisson`). These statements derive each from conditions on the current:
`J` of class C² (C¹ for the gauge), vanishing outside a compact set `K`, and divergence-free
(steady current) for the gauge. The two corollaries restate the global Maxwell equations and the
exterior-loop Ampère law with only these current conditions; the Ampère law still assumes Stokes'
identity (`hStokes`).

Setting: Euclidean three-space with Lebesgue measure, the Newton kernel `‖x - y‖⁻¹`.
Not covered: Stokes' theorem for the spanning surface; currents that are merely continuous or
Hölder continuous.

Catalogue id: EL-17.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Space MeasureTheory Set

/-- `hA` of `magnetostatic_maxwell` from the current: a C² current vanishing outside a compact set
has a C² Newton potential. -/
theorem magnetostaticPotential_contDiff_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) :
    ContDiff ℝ 2 (magnetostaticPotential μ₀ K J) := by
  sorry

/-- `hGauge` of `magnetostatic_maxwell` from the current: the Newton potential of a C¹,
divergence-free current vanishing outside a compact set is in Coulomb gauge. -/
theorem magnetostaticPotential_coulombGauge_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 1 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0) :
    (∇ ⬝ magnetostaticPotential μ₀ K J) = 0 := by
  sorry

/-- `hPoisson` of `magnetostatic_maxwell` from the current: the Newton potential of a C² current
vanishing outside a compact set solves the vector Poisson equation `Δᵥ A = -μ₀ J`. -/
theorem magnetostaticPotential_poisson_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) :
    Δᵥ (magnetostaticPotential μ₀ K J) = fun x => -(μ₀ • J x) := by
  sorry

/-- The local magnetostatic Maxwell equations for the Newton potential of a steady current:
a C², divergence-free current vanishing outside a compact set. The hypotheses `hA`, `hGauge` and
`hPoisson` of `magnetostatic_maxwell` are derived. -/
theorem magnetostatic_maxwell_of_current (μ₀ : ℝ) {K : Set (Space 3)} (hK : IsCompact K)
    {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0) :
    (∇ ⬝ (∇ ⨯ magnetostaticPotential μ₀ K J)) = 0 ∧
      (∇ ⨯ (∇ ⨯ magnetostaticPotential μ₀ K J)) = fun x => μ₀ • J x := by
  sorry

/-- Ampère's circulation law for the Biot–Savart field of a steady current (C², divergence-free,
vanishing outside a compact set), along a loop outside the source region. Only Stokes' identity
for the curl of the potential on the loop and spanning surface is still assumed. -/
theorem magnetostatic_ampere_circulation_of_current (μ₀ : ℝ) {K : Set (Space 3)}
    (hK : IsCompact K) {J : Space 3 → EuclideanSpace ℝ (Fin 3)} (hJ : ContDiff ℝ 2 J)
    (hJ_support : ∀ x ∉ K, J x = 0) (hDiv : (∇ ⬝ J) = 0)
    {base : Space 3} (loop : Path base base) (surface : ℝ → ℝ → Space 3)
    (hLoop : ∀ t : unitInterval, loop t ∉ K)
    (hStokes : curveIntegral
      (fun x => innerSL ℝ (Space.mk ((∇ ⨯ magnetostaticPotential μ₀ K J) x).ofLp)) loop =
      magnetostaticFlux (∇ ⨯ (∇ ⨯ magnetostaticPotential μ₀ K J)) surface) :
    curveIntegral (fun x => innerSL ℝ (Space.mk (biotSavartField μ₀ K J x).ofLp)) loop =
      μ₀ * magnetostaticFlux J surface := by
  sorry

end Coelestis.Electromagnetism
