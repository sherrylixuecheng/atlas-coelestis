import CoelestisStatements.CondensedMatter.LSMHeisenbergGapLimit

/-! CD-09 · A simple-ground-state sequence cannot have a uniform positive gap. -/
set_option autoImplicit false
open Filter Set
open scoped Topology BigOperators
namespace Coelestis.CondensedMatter

theorem lsm_no_uniform_positive_gap
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℝ) (hJ : 0 ≤ J)
    (ψ : ∀ k, LSMSiteConfig (N k) → ℂ)
    (hNorm : ∀ k, ∑ σ, ‖ψ k σ‖ ^ 2 = 1)
    (hGround : ∀ k (χ : LSMSiteConfig (N k) → ℂ),
      lsmHeisenbergRingEnergy J (ψ k) * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy J χ)
    (hSimple : ∀ k (χ : LSMSiteConfig (N k) → ℂ),
      lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J (ψ k) * (∑ σ, ‖χ σ‖ ^ 2) →
      ∃ a : ℂ, χ = a • ψ k)
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ k, ε ≤ sInf (lsmOrthogonalExcitationCosts J (ψ k))) : False := by
  sorry
end Coelestis.CondensedMatter
