import Coelestis.CondensedMatter.LSMUniformGapObstruction

/-!
# CD-09 · Parent-level LSM gaplessness dichotomy

The human LSM variational proof gives a direct contradiction between a simple
translation-invariant ground ray and a uniform positive excitation gap.  This
module exposes that dichotomy as the parent-facing theorem.
-/
set_option autoImplicit false
open Filter Set
open scoped Topology BigOperators
namespace Coelestis.CondensedMatter

theorem lsm_parent_gapless_or_ground_nonsimple
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℝ) (hJ : 0 ≤ J)
    (ψ : ∀ k, LSMSiteConfig (N k) → ℂ)
    (hNorm : ∀ k, ∑ σ, ‖ψ k σ‖ ^ 2 = 1)
    (hGround : ∀ k (χ : LSMSiteConfig (N k) → ℂ),
      lsmHeisenbergRingEnergy J (ψ k) * (∑ σ, ‖χ σ‖ ^ 2) ≤
        lsmHeisenbergRingEnergy J χ)
    (hSimple : ∀ k (χ : LSMSiteConfig (N k) → ℂ),
      lsmHeisenbergRingEnergy J χ =
        lsmHeisenbergRingEnergy J (ψ k) * (∑ σ, ‖χ σ‖ ^ 2) →
      ∃ a : ℂ, χ = a • ψ k) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ k, ε ≤ sInf (lsmOrthogonalExcitationCosts J (ψ k)) := by
  rintro ⟨ε, hε, hgap⟩
  exact lsm_no_uniform_positive_gap N hN J hJ ψ hNorm hGround hSimple ε hε hgap

end Coelestis.CondensedMatter
