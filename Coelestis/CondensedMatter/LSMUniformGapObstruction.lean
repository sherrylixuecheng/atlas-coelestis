import Coelestis.CondensedMatter.LSMHeisenbergGapLimit

/-!
# CD-09 · No uniform positive gap along simple finite Heisenberg rings

The finite-ring variational-gap limit rules out a size-independent positive
spectral gap when the normalized ground ray is simple along an unbounded
sequence of half-filled spin-one-half rings. The spectral assumptions remain
explicit inputs.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology BigOperators

namespace Coelestis.CondensedMatter

theorem lsm_no_uniform_positive_gap
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop) (J : ℝ) (hJ : 0 ≤ J)
    (ψ : ∀ k, LSMSiteConfig (N k) → ℂ)
    (hNorm : ∀ k, ∑ σ, ‖ψ k σ‖ ^ 2 = 1)
    (hGround : ∀ k (χ : LSMSiteConfig (N k) → ℂ),
      lsmHeisenbergRingEnergy J (ψ k) * (∑ σ, ‖χ σ‖ ^ 2) ≤
        lsmHeisenbergRingEnergy J χ)
    (hSimple : ∀ k (χ : LSMSiteConfig (N k) → ℂ),
      lsmHeisenbergRingEnergy J χ =
        lsmHeisenbergRingEnergy J (ψ k) * (∑ σ, ‖χ σ‖ ^ 2) →
      ∃ a : ℂ, χ = a • ψ k)
    (ε : ℝ) (hε : 0 < ε)
    (hgap : ∀ k, ε ≤ sInf (lsmOrthogonalExcitationCosts J (ψ k))) : False := by
  have ht := lsm_simple_ring_excitation_infimum_tendsto N hN J hJ ψ hNorm hGround hSimple
  have hev : ∀ᶠ k in atTop,
      sInf (lsmOrthogonalExcitationCosts J (ψ k)) < ε :=
    (tendsto_order.1 ht).2 ε hε
  rcases (eventually_atTop.1 hev) with ⟨k, hk⟩
  exact (not_lt_of_ge (hgap k)) (hk k le_rfl)

end Coelestis.CondensedMatter
