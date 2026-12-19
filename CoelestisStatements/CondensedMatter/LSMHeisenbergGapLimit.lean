import CoelestisStatements.CondensedMatter.LSMHeisenbergGroundSelection

/-!
# CD-09 · Thermodynamic variational-gap limit for spin one half

Restrict the finite-ring Rayleigh form to normalized vectors orthogonal
to a normalized ground vector. On any family of rings with simple ground
rays, these excitation sets are nonempty and their infima converge to
zero as the sizes tend to infinity. In particular the finite spin-one-half
Heisenberg rings cannot have both simple ground rays and a uniform
positive gap along an unbounded-size sequence.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology BigOperators

namespace Coelestis.CondensedMatter

def lsmOrthogonalExcitationCosts {n : ℕ} (J : ℝ) (ψ : LSMSiteConfig n → ℂ) : Set ℝ :=
  {g | ∃ χ : LSMSiteConfig n → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
    (∑ σ, star (ψ σ) * χ σ) = 0 ∧
    g = lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ}

theorem lsm_simple_ring_excitation_infimum_bound {n : ℕ} (hn : 0 < n) (J : ℝ) (hJ : 0 ≤ J)
    (ψ : LSMSiteConfig n → ℂ) (hNorm : ∑ σ, ‖ψ σ‖ ^ 2 = 1)
    (hGround : ∀ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy J χ)
    (hSimple : ∀ χ : LSMSiteConfig n → ℂ,
      lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) →
      ∃ a : ℂ, χ = a • ψ) :
    (lsmOrthogonalExcitationCosts J ψ).Nonempty ∧
      0 ≤ sInf (lsmOrthogonalExcitationCosts J ψ) ∧
      sInf (lsmOrthogonalExcitationCosts J ψ) ≤ J * (2 * Real.pi ^ 2 / ((n + 1 : ℕ) : ℝ)) := by
  sorry

theorem lsm_simple_ring_excitation_infimum_tendsto (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop) (J : ℝ) (hJ : 0 ≤ J)
    (ψ : ∀ k, LSMSiteConfig (N k) → ℂ)
    (hNorm : ∀ k, ∑ σ, ‖ψ k σ‖ ^ 2 = 1)
    (hGround : ∀ k (χ : LSMSiteConfig (N k) → ℂ),
      lsmHeisenbergRingEnergy J (ψ k) * (∑ σ, ‖χ σ‖ ^ 2) ≤ lsmHeisenbergRingEnergy J χ)
    (hSimple : ∀ k (χ : LSMSiteConfig (N k) → ℂ),
      lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J (ψ k) * (∑ σ, ‖χ σ‖ ^ 2) →
      ∃ a : ℂ, χ = a • ψ k) :
    Tendsto (fun k => sInf (lsmOrthogonalExcitationCosts J (ψ k))) atTop (𝓝 0) := by
  sorry

end Coelestis.CondensedMatter
