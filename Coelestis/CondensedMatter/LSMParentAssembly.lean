import Coelestis.CondensedMatter.LSMHeisenbergRingDichotomy
set_option autoImplicit false
open Set Metric WithLp
open scoped BigOperators
namespace Coelestis.CondensedMatter
/-- Human reference: Lieb and Schultz--Mattis, Ann. Phys. 16 (1961),
407--466, https://doi.org/10.1016/0003-4916(61)90115-4.  This assembly is
the formal finite spin-half Heisenberg-ring dichotomy: a non-simple ground ray
or an orthogonal excitation with the explicit O(1/N) variational bound. -/
theorem lsm_parent_finite_ring_assembly {n : ℕ} (hn : 0 < n) (J : ℝ) (hJ : 0 ≤ J) :
    ∃ ψ : LSMSiteConfig n → ℂ, (∑ σ, ‖ψ σ‖ ^ 2) = 1 ∧
      (∀ χ : LSMSiteConfig n → ℂ, lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ≤
        lsmHeisenbergRingEnergy J χ) ∧
      ((∃ χ : LSMSiteConfig n → ℂ,
        lsmHeisenbergRingEnergy J χ = lsmHeisenbergRingEnergy J ψ * (∑ σ, ‖χ σ‖ ^ 2) ∧
        ∀ a : ℂ, χ ≠ a • ψ) ∨
       (∃ χ : LSMSiteConfig n → ℂ, (∑ σ, ‖χ σ‖ ^ 2) = 1 ∧
        (∑ σ, star (ψ σ) * χ σ) = 0 ∧
        lsmHeisenbergRingEnergy J χ - lsmHeisenbergRingEnergy J ψ ≤
          J * (2 * Real.pi ^ 2 / ((n + 1 : ℕ) : ℝ)))) := by
  exact lsm_heisenberg_ring_dichotomy hn J hJ
end Coelestis.CondensedMatter
