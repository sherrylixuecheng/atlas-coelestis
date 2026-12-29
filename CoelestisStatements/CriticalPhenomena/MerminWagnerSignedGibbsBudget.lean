import CoelestisStatements.CriticalPhenomena.MerminWagnerSpinSum
import CoelestisStatements.CriticalPhenomena.MerminWagnerOperatorModes

/-!
# CP-11 · Signed-field finite Gibbs infrared budget

On finite quantum spin sites, `σ` gives the source profile. A constant sign
gives the uniform response and alternating signs give the staggered response.
The Gibbs relation holds in a supplied energy basis. Under Fourier
orthogonality, a common local transverse second-moment bound and supplied
positive bounds on the energy double commutators, the signed order parameter
obeys a finite infrared inequality. Taking volume and zero-field limits and
constructing the energy basis and geometric double-commutator bounds are
separate steps.

Mermin and Wagner, Phys. Rev. Lett. 17, 1133 (1966), p. 1134, equations (3)
and (7)–(8), DOI 10.1103/PhysRevLett.17.1133.
-/

set_option autoImplicit false

open Matrix
open scoped Matrix ComplexConjugate

namespace Coelestis.CriticalPhenomena

variable {V ι K : Type*} [Fintype V] [Fintype ι] [Fintype K]
variable {X Y Z : V → Matrix ι ι ℂ}

theorem mw_signed_order_commutator [DecidableEq ι] (s : MWSpinSites X Y Z)
    (σ : V → ℝ) (u : V → ℂ) (hu : ∀ i, ‖u i‖ = 1) :
    ⁅mwSpinMode u X, mwSpinMode (fun i => conj (u i)) (fun i => (σ i : ℂ) • Y i)⁆ =
      Complex.I • ∑ i, (σ i : ℂ) • Z i := by
  sorry

theorem mw_signed_gibbs_budget [DecidableEq V] [DecidableEq ι]
    (s : MWSpinSites X Y Z) (p E : ι → ℝ) (β : ℝ)
    (hβ : 0 < β) (hp : ∀ i, 0 < p i)
    (hgibbs : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (σ : V → ℝ) (hσ : ∀ i, σ i ^ 2 = 1)
    (u : K → V → ℂ) (hu : ∀ k i, ‖u k i‖ = 1)
    (c B : ℝ) (hc : 0 ≤ c)
    (horth : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (c : ℂ) else 0)
    (hherm : ∀ i, (Y i)ᴴ = Y i)
    (hlocal : ∀ i, (mwAverage p (Y i * Y i)).re ≤ B)
    (d : K → ℝ) (hd : ∀ k, 0 < d k)
    (henergy : ∀ k, (mwAverage p ⁅mwSpinMode (u k) X,
      ⁅diagonal (fun i => (E i : ℂ)), (mwSpinMode (u k) X)ᴴ⁆⁆).re ≤ d k) :
    (mwAverage p (∑ i, (σ i : ℂ) • Z i)).re ^ 2 * (∑ k, (d k)⁻¹) ≤
      β * c * Fintype.card V * B := by
  sorry

end Coelestis.CriticalPhenomena
