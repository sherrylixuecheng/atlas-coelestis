import CoelestisStatements.CriticalPhenomena.MerminWagnerSpinBonds
import CoelestisStatements.CriticalPhenomena.MerminWagnerGibbs

/-!
# CP-11 · Spin sum rule and the exchange Hamiltonian

Sum over a complete unnormalised Fourier system before estimating the
positive transverse intensity. For an arbitrary finite bond list the
double commutator splits into a longitudinal field and weighted exchanges.
The geometry and bounds on the local spin products remain model inputs.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix ComplexConjugate
namespace Coelestis.CriticalPhenomena

variable {V ι K : Type*} [Fintype V] [Fintype ι] [Fintype K]

theorem mw_mode_product_sum [DecidableEq V] (u v : K → V → ℂ) (c : ℂ)
    (h : ∀ i j, ∑ k, u k i * v k j = if i = j then c else 0)
    (Y : V → Matrix ι ι ℂ) :
    ∑ k, mwSpinMode (u k) Y * mwSpinMode (v k) Y = c • ∑ i, Y i * Y i := by
  sorry

theorem mw_spin_parseval [DecidableEq V] (u : K → V → ℂ) (c : ℝ)
    (h : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (c : ℂ) else 0)
    (Y : V → Matrix ι ι ℂ) (hy : ∀ i, (Y i)ᴴ = Y i) :
    ∑ k, ((mwSpinMode (u k) Y)ᴴ * mwSpinMode (u k) Y +
      mwSpinMode (u k) Y * (mwSpinMode (u k) Y)ᴴ) =
      (2 * (c : ℂ)) • ∑ i, Y i * Y i := by
  sorry

theorem mw_intensity_budget [DecidableEq V] (p : ι → ℝ) (u : K → V → ℂ) (c : ℝ)
    (h : ∀ i j, ∑ k, conj (u k i) * u k j = if i = j then (c : ℂ) else 0)
    (Y : V → Matrix ι ι ℂ) (hy : ∀ i, (Y i)ᴴ = Y i) :
    (∑ k, (mwAverage p ((mwSpinMode (u k) Y)ᴴ * mwSpinMode (u k) Y +
      mwSpinMode (u k) Y * (mwSpinMode (u k) Y)ᴴ)).re) =
      2 * c * ∑ i, (mwAverage p (Y i * Y i)).re := by
  sorry

theorem mw_exchange_sum {E : Type*} [Fintype E] (src dst : E → V)
    (J : E → ℝ) (b : ℝ) {X Y Z : V → Matrix ι ι ℂ}
    (s : MWSpinSites X Y Z) (u : V → ℂ) :
    let H := (∑ e, (J e : ℂ) • -(X (src e) * X (dst e) + Y (src e) * Y (dst e) +
      Z (src e) * Z (dst e))) + ∑ i, (b:ℂ) • (-Z i)
    ⁅mwSpinMode u X, ⁅H, (mwSpinMode u X)ᴴ⁆⁆ =
      (∑ e, (J e : ℂ) • (((‖u (src e) - u (dst e)‖ ^ 2 : ℝ) : ℂ) •
        (Y (src e) * Y (dst e) + Z (src e) * Z (dst e)))) +
      ∑ i, (b:ℂ) • (((‖u i‖ ^ 2 : ℝ) : ℂ) • Z i) := by
  sorry

end Coelestis.CriticalPhenomena
