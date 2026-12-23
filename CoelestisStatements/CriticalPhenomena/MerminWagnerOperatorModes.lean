import CoelestisStatements.CriticalPhenomena.MerminWagnerGibbs
import CoelestisStatements.CriticalPhenomena.MerminWagnerSquareInfrared
import CoelestisStatements.CriticalPhenomena.MerminWagnerLineFixedField

/-!
# CP-11 · From finite Gibbs operators to a volume-uniform infrared bound

Use a common commutator lower bound, the dispersion upper bound on
the double commutator, and a total transverse intensity budget. These
three model estimates must still be verified for a spin Hamiltonian.
All operators and weights below are in an energy eigenbasis.
-/

set_option autoImplicit false
open Matrix
open scoped Matrix
namespace Coelestis.CriticalPhenomena

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mw_gibbs_mode (p E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 < p i) (hβ : 0 < β)
    (h : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (A C : Matrix ι ι ℂ) (m d : ℝ) (hd : 0 < d)
    (hc : |m| ≤ ‖mwAverage p ⁅C,A⁆‖)
    (he : (mwAverage p ⁅C, ⁅diagonal (fun i => (E i : ℂ)), Cᴴ⁆⁆).re ≤ d) :
    m^2 * d⁻¹ ≤ β/2 * (mwAverage p (Aᴴ * A + A * Aᴴ)).re := by
  sorry

theorem mw_gibbs_square (p E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 < p i) (hβ : 0 < β)
    (h : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (A C : ℕ → ℕ → Matrix ι ι ℂ) (N : ℕ) (m q b K : ℝ)
    (hb : 0 < b)
    (hc : ∀ n ∈ Finset.Icc 1 N, ∀ j ∈ Finset.range n,
      |m| ≤ ‖mwAverage p ⁅C n j,A n j⁆‖)
    (he : ∀ n ∈ Finset.Icc 1 N, ∀ j ∈ Finset.range n,
      (mwAverage p ⁅C n j, ⁅diagonal (fun i => (E i : ℂ)), (C n j)ᴴ⁆⁆).re ≤
        b + 2 * (1 - Real.cos (q*n)) + 2 * (1 - Real.cos (q*j)))
    (hs : q^2 * (∑ n ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range n,
      (mwAverage p ((A n j)ᴴ * A n j + A n j * (A n j)ᴴ)).re) ≤ K) :
    m^2 * (q^2 * merminWagnerSquareModes N q b) ≤ β/2 * K := by
  sorry

theorem mw_gibbs_line (p E : ι → ℝ) (β : ℝ)
    (hp : ∀ i, 0 < p i) (hβ : 0 < β)
    (h : ∀ i j, Real.log (p i / p j) = β * (E j - E i))
    (A C : ℕ → Matrix ι ι ℂ) (N : ℕ) (m q b K : ℝ)
    (hq : 0 < q) (hb : 0 < b) (hf : q ≤ Real.sqrt b / 2) (hu : Real.sqrt b ≤ q*N)
    (hc : ∀ n ∈ Finset.Icc 1 N, |m| ≤ ‖mwAverage p ⁅C n,A n⁆‖)
    (he : ∀ n ∈ Finset.Icc 1 N,
      (mwAverage p ⁅C n, ⁅diagonal (fun i => (E i : ℂ)), (C n)ᴴ⁆⁆).re ≤
        b + 2 * (1 - Real.cos (q*n)))
    (hs : q * (∑ n ∈ Finset.Icc 1 N,
      (mwAverage p ((A n)ᴴ * A n + A n * (A n)ᴴ)).re) ≤ K) :
    m^2 ≤ 4 * (β/2 * K) * Real.sqrt b := by
  sorry

end Coelestis.CriticalPhenomena
