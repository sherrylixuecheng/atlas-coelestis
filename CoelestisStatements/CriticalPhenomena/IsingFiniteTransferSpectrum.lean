import CoelestisStatements.CriticalPhenomena.IsingTransferTracePowerSimilarity
import CoelestisStatements.CriticalPhenomena.IsingTransferSymmetric
import CoelestisStatements.CriticalPhenomena.IsingWidthTwoSpectrum
import CoelestisStatements.CriticalPhenomena.IsingParitySector

/-!
# CP-05 · Finite-width transfer-spectrum assembly

Human route: Onsager (1944) and Kaufman's finite transfer-matrix construction,
summarized in https://arxiv.org/pdf/1103.3347.  The diagonalizer is an
explicit hypothesis; this statement does not formalize its construction.
-/

set_option autoImplicit false
open Matrix
open Filter
open scoped BigOperators
open scoped Topology
namespace Coelestis.CriticalPhenomena

theorem ising_trace_power_eq_sum_diagonal_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eigen : ι → ℝ)
    (P Q : Matrix ι ι ℝ)
    (hleft : Q * P = 1) (hright : P * Q = 1)
    (hdiag : Q * A * P = Matrix.diagonal eigen) (n : ℕ) :
    Matrix.trace (A ^ n) = ∑ i, eigen i ^ n := by
  sorry

theorem ising_symmetric_transfer_trace_power_of_kaufman
    (w : ℕ) (K : ℝ) (eigen : (Fin (w + 1) → Bool) → ℝ)
    (P Q : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ)
    (hleft : Q * P = 1) (hright : P * Q = 1)
    (hdiag : Q * isingTransferSymmetric w K * P = Matrix.diagonal eigen)
    (n : ℕ) :
    Matrix.trace (isingTransferSymmetric w K ^ n) = ∑ i, eigen i ^ n := by
  sorry

theorem ising_width_two_parent_spectrum (K : ℝ) :
    (0 < isingWidthTwoRate K ∧
      ∃ v : (Fin 2 → Bool) → ℝ, (∀ a, 0 < v a) ∧
        isingTorusTransfer 1 K *ᵥ v = isingWidthTwoRate K • v) ∧
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition 1 h K) /
      ((h : ℝ) + 1) / 2) atTop (𝓝 (Real.log (isingWidthTwoRate K) / 2)) := by
  sorry

theorem ising_width_two_rate_characteristic (K : ℝ) :
    (isingWidthTwoRate K - (Real.exp (4 * K) + 1)) *
        (isingWidthTwoRate K - (Real.exp (-4 * K) + 1)) = 4 := by
  sorry

theorem ising_width_two_rate_strictly_above_aligned (K : ℝ) :
    Real.exp (4 * K) + 1 < isingWidthTwoRate K := by
  sorry

theorem ising_width_two_rate_strictly_above_opposed (K : ℝ) :
    Real.exp (-4 * K) + 1 < isingWidthTwoRate K := by
  sorry

theorem ising_width_two_rate_unique_above_aligned (K r : ℝ)
    (hA : Real.exp (4 * K) + 1 < r)
    (hpoly : (r - (Real.exp (4 * K) + 1)) *
      (r - (Real.exp (-4 * K) + 1)) = 4) :
    r = isingWidthTwoRate K := by
  sorry

theorem ising_finite_transfer_sector_spectral_assembly
    (w : ℕ) (K : ℝ) (n : ℕ)
    (eigen : (Fin (w + 1) → Bool) → ℝ)
    (P Q : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ)
    (hleft : Q * P = 1) (hright : P * Q = 1)
    (hdiag : Q * isingTransferSymmetric w K * P = Matrix.diagonal eigen) :
    (Matrix.trace ((isingTorusTransfer w K) ^ n) =
      ∑ a, ((isingTorusTransfer w K) ^ n *ᵥ
        (isingEvenProjector (fun b => if b = a then 1 else 0))) a +
      ∑ a, ((isingTorusTransfer w K) ^ n *ᵥ
        (isingOddProjector (fun b => if b = a then 1 else 0))) a) ∧
      Matrix.trace (isingTransferSymmetric w K ^ n) = ∑ i, eigen i ^ n := by
  exact ⟨isingTorusTransfer_power_trace_sector_decomposition w K n,
    ising_symmetric_transfer_trace_power_of_kaufman w K eigen P Q hleft hright hdiag n⟩

theorem ising_trace_power_eq_sector_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eigen : ι → ℝ) (sector : ι → Prop) [DecidablePred sector]
    (P Q : Matrix ι ι ℝ)
    (hleft : Q * P = 1) (hright : P * Q = 1)
    (hdiag : Q * A * P = Matrix.diagonal eigen) (n : ℕ) :
    Matrix.trace (A ^ n) =
      (∑ i, if sector i then eigen i ^ n else 0) +
      (∑ i, if sector i then 0 else eigen i ^ n) := by
  sorry

theorem ising_torus_partition_eq_kaufman_spectrum
    (w h : ℕ) (K : ℝ)
    (eigen : (Fin (w + 1) → Bool) → ℝ)
    (P Q : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ)
    (hleft : P * Q = 1) (hright : Q * P = 1)
    (hdiag : Q * isingTorusTransfer w K * P = Matrix.diagonal eigen) :
    isingTorusPartition w h K = ∑ i, eigen i ^ (h + 1) := by
  sorry

/-- A nonnegative diagonal spectrum gives a nonnegative transfer trace at every
power. This is a direct parent consequence once the finite Kaufman
similarity has been supplied. -/
theorem ising_trace_power_nonnegative_of_nonnegative_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eigen : ι → ℝ)
    (P Q : Matrix ι ι ℝ)
    (hleft : Q * P = 1) (hright : P * Q = 1)
    (hdiag : Q * A * P = Matrix.diagonal eigen) (n : ℕ)
    (hNonnegative : ∀ i, 0 ≤ eigen i) :
    0 ≤ Matrix.trace (A ^ n) := by
  sorry

theorem ising_finite_width_pressure_exists (w : ℕ) (K : ℝ) :
    ∃ p : ℝ,
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
        ((w : ℝ) + 1)) atTop (𝓝 p) := by
  sorry

theorem ising_finite_width_pressure_zero_coupling (w : ℕ) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h 0) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log 2)) := by
  sorry

theorem ising_finite_width_pressure_eq_positive_rate
    (w : ℕ) (K r : ℝ) (v : (Fin (w + 1) → Bool) → ℝ)
    (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (he : isingTorusTransfer w K *ᵥ v = r • v) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  sorry

theorem ising_finite_width_positive_rate_pressure_unique
    (w : ℕ) (K r₁ r₂ : ℝ)
    (v₁ v₂ : (Fin (w + 1) → Bool) → ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hv₁ : ∀ i, 0 < v₁ i) (hv₂ : ∀ i, 0 < v₂ i)
    (he₁ : isingTorusTransfer w K *ᵥ v₁ = r₁ • v₁)
    (he₂ : isingTorusTransfer w K *ᵥ v₂ = r₂ • v₂) :
    Real.log r₁ / ((w : ℝ) + 1) = Real.log r₂ / ((w : ℝ) + 1) := by
  sorry

end Coelestis.CriticalPhenomena
