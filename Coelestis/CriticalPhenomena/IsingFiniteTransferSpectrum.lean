import Coelestis.CriticalPhenomena.IsingTransferTracePowerSimilarity
import Coelestis.CriticalPhenomena.IsingTransferSymmetric
import Coelestis.CriticalPhenomena.IsingWidthTwoSpectrum
import Coelestis.CriticalPhenomena.IsingParitySector
import Coelestis.CriticalPhenomena.IsingStripUnconditional

/-!
# CP-05 · Finite-width transfer-spectrum assembly

Kaufman's finite-row reduction supplies a similarity from the row transfer to a
finite diagonal matrix of transfer eigenvalues.  This file isolates the exact
finite-height consequence needed by the Onsager route: every periodic partition
function is a finite sum of powers of those eigenvalues.  The diagonalization
hypothesis is explicit, so this result does not claim the missing spinor
construction itself.

Reference: Onsager, Phys. Rev. 65 (1944); Kaufman's transfer-matrix
construction as summarized in https://arxiv.org/pdf/1103.3347.
-/

set_option autoImplicit false
open Matrix
open Filter
open scoped BigOperators
open scoped Topology
namespace Coelestis.CriticalPhenomena

/-- A finite transfer matrix with an explicit invertible diagonalization has
its power traces equal to the corresponding spectral power sums. -/
theorem ising_trace_power_eq_sum_diagonal_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eigen : ι → ℝ)
    (P Q : Matrix ι ι ℝ)
    (hleft : Q * P = 1) (hright : P * Q = 1)
    (hdiag : Q * A * P = Matrix.diagonal eigen) (n : ℕ) :
    Matrix.trace (A ^ n) = ∑ i, eigen i ^ n := by
  have hsim : Matrix.trace ((Q * A * P) ^ n) = Matrix.trace (A ^ n) :=
    ising_trace_power_similarity A Q P hright hleft n
  rw [hdiag] at hsim
  have hpow : ∀ m : ℕ, (Matrix.diagonal eigen) ^ m =
      Matrix.diagonal (fun i => eigen i ^ m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ih]
        rw [Matrix.diagonal_mul_diagonal]
        rfl
  rw [hpow n, Matrix.trace_diagonal] at hsim
  exact hsim.symm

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
  rw [ising_trace_power_eq_sum_diagonal_spectrum A eigen P Q hleft hright hdiag n]
  exact Finset.sum_nonneg fun i _ => pow_nonneg (hNonnegative i) n

/-- The same finite spectral assembly for the symmetric Ising row transfer.
The hypothesis is precisely the finite-width Kaufman diagonalization input. -/
theorem ising_symmetric_transfer_trace_power_of_kaufman
    (w : ℕ) (K : ℝ) (eigen : (Fin (w + 1) → Bool) → ℝ)
    (P Q : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ)
    (hleft : Q * P = 1) (hright : P * Q = 1)
    (hdiag : Q * isingTransferSymmetric w K * P = Matrix.diagonal eigen)
    (n : ℕ) :
    Matrix.trace (isingTransferSymmetric w K ^ n) = ∑ i, eigen i ^ n := by
  exact ising_trace_power_eq_sum_diagonal_spectrum
    (isingTransferSymmetric w K) eigen P Q hleft hright hdiag n

/-! The positive-eigenpair route gives an unconditional pressure limit at every
finite cyclic width, even before the Ising-specific spinor diagonalization. -/
theorem ising_finite_width_pressure_exists (w : ℕ) (K : ℝ) :
    ∃ p : ℝ,
      Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
        ((w : ℝ) + 1)) atTop (𝓝 p) := by
  exact ising_strip_pressure_exists w K

theorem ising_finite_width_pressure_zero_coupling (w : ℕ) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h 0) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log 2)) := by
  exact ising_strip_pressure_zero_coupling w

theorem ising_finite_width_pressure_eq_positive_rate
    (w : ℕ) (K r : ℝ) (v : (Fin (w + 1) → Bool) → ℝ)
    (hr : 0 < r) (hv : ∀ i, 0 < v i)
    (he : isingTorusTransfer w K *ᵥ v = r • v) :
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition w h K) / ((h : ℝ) + 1) /
      ((w : ℝ) + 1)) atTop (𝓝 (Real.log r / ((w : ℝ) + 1))) := by
  exact isingStrip_pressure w K r v hr hv he

theorem ising_finite_width_positive_rate_pressure_unique
    (w : ℕ) (K r₁ r₂ : ℝ)
    (v₁ v₂ : (Fin (w + 1) → Bool) → ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hv₁ : ∀ i, 0 < v₁ i) (hv₂ : ∀ i, 0 < v₂ i)
    (he₁ : isingTorusTransfer w K *ᵥ v₁ = r₁ • v₁)
    (he₂ : isingTorusTransfer w K *ᵥ v₂ = r₂ • v₂) :
    Real.log r₁ / ((w : ℝ) + 1) = Real.log r₂ / ((w : ℝ) + 1) := by
  have h₁ := isingStrip_pressure w K r₁ v₁ hr₁ hv₁ he₁
  have h₂ := isingStrip_pressure w K r₂ v₂ hr₂ hv₂ he₂
  exact tendsto_nhds_unique h₁ h₂

theorem ising_width_two_parent_spectrum (K : ℝ) :
    (0 < isingWidthTwoRate K ∧
      ∃ v : (Fin 2 → Bool) → ℝ, (∀ a, 0 < v a) ∧
        isingTorusTransfer 1 K *ᵥ v = isingWidthTwoRate K • v) ∧
    Tendsto (fun h : ℕ => Real.log (isingTorusPartition 1 h K) /
      ((h : ℝ) + 1) / 2) atTop (𝓝 (Real.log (isingWidthTwoRate K) / 2)) := by
  exact ⟨ising_width_two_positive_rate K, ising_width_two_pressure K⟩

theorem ising_width_two_rate_characteristic (K : ℝ) :
    (isingWidthTwoRate K - (Real.exp (4 * K) + 1)) *
        (isingWidthTwoRate K - (Real.exp (-4 * K) + 1)) = 4 := by
  let A := Real.exp (4 * K) + 1
  let D := Real.exp (-4 * K) + 1
  have h₀ : 0 ≤ (A - D) ^ 2 + 16 := by positivity
  have hs := Real.sq_sqrt h₀
  dsimp [isingWidthTwoRate, A, D]
  nlinarith only [hs]

theorem ising_width_two_rate_strictly_above_aligned (K : ℝ) :
    Real.exp (4 * K) + 1 < isingWidthTwoRate K := by
  let A := Real.exp (4 * K) + 1
  let D := Real.exp (-4 * K) + 1
  have h₀ : 0 ≤ (A - D) ^ 2 + 16 := by positivity
  have hs := Real.sq_sqrt h₀
  have hlt : A - D < Real.sqrt ((A - D) ^ 2 + 16) := by
    by_contra! hn
    have h := mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg ((Real.sqrt_nonneg _).trans hn) (Real.sqrt_nonneg ((A - D) ^ 2 + 16)))
    nlinarith only [h, hs]
  dsimp [isingWidthTwoRate, A, D]
  linarith

theorem ising_width_two_rate_strictly_above_opposed (K : ℝ) :
    Real.exp (-4 * K) + 1 < isingWidthTwoRate K := by
  let A := Real.exp (4 * K) + 1
  let D := Real.exp (-4 * K) + 1
  have h₀ : 0 ≤ (A - D) ^ 2 + 16 := by positivity
  have hs := Real.sq_sqrt h₀
  have hlt : D - A < Real.sqrt ((A - D) ^ 2 + 16) := by
    by_contra! hn
    have h := mul_nonneg (sub_nonneg.mpr hn)
      (add_nonneg ((Real.sqrt_nonneg _).trans hn) (Real.sqrt_nonneg ((A - D) ^ 2 + 16)))
    nlinarith only [h, hs]
  dsimp [isingWidthTwoRate, A, D]
  linarith

theorem ising_width_two_rate_unique_above_aligned (K r : ℝ)
    (hA : Real.exp (4 * K) + 1 < r)
    (hpoly : (r - (Real.exp (4 * K) + 1)) *
      (r - (Real.exp (-4 * K) + 1)) = 4) :
    r = isingWidthTwoRate K := by
  let A := Real.exp (4 * K) + 1
  let D := Real.exp (-4 * K) + 1
  have h₀ : 0 ≤ (A - D) ^ 2 + 16 := by positivity
  have hs := Real.sq_sqrt h₀
  have hquad : (2 * r - (A + D)) ^ 2 = (A - D) ^ 2 + 16 := by
    dsimp [A, D] at hpoly ⊢
    nlinarith
  have hsign : 0 < 2 * r - (A + D) := by
    have hlt : A - D < Real.sqrt ((A - D) ^ 2 + 16) := by
      by_contra! hn
      have h := mul_nonneg (sub_nonneg.mpr hn)
        (add_nonneg ((Real.sqrt_nonneg _).trans hn) (Real.sqrt_nonneg ((A - D) ^ 2 + 16)))
      nlinarith only [h, hs]
    dsimp [A, D] at hA ⊢
    nlinarith
  have hroot : 2 * r - (A + D) = Real.sqrt ((A - D) ^ 2 + 16) := by
    apply (sq_eq_sq₀ hsign.le (Real.sqrt_nonneg _)).mp
    calc
      (2 * r - (A + D)) ^ 2 = (A - D) ^ 2 + 16 := hquad
      _ = (Real.sqrt ((A - D) ^ 2 + 16)) ^ 2 := (Real.sq_sqrt h₀).symm
  dsimp [isingWidthTwoRate, A, D]
  nlinarith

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

/-- Conditional Kaufman sector assembly.  If a finite transfer has an explicit
invertible diagonalization and each diagonal mode carries an even/odd sector
label, then every power trace is the sum of the two sector power sums. -/
theorem ising_trace_power_eq_sector_spectrum
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (eigen : ι → ℝ) (sector : ι → Prop) [DecidablePred sector]
    (P Q : Matrix ι ι ℝ)
    (hleft : Q * P = 1) (hright : P * Q = 1)
    (hdiag : Q * A * P = Matrix.diagonal eigen) (n : ℕ) :
    Matrix.trace (A ^ n) =
      (∑ i, if sector i then eigen i ^ n else 0) +
      (∑ i, if sector i then 0 else eigen i ^ n) := by
  have hAll := ising_trace_power_eq_sum_diagonal_spectrum A eigen P Q hleft hright hdiag n
  rw [hAll]
  calc
    ∑ i, eigen i ^ n =
        ∑ i, (if sector i then eigen i ^ n else 0) +
          ∑ i, (if sector i then 0 else eigen i ^ n) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : sector i <;> simp [h]
    _ = _ := by rfl

theorem ising_torus_partition_eq_kaufman_spectrum
    (w h : ℕ) (K : ℝ)
    (eigen : (Fin (w + 1) → Bool) → ℝ)
    (P Q : Matrix (Fin (w + 1) → Bool) (Fin (w + 1) → Bool) ℝ)
    (hleft : P * Q = 1) (hright : Q * P = 1)
    (hdiag : Q * isingTorusTransfer w K * P = Matrix.diagonal eigen) :
    isingTorusPartition w h K = ∑ i, eigen i ^ (h + 1) := by
  rw [isingTorusPartition_eq_trace]
  have hsim := ising_trace_power_similarity
    (isingTorusTransfer w K) Q P hleft hright (h + 1)
  rw [hdiag] at hsim
  have hpow : (Matrix.diagonal eigen) ^ (h + 1) =
      Matrix.diagonal (fun i => eigen i ^ (h + 1)) := by
    exact Matrix.diagonal_pow eigen (h + 1)
  rw [hpow, Matrix.trace_diagonal] at hsim
  exact hsim.symm

end Coelestis.CriticalPhenomena
