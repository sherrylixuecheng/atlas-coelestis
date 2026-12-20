import Coelestis.CondensedMatter.BetheAnsatzEigenvector
import Mathlib.LinearAlgebra.Vandermonde

/-!
# CD-04 · Nonvanishing from separated coordinate boxes

For the finite periodic spin-half XXX coordinate ansatz, assume (m^2 le L),
distinct nonzero quasi-momenta, and a nonzero identity-sorted scattering
amplitude. Assign each coordinate its own ordered block of (m) sites.
The tensor product of the Vandermonde inverses extracts the identity term
from the wave values on this box. The winding equations are needed separately
for the eigenvector equation. Singular roots, shorter rings, existence of
roots, and completeness are outside the scope.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped BigOperators

namespace Coelestis.CondensedMatter

/-- Regular distinct quasi-momenta produce a nonzero coordinate Bethe state
on a ring with at least (m^2) sites. -/
theorem bethe_separated_state_ne_zero {L m : ℕ} (hL : m * m ≤ L)
    (z : Fin m → ℂ) (hz : ∀ i, z i ≠ 0) (hDistinct : Function.Injective z)
    (hRegular : ∀ i j, i < j → bethePairNumerator (z i) (z j) ≠ 0) :
    xxxSectorState (L := L) (betheBulkWave z (betheScatteringAmplitude z)) ≠ 0 := by
  classical
  intro hZero
  let base (i : Fin m) : ℕ := i.val * m
  let c := betheScatteringAmplitude z
  let b (σ : Equiv.Perm (Fin m)) : ℂ := c σ * ∏ i, z (σ i) ^ base i
  have hBox (e : Fin m → Fin m) :
      (∑ σ : Equiv.Perm (Fin m), b σ * ∏ i, z (σ i) ^ (e i).val) = 0 := by
    let v (i : Fin m) : ℤ := ((base i + (e i).val : ℕ) : ℤ)
    let s (site : Fin L) : Bool := decide (∃ i, v i = ((site.val : ℕ) : ℤ))
    have hMono : StrictMono v := by
      intro i j hij
      have hBlock := Nat.mul_le_mul_right m (show i.val + 1 ≤ j.val from hij)
      have hDigit := (e i).isLt
      simp only [v, base, Nat.cast_lt]
      rw [Nat.add_mul, one_mul] at hBlock
      omega
    have hLt (i : Fin m) : v i < L := by
      have hBlock := Nat.mul_le_mul_right m (show i.val + 1 ≤ m from i.isLt)
      have hDigit := (e i).isLt
      simp only [v, base, Nat.cast_lt]
      rw [Nat.add_mul, one_mul] at hBlock
      omega
    have hChart := xxx_sector_state_chart (betheBulkWave z c) s v hMono
      (fun i => Int.natCast_nonneg _) hLt (fun site => by simp [s])
    have hWave : betheBulkWave z c v = 0 := by
      have hState : xxxSectorState (betheBulkWave z c) s = 0 := congrFun hZero s
      exact hChart.symm.trans hState
    rw [← hWave]
    unfold betheBulkWave
    apply Finset.sum_congr rfl
    intro σ _
    simp only [v, betheBulkMonomial, zpow_natCast, pow_add, Finset.prod_mul_distrib, b, mul_assoc]
  let V := Matrix.vandermonde z
  have hV : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hDistinct).isUnit
  have hDual (σ : Equiv.Perm (Fin m)) (i : Fin m) :
      (∑ j : Fin m, z (σ i) ^ j.val * V⁻¹ j i) = if σ i = i then 1 else 0 := by
    have hEntry := congrFun (congrFun (Matrix.mul_nonsing_inv V hV) (σ i)) i
    simpa [V, Matrix.mul_apply, Matrix.vandermonde_apply, Matrix.one_apply] using hEntry
  have hSelect (σ : Equiv.Perm (Fin m)) :
      (∏ i : Fin m, if σ i = i then (1 : ℂ) else 0) = if σ = 1 then 1 else 0 := by
    split_ifs with hσ
    · simp [hσ]
    · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
        by_contra! h
        exact hσ (Equiv.ext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hWeighted :
      (∑ e : Fin m → Fin m, (∑ σ : Equiv.Perm (Fin m), b σ * ∏ i, z (σ i) ^ (e i).val)
        * ∏ i, V⁻¹ (e i) i) = 0 := by simp [hBox]
  have hExtract :
      (∑ e : Fin m → Fin m, (∑ σ : Equiv.Perm (Fin m), b σ * ∏ i, z (σ i) ^ (e i).val)
        * ∏ i, V⁻¹ (e i) i) = b 1 := by
    simp only [Finset.sum_mul, mul_assoc, ← Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    calc
      _ = ∑ σ : Equiv.Perm (Fin m), b σ * ∏ i, (∑ j : Fin m, z (σ i) ^ j.val * V⁻¹ j i) := by
        apply Finset.sum_congr rfl
        intro σ _
        rw [Fintype.prod_sum (fun (i j : Fin m) => z (σ i) ^ j.val * V⁻¹ j i), Finset.mul_sum]
      _ = b 1 := by
        simp only [hDual, hSelect, mul_ite, mul_one, mul_zero]
        simp
  have hAmplitude : c 1 ≠ 0 := by
    simp only [c, betheScatteringAmplitude, map_one, Units.val_one, Int.cast_one, one_mul]
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    apply hRegular
    exact (Finset.mem_filter.mp hp).2
  exact (mul_ne_zero hAmplitude (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hz _)))
    (hExtract.symm.trans hWeighted)

end Coelestis.CondensedMatter
