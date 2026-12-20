import CoelestisStatements.CondensedMatter.LSMTwistMomentum
import CoelestisStatements.CondensedMatter.LSMTwistEnergy
import Mathlib

/-!
# CD-09 · Configuration-space spin exchange under the LSM twist

For an oriented nearest-neighbour exchange, the down spin moves one site
forward. At the last bond the exponent drops by the chain length minus
one, giving the same phase when the twist is periodic. This identifies
the actual configuration-space phase of a hopping term and bounds the
oriented exchange expectations on a normalized wavefunction.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

theorem lsm_exchange_phase_forward {n : ℕ} (z : ℂ) (hper : z ^ (n + 1) = 1)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (hnext : j.val = i.val + 1 ∨ (i.val = n ∧ j.val = 0))
    (σ τ : Fin (n + 1) → Bool) (hσi : σ i = true) (hσj : σ j = false)
    (hτi : τ i = false) (hτj : τ j = true)
    (hrest : ∀ k, k ≠ i → k ≠ j → τ k = σ k) :
    lsmTwistPhase z τ = z * lsmTwistPhase z σ := by
  let W (s : Fin (n + 1) → Bool) (k : Fin (n + 1)) : ℕ :=
    k.val * (if s k then 1 else 0)
  let R : Finset (Fin (n + 1)) := (Finset.univ.erase i).erase j
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hs (s : Fin (n + 1) → Bool) :
      (∑ k, W s k) = (∑ k ∈ R, W s k) + W s j + W s i := by
    rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hR : (∑ k ∈ R, W τ k) = ∑ k ∈ R, W σ k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hh := Finset.mem_erase.mp hk
    simp only [W, hrest k (Finset.mem_erase.mp hh.2).1 hh.1]
  change z ^ (∑ k, W τ k) = z * z ^ (∑ k, W σ k)
  rw [hs τ, hs σ, hR]
  simp only [W, hσi, hσj, hτi, hτj, Bool.false_eq_true, if_false, if_true,
    mul_zero, mul_one, add_zero]
  rcases hnext with h | ⟨hi, hj₀⟩
  · rw [h, ← add_assoc, pow_succ, mul_comm]
  · rw [hi, hj₀, add_zero, pow_add]
    calc
      _ = z ^ (∑ k ∈ R, k.val * (if σ k then 1 else 0)) * 1 := by ring
      _ = _ := by rw [← hper, pow_succ]; ring

noncomputable def lsmOrientedHopping {ι : Type*} (ψ : ι → ℂ) (e : ι ≃ ι)
    (S : Finset ι) : ℂ :=
  ∑ x ∈ S, star (ψ x) * ψ (e x)

theorem lsm_oriented_hopping_bound {ι : Type*} [Fintype ι]
    (ψ : ι → ℂ) (e : ι ≃ ι) (S : Finset ι)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    ‖lsmOrientedHopping ψ e S‖ ≤ 1 := by
  unfold lsmOrientedHopping
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ x ∈ S, (‖ψ x‖ ^ 2 + ‖ψ (e x)‖ ^ 2) / 2 := by
      apply Finset.sum_le_sum
      intro x _
      rw [norm_mul, norm_star]
      nlinarith [sq_nonneg (‖ψ x‖ - ‖ψ (e x)‖)]
    _ ≤ ∑ x : ι, (‖ψ x‖ ^ 2 + ‖ψ (e x)‖ ^ 2) / 2 := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
    _ = 1 := by
      have hsum : ∑ x : ι, ‖ψ (e x)‖ ^ 2 = 1 :=
        (e.sum_comp (fun x => ‖ψ x‖ ^ 2)).trans hψ
      rw [← Finset.sum_div, Finset.sum_add_distrib, hψ, hsum]
      norm_num

theorem lsm_twist_energy_normalized_exchange {ι : Type*} [Fintype ι]
    {N : ℕ} (hN : 0 < N) (ψ : ι → ℂ) (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1)
    (e : Fin N → (ι ≃ ι)) (S : Fin N → Finset ι) :
    let E := fun θ : ℝ => ∑ j : Fin N,
      (Complex.exp ((θ : ℂ) * Complex.I) * lsmOrientedHopping ψ (e j) (S j)).re
    let θ := 2 * Real.pi / N
    min (E θ) (E (-θ)) - E 0 ≤ 2 * Real.pi ^ 2 / N := by
  let c (j : Fin N) := (lsmOrientedHopping ψ (e j) (S j)).re
  let s (j : Fin N) := (lsmOrientedHopping ψ (e j) (S j)).im
  have hB (j : Fin N) : |c j| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (lsm_oriented_hopping_bound ψ (e j) (S j) hψ)
  have he (θ : ℝ) : (∑ j : Fin N,
      (Complex.exp ((θ : ℂ) * Complex.I) * lsmOrientedHopping ψ (e j) (S j)).re) =
      twistExchange c s θ := by
    unfold twistExchange
    apply Finset.sum_congr rfl
    intro j _
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, c, s]
  simpa only [he, mul_one] using lsm_min_twist_cost hN c s 1 hB

theorem lsm_oriented_hopping_abs_re_le_one {ι : Type*} [Fintype ι]
    (ψ : ι → ℂ) (e : ι ≃ ι) (S : Finset ι)
    (hψ : ∑ x, ‖ψ x‖ ^ 2 = 1) :
    |(lsmOrientedHopping ψ e S).re| ≤ 1 := by
  exact (Complex.abs_re_le_norm _).trans (lsm_oriented_hopping_bound ψ e S hψ)

end Coelestis.CondensedMatter
