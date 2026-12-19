import Coelestis.CondensedMatter.LSMHigherSpinTwist
import Coelestis.CondensedMatter.LSMTwistEnergy

/-!
# CD-09 · Twist-energy estimate for higher-spin ladder transfers

A single occupation unit moved along a nearest-neighbor bond acquires
the fundamental phase, including across the periodic boundary. For
each bond the transition map is injective on its allowed sources, and
the ladder weights are bounded. The weighted hopping estimates then
give the reciprocal-size bound for opposite twists. The result supports
arbitrary on-site spin and diagonal interactions, and does not use a
zero magnetization assumption. Ground-sector and orthogonality arguments
are separate.
-/

set_option autoImplicit false
open scoped BigOperators

namespace Coelestis.CondensedMatter

theorem lsm_ladder_transfer_twist_phase {n q : ℕ} (z : ℂ) (hper : z ^ (n + 1) = 1)
    (i j : Fin (n + 1)) (hij : i ≠ j)
    (hnext : j.val = i.val + 1 ∨ (i.val = n ∧ j.val = 0))
    (σ τ : LSMHigherSpinConfig n q)
    (hi : (τ i).val + 1 = (σ i).val) (hj : (σ j).val + 1 = (τ j).val)
    (hrest : ∀ k, k ≠ i → k ≠ j → τ k = σ k) :
    z ^ lsmSpinTwistExponent τ = z * z ^ lsmSpinTwistExponent σ := by
  let W (s : LSMHigherSpinConfig n q) (k : Fin (n + 1)) := k.val * (s k).val
  let R : Finset (Fin (n + 1)) := (Finset.univ.erase i).erase j
  have hjR : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩
  have hs (s : LSMHigherSpinConfig n q) :
      lsmSpinTwistExponent s = (∑ k ∈ R, W s k) + W s j + W s i := by
    change (∑ k, W s k) = _
    rw [Finset.sum_erase_add _ _ hjR, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have hR : (∑ k ∈ R, W τ k) = ∑ k ∈ R, W σ k := by
    apply Finset.sum_congr rfl
    intro k hk
    have hh := Finset.mem_erase.mp hk
    simp only [W, hrest k (Finset.mem_erase.mp hh.2).1 hh.1]
  have hI : W τ i + i.val = W σ i := by simp only [W, ← Nat.mul_succ, Nat.succ_eq_add_one, hi]
  have hJ : W σ j + j.val = W τ j := by simp only [W, ← Nat.mul_succ, Nat.succ_eq_add_one, hj]
  have he : lsmSpinTwistExponent τ + i.val = lsmSpinTwistExponent σ + j.val := by
    rw [hs τ, hs σ, hR]
    omega
  rcases hnext with h | ⟨hi₀,hj₀⟩
  · have hE : lsmSpinTwistExponent τ = lsmSpinTwistExponent σ + 1 := by omega
    rw [hE, pow_succ, mul_comm]
  · have hE : lsmSpinTwistExponent τ + (n + 1) = lsmSpinTwistExponent σ + 1 := by omega
    have hp := congrArg (fun k : ℕ => z ^ k) hE
    simpa only [pow_add, hper, mul_one, one_mul, pow_one, mul_comm] using hp

/-- Weighted hopping sum of a partial transfer on a finite basis. -/
noncomputable def lsmWeightedLadderHop {ι : Type*} (S : Finset ι)
    (e : ι → ι) (w : ι → ℝ) (ψ : ι → ℂ) : ℂ :=
  ∑ σ ∈ S, (w σ : ℂ) * (star (ψ σ) * ψ (e σ))

private theorem lsm_weighted_ladder_hop_bound {ι : Type*} [Fintype ι]
    (S : Finset ι) (e : ι → ι) (w : ι → ℝ) (ψ : ι → ℂ) (B : ℝ)
    (he : Set.InjOn e S) (hB : 0 ≤ B) (hw : ∀ σ ∈ S, |w σ| ≤ B)
    (hψ : (∑ σ, ‖ψ σ‖ ^ 2) = 1) :
    ‖lsmWeightedLadderHop S e w ψ‖ ≤ B := by
  classical
  have hsum (T : Finset ι) : (∑ σ ∈ T, ‖ψ σ‖ ^ 2) ≤ 1 := by
    rw [← hψ]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (by intros; positivity)
  have himage : (∑ σ ∈ S, ‖ψ (e σ)‖ ^ 2) ≤ 1 := by
    rw [← Finset.sum_image (g := e) (f := fun x => ‖ψ x‖ ^ 2) he]
    exact hsum (S.image e)
  unfold lsmWeightedLadderHop
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ σ ∈ S, B * ((‖ψ σ‖ ^ 2 + ‖ψ (e σ)‖ ^ 2) / 2) := by
      apply Finset.sum_le_sum
      intro σ hσ
      rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]
      apply (mul_le_mul_of_nonneg_right (hw σ hσ) (by positivity)).trans
      exact mul_le_mul_of_nonneg_left (by
        nlinarith [sq_nonneg (‖ψ σ‖ - ‖ψ (e σ)‖)]) hB
    _ ≤ B := by
      rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      exact (mul_le_mul_of_nonneg_left (show ((∑ σ ∈ S, ‖ψ σ‖ ^ 2) + ∑ σ ∈ S, ‖ψ (e σ)‖ ^ 2) / 2 ≤ 1 by
        linarith [hsum S]) hB).trans_eq (mul_one B)

theorem lsm_higher_spin_opposite_twist_cost {n q : ℕ}
    (ψ : LSMHigherSpinConfig n q → ℂ) (hψ : (∑ σ, ‖ψ σ‖ ^ 2) = 1)
    (D : LSMHigherSpinConfig n q → ℝ)
    (S : Fin (n + 1) → Finset (LSMHigherSpinConfig n q))
    (e : Fin (n + 1) → LSMHigherSpinConfig n q → LSMHigherSpinConfig n q)
    (w : Fin (n + 1) → LSMHigherSpinConfig n q → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (j : Fin (n + 1) → Fin (n + 1))
    (hij : ∀ i, i ≠ j i)
    (hnext : ∀ i, (j i).val = i.val + 1 ∨ (i.val = n ∧ (j i).val = 0))
    (hTransfer : ∀ i σ, σ ∈ S i →
      ((e i σ) i).val + 1 = (σ i).val ∧ (σ (j i)).val + 1 = ((e i σ) (j i)).val ∧
      ∀ k, k ≠ i → k ≠ j i → e i σ k = σ k)
    (hw : ∀ i σ, σ ∈ S i → |w i σ| ≤ B) :
    let E := fun χ : LSMHigherSpinConfig n q → ℂ =>
      (∑ σ, D σ * ‖χ σ‖ ^ 2) + ∑ i, (lsmWeightedLadderHop (S i) (e i) (w i) χ).re
    let T := fun θ : ℝ => fun σ =>
      (Complex.exp ((θ : ℂ) * Complex.I)) ^ lsmSpinTwistExponent σ * ψ σ
    let t := 2 * Real.pi / ((n + 1 : ℕ) : ℝ)
    min (E (T t)) (E (T (-t))) - E ψ ≤ 2 * Real.pi ^ 2 * B / ((n + 1 : ℕ) : ℝ) := by
  intro E T t
  have he (i : Fin (n + 1)) : Set.InjOn (e i) (S i) := by
    intro σ hσ τ hτ h
    obtain ⟨hσi,hσj,hσr⟩ := hTransfer i σ hσ
    obtain ⟨hτi,hτj,hτr⟩ := hTransfer i τ hτ
    funext k
    by_cases hk : k = i
    · subst k
      apply Fin.ext
      have h' := congrArg (fun v : LSMHigherSpinConfig n q => (v i).val) h
      omega
    by_cases hjk : k = j i
    · subst k
      apply Fin.ext
      have h' := congrArg (fun v : LSMHigherSpinConfig n q => (v (j i)).val) h
      omega
    exact (hσr k hk hjk).symm.trans ((congrFun h k).trans (hτr k hk hjk))
  let H (i : Fin (n + 1)) := lsmWeightedLadderHop (S i) (e i) (w i) ψ
  have hH (i : Fin (n + 1)) : |(H i).re| ≤ B :=
    (Complex.abs_re_le_norm _).trans (lsm_weighted_ladder_hop_bound _ _ _ _ _ (he i) hB (hw i) hψ)
  let Z (θ : ℝ) := Complex.exp ((θ : ℂ) * Complex.I)
  have hZ (θ : ℝ) : ‖Z θ‖ = 1 := by simp [Z, Complex.norm_exp, Complex.mul_re]
  have hn (θ : ℝ) (σ : LSMHigherSpinConfig n q) : ‖T θ σ‖ = ‖ψ σ‖ := by
    change ‖(Z θ) ^ lsmSpinTwistExponent σ * ψ σ‖ = _
    simp [norm_mul, norm_pow, hZ]
  let X := twistExchange (fun i => (H i).re) (fun i => (H i).im)
  have hE (θ : ℝ) (hper : (Z θ) ^ (n + 1) = 1) :
      E (T θ) = (∑ σ, D σ * ‖ψ σ‖ ^ 2) + X θ := by
    have hhop (i : Fin (n + 1)) : lsmWeightedLadderHop (S i) (e i) (w i) (T θ) = Z θ * H i := by
      unfold H lsmWeightedLadderHop
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ hσ
      obtain ⟨hi,hj,hr⟩ := hTransfer i σ hσ
      let p := (Z θ) ^ lsmSpinTwistExponent σ
      have hp : ‖p‖ = 1 := by simp [p, norm_pow, hZ]
      have hp' : star p * p = 1 := by
        have h := Complex.normSq_eq_conj_mul_self (z := p)
        rw [← Complex.sq_norm, hp, one_pow, Complex.ofReal_one] at h
        exact h.symm
      have hτ := lsm_ladder_transfer_twist_phase (Z θ) hper i (j i) (hij i)
        (hnext i) σ (e i σ) hi hj hr
      change (w i σ : ℂ) * (star (p * ψ σ) *
        ((Z θ) ^ lsmSpinTwistExponent (e i σ) * ψ (e i σ))) = _
      rw [hτ, star_mul]
      change _ = Z θ * ((w i σ : ℂ) * (star (ψ σ) * ψ (e i σ)))
      calc
        _ = (star p * p) * (Z θ * ((w i σ : ℂ) * (star (ψ σ) * ψ (e i σ)))) := by
          unfold p
          ring
        _ = _ := by rw [hp', one_mul]
    change (∑ σ, D σ * ‖T θ σ‖ ^ 2) + ∑ i, (lsmWeightedLadderHop (S i) (e i) (w i) (T θ)).re = _
    simp only [hn, hhop, add_right_inj, X, twistExchange]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [Z]
    rw [Complex.exp_mul_I]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.mul_im]
  have hperiod : (Z t) ^ (n + 1) = 1 := by
    dsimp only [Z]
    rw [← Complex.exp_natCast_mul]
    have hcast : ((((n + 1 : ℕ) : ℂ))) * ((t : ℂ) * Complex.I) = 2 * Real.pi * Complex.I := by
      dsimp [t]
      push_cast
      have hlen : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      field_simp [hlen] <;> ring
    rw [hcast, Complex.exp_two_pi_mul_I]
  have hneg : (Z (-t)) ^ (n + 1) = 1 := by
    have h : Z (-t) = (Z t)⁻¹ := by simp [Z, Complex.exp_neg, neg_mul]
    rw [h, inv_pow, hperiod, inv_one]
  have h0 : X 0 = ∑ i, (H i).re := by simp [X, twistExchange]
  change min _ _ - ((∑ σ, D σ * ‖ψ σ‖ ^ 2) + ∑ i, (H i).re) ≤ _
  rw [hE t hperiod, hE (-t) hneg, ← h0, min_add_add_left]
  have hc := lsm_min_twist_cost (Nat.succ_pos n) (fun i => (H i).re) (fun i => (H i).im) B hH
  change min (X t) (X (-t)) - X 0 ≤ _ at hc
  linarith only [hc]

end Coelestis.CondensedMatter
