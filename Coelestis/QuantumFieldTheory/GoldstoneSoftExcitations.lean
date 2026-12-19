import Mathlib

/-!
# QF-11 · Soft excitations from a finite-volume spectral sum rule

Index the positive-energy states above the vacuum. q and a are the two
complex matrix elements in a connected charge–order-parameter pairing
(with any conjugation included in a). Their normalizations can depend on
volume. A persistent pairing, bounded order-parameter weight and vanishing
energy-weighted charge sum force an excitation visible to BOTH operators
below every fixed positive threshold, eventually in every volume.
This is a gap obstruction. It does not supply the sum rule from a local
Hamiltonian, a limiting state or a relativistic one-particle pole.
-/

set_option autoImplicit false
open Filter Topology
namespace Coelestis.QuantumFieldTheory

/-- A gap on the joint spectral support controls the connected pairing.
Charge weight invisible to the order parameter need not be gapped. -/
theorem goldstone_joint_gap_bound {ι : Type*} [Fintype ι]
    (E : ι → ℝ) (q a : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hE : ∀ i, 0 ≤ E i) (hgap : ∀ i, q i * a i ≠ 0 → δ ≤ E i) :
    δ * ‖∑ i, q i * a i‖ ^ 2 ≤
      (∑ i, E i * ‖q i‖ ^ 2) * ∑ i, ‖a i‖ ^ 2 := by
  classical
  let w := fun i => if a i = 0 then (0 : ℝ) else ‖q i‖
  have hp : ‖∑ i, q i * a i‖ ≤ ∑ i, w i * ‖a i‖ := by
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    by_cases hi : a i = 0 <;> simp [w, hi, norm_mul]
  have hw : δ * (∑ i, w i ^ 2) ≤ ∑ i, E i * ‖q i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases ha : a i = 0
    · simpa [w, ha] using mul_nonneg (hE i) (sq_nonneg ‖q i‖)
    by_cases hq : q i = 0
    · simp [w, hq]
    simpa [w, ha] using mul_le_mul_of_nonneg_right
      (hgap i (mul_ne_zero hq ha)) (sq_nonneg ‖q i‖)
  have hc := (pow_le_pow_left₀ (norm_nonneg _) hp 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun i => ‖a i‖))
  refine (mul_le_mul_of_nonneg_left hc hδ.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hw (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- The state spaces may grow with volume. The conclusion excludes the
vacuum and requires nonzero matrix elements on the same excitation. -/
theorem goldstone_soft_excitations {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (E : ∀ n, ι n → ℝ) (q a : ∀ n, ι n → ℂ) {b M : ℝ}
    (hb : 0 < b) (hE : ∀ n i, 0 < E n i)
    (hpair : ∀ᶠ n in atTop, b ≤ ‖∑ i, q n i * a n i‖)
    (hweight : ∀ᶠ n in atTop, (∑ i, ‖a n i‖ ^ 2) ≤ M)
    (hsum : Tendsto (fun n => ∑ i, E n i * ‖q n i‖ ^ 2) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∃ i, 0 < E n i ∧ E n i < δ ∧ q n i * a n i ≠ 0 := by
  have ht := hsum.mul_const M
  rw [zero_mul] at ht
  filter_upwards [hpair, hweight, ht.eventually (gt_mem_nhds
    (show 0 < δ * b ^ 2 by positivity))] with n hp hw hl
  by_contra hn
  have hg (i : ι n) (hi : q n i * a n i ≠ 0) : δ ≤ E n i :=
    le_of_not_gt fun h => hn ⟨i, hE n i, h, hi⟩
  have hc := goldstone_joint_gap_bound (E n) (q n) (a n) hδ (fun i => (hE n i).le) hg
  exact (not_le_of_gt hl) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb.le hp 2) hδ.le).trans (hc.trans
      (mul_le_mul_of_nonneg_left hw (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hE n i).le (sq_nonneg _)))))

end Coelestis.QuantumFieldTheory
