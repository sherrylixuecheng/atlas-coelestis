import Coelestis.ClassicalDynamics.LJClusterForce

/-!
# MD-10 · Energy-weighted axial force budget for the spatial LJ8 cluster

In units of unit pair equilibrium distance and well depth, let `y` be the inverse sixth
power of a pair distance. A quadratic majorant of the absolute pair virial in `y`, summed
at both endpoints of a shortest pair, combines with the energy bound and dilation virial
identity to give pair distances strictly greater than 0.8692 for every global minimizer
among collision-free configurations. The claim is a separation bound conditional on
global minimization.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation
open scoped BigOperators

/-- The quadratic majorant for both signs of the pair virial. -/
theorem lj_pair_virial_quadratic_bound (y : ℝ) :
    |y ^ 2 - y| ≤ (25 / 24 : ℝ) * (y - 16 / 25) ^ 2 + 6 / 25 := by
  apply abs_le.mpr
  constructor
  · nlinarith only [sq_nonneg (y - 4 / 7)]
  · nlinarith only [sq_nonneg (y - 4)]

/-- The two-endpoint budget excludes the inverse sixth power at distance 0.8692. -/
theorem lj8_inverse_distance_lt_of_force_budget (y : ℝ)
    (hbudget : 2 * (y ^ 2 - y) ≤ (25 / 24 : ℝ) *
      (28 * (16 / 25 : ℝ) ^ 2 + (7 / 25 : ℝ) * LJ8RigidityUniqueness.energyUpper -
        (y - 16 / 25) ^ 2) + 12 * (6 / 25)) :
    y < (((2173 / 2500 : ℝ) ^ 2)⁻¹) ^ 3 := by
  let a : ℝ := (((2173 / 2500 : ℝ) ^ 2)⁻¹) ^ 3
  change y < a
  by_contra! hay
  have ha : (2 : ℝ) ≤ a := by norm_num [a]
  have hmono : 0 ≤ (y - a) * ((73 / 24 : ℝ) * (y + a) - 10 / 3) :=
    mul_nonneg (sub_nonneg.mpr hay) (by linarith only [ha, hay])
  have hcut : 0 < 2 * (a ^ 2 - a) - (25 / 24 : ℝ) *
      (28 * (16 / 25 : ℝ) ^ 2 + (7 / 25 : ℝ) * LJ8RigidityUniqueness.energyUpper -
        (a - 16 / 25) ^ 2) - 12 * (6 / 25) := by
    norm_num [a, LJ8RigidityUniqueness.energyUpper]
  nlinarith only [hbudget, hmono, hcut]

private noncomputable def ljBudgetWeight (q : ℝ) : ℝ := (q⁻¹ ^ 3 - 16 / 25) ^ 2

private theorem lj8_total_force_weight (X : Config 8)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1) :
    (∑ p ∈ unorderedPairs 8, ljBudgetWeight (sqDist X p.1 p.2)) =
      (7 / 25 : ℝ) * ljEnergy X + 28 * (16 / 25 : ℝ) ^ 2 := by
  have hcard : (unorderedPairs 8).card = 28 := by decide
  calc
    _ = ∑ p ∈ unorderedPairs 8, ((7 / 25 : ℝ) *
        ((1 + 18 / 7) * (sqDist X p.1 p.2)⁻¹ ^ 6 -
          (2 + 18 / 7) * (sqDist X p.1 p.2)⁻¹ ^ 3) + (16 / 25 : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro p _
      unfold ljBudgetWeight
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ljEnergy_virial_shift X hstat (18 / 7)]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] <;> norm_num

private theorem lj8_endpoint_force_budget (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) (i j : Fin 8) (hij : i ≠ j)
    (hshort : ∀ k, k ≠ i → sqDist X i j ≤ sqDist X i k) :
    ((sqDist X i j)⁻¹ ^ 3) ^ 2 - (sqDist X i j)⁻¹ ^ 3 ≤ (25 / 24 : ℝ) *
      (∑ k ∈ (Finset.univ.erase i).erase j, ljBudgetWeight (sqDist X i k)) + 6 * (6 / 25) := by
  let S := (Finset.univ.erase i).erase j
  let q := sqDist X i j
  have hq : q ≠ 0 := (hmin.1 i j hij).ne'
  have hbalance := stationary_axial_force_balance X hmin.1 i j hij
    (lj_axial_stationary_of_global_minimum X hmin.1 hmin.2 i j)
  have hleft : 12 * (q⁻¹ ^ 7 - q⁻¹ ^ 4) * q = 12 * ((q⁻¹ ^ 3) ^ 2 - q⁻¹ ^ 3) := by
    field_simp [hq] <;> ring
  change 12 * (q⁻¹ ^ 7 - q⁻¹ ^ 4) * q = _ at hbalance
  have hcard : S.card = 6 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i)] <;> decide
  have hsum : 12 * ((q⁻¹ ^ 3) ^ 2 - q⁻¹ ^ 3) ≤
      ∑ k ∈ S, 12 * ((25 / 24 : ℝ) * ljBudgetWeight (sqDist X i k) + 6 / 25) := by
    rw [← hleft, hbalance]
    apply Finset.sum_le_sum
    intro k hk
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    apply (projected_force_le_abs X i j k (hshort k hki) (hmin.1 i k hki.symm)).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    let z : ℝ := (sqDist X i k)⁻¹
    change |z ^ 6 - z ^ 3| ≤ (25 / 24 : ℝ) * (z ^ 3 - 16 / 25) ^ 2 + 6 / 25
    have hpow : z ^ 6 = (z ^ 3) ^ 2 := pow_mul z 3 2
    rw [hpow]
    exact lj_pair_virial_quadratic_bound (z ^ 3)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  change (q⁻¹ ^ 3) ^ 2 - q⁻¹ ^ 3 ≤ (25 / 24 : ℝ) *
    (∑ k ∈ S, ljBudgetWeight (sqDist X i k)) + 6 * (6 / 25)
  linarith only [hsum]

/-- The energy-weighted force budget gives distance strictly greater than 0.8692. -/
theorem lj8_global_minimizer_separation_budget (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    ∀ i j, i ≠ j → (2173 / 2500 : ℝ) ^ 2 < sqDist X i j := by
  let T := unorderedPairs 8
  let f (p : Fin 8 × Fin 8) := sqDist X p.1 p.2
  let D := T.image f
  have hD : D.Nonempty := ⟨f (0, 1), Finset.mem_image_of_mem f (by decide)⟩
  obtain ⟨⟨i, j⟩, hp, heq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
  have hij := (Finset.mem_filter.mp hp).2
  have hshort (u v : Fin 8) (huv : u ≠ v) : sqDist X i j ≤ sqDist X u v := by
    have hord (a b : Fin 8) (hab : a < b) : sqDist X i j ≤ sqDist X a b := by
      have hm : (a, b) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
      change f (i, j) ≤ f (a, b)
      rw [heq]
      exact Finset.min'_le D _ (Finset.mem_image_of_mem f hm)
    rcases lt_or_gt_of_ne huv with h | h
    · exact hord u v h
    · rw [lj_sqDist_symm X u v]
      exact hord v u h
  have hi := lj8_endpoint_force_budget X hmin i j hij.ne (fun k hk => hshort i k hk.symm)
  have hj := lj8_endpoint_force_budget X hmin j i hij.ne.symm
    (fun k hk => (lj_sqDist_symm X j i).le.trans (hshort j k hk.symm))
  rw [lj_sqDist_symm X j i] at hj
  have hweight := two_endpoint_sum_le X i j hij ljBudgetWeight
    (fun q => sq_nonneg (q⁻¹ ^ 3 - 16 / 25))
  rw [lj8_total_force_weight X (global_minimum_dilation_stationary X hmin)] at hweight
  obtain ⟨hfree, htrial⟩ := lj8_Cs_witness_upper_bound
  have hE : ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper :=
    (hmin.2 csConfig hfree).trans htrial.le
  let y : ℝ := (sqDist X i j)⁻¹ ^ 3
  have hy : y < (((2173 / 2500 : ℝ) ^ 2)⁻¹) ^ 3 := by
    apply lj8_inverse_distance_lt_of_force_budget
    change _ + _ ≤ (7 / 25 : ℝ) * ljEnergy X + 28 * (16 / 25 : ℝ) ^ 2 -
      ((sqDist X i j)⁻¹ ^ 3 - 16 / 25) ^ 2 at hweight
    dsimp only [y]
    linarith only [hi, hj, hweight, hE]
  have hcut : (2173 / 2500 : ℝ) ^ 2 < sqDist X i j := by
    by_contra! h
    have hq := hmin.1 i j hij.ne
    have hc : 0 < (2173 / 2500 : ℝ) ^ 2 := by norm_num
    have hInv := (inv_le_inv₀ hc hq).2 h
    exact (not_le_of_gt hy) (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hInv 3)
  exact fun a b hab => hcut.trans_le (hshort a b hab)

end Coelestis.ClassicalDynamics
