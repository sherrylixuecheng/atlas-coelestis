import Coelestis.ClassicalDynamics.LJClusterBudget

/-!
# MD-10 · Projected-force separation for the spatial LJ8 cluster

In reduced units with unit equilibrium distance and unit well depth, every global
minimizer among collision-free eight-particle configurations in three dimensions
has all pair distances strictly above 0.872. On an assumed short edge, the two
endpoint stationarity equations allow a smaller projection factor for attractions.
A quadratic bound on the projected terms uses the previous separation bound on
the repulsive branch. The summed bound then uses the energy and dilation virial.
The claim is conditional on global minimization.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel LJ8UpperAndSeparation
open scoped BigOperators

private noncomputable def projectionWeight (q : ℝ) : ℝ := (q⁻¹ ^ 3 - 3 / 5) ^ 2

private theorem attractive_projection_bound (X : Config 8) (i j k : Fin 8)
    (haxis : sqDist X i j ≤ (22 / 25 : ℝ) ^ 2) (hfar : 1 ≤ sqDist X i k) :
    |coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) / sqDist X i k| ≤
      (22 / 25 : ℝ) := by
  let q := sqDist X i k
  let d := coordDot (fun a => X i a - X k a) (fun a => X i a - X j a)
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) hfar
  have hcs : d ^ 2 ≤ q * sqDist X i j :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun a => X i a - X k a) (fun a => X i a - X j a)
  have hqSq : q ≤ q ^ 2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hfar hq.le
  have hd : |d| ≤ (22 / 25 : ℝ) * q := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    calc
      |d| ^ 2 = d ^ 2 := sq_abs d
      _ ≤ q * sqDist X i j := hcs
      _ ≤ q * (22 / 25 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left haxis hq.le
      _ = (22 / 25 : ℝ) ^ 2 * q := mul_comm _ _
      _ ≤ ((22 / 25 : ℝ) * q) ^ 2 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left hqSq (sq_nonneg _)
  change |d / q| ≤ _
  rw [abs_div, abs_of_pos hq]
  exact (div_le_iff₀ hq).mpr hd

private theorem projected_pair_le (X : Config 8) (i j k : Fin 8)
    (hshort : sqDist X i j ≤ sqDist X i k)
    (haxis : sqDist X i j ≤ (22 / 25 : ℝ) ^ 2)
    (hcut : (2173 / 2500 : ℝ) ^ 2 < sqDist X i k) :
    (12 * (sqDist X i k)⁻¹ ^ 4 - 12 * (sqDist X i k)⁻¹ ^ 7) *
      coordDot (fun a => X i a - X k a) (fun a => X i a - X j a) ≤
      12 * ((193 / 200 : ℝ) * projectionWeight (sqDist X i k) + 27 / 125) := by
  let q := sqDist X i k
  let y := q⁻¹ ^ 3
  have hc : 0 < (2173 / 2500 : ℝ) ^ 2 := by norm_num
  have hq : 0 < q := hc.trans hcut
  by_cases hfar : 1 ≤ q
  · let d := coordDot (fun a => X i a - X k a) (fun a => X i a - X j a)
    have hdiv := attractive_projection_bound X i j k haxis hfar
    change |d / q| ≤ (22 / 25 : ℝ) at hdiv
    have hi : q⁻¹ ≤ 1 := by
      simpa only [inv_one] using (inv_le_inv₀ hq (by norm_num : (0 : ℝ) < 1)).2 hfar
    have hy : y ≤ 1 := by
      simpa [y] using pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hi 3
    have hy0 : 0 ≤ y := pow_nonneg (inv_nonneg.mpr hq.le) 3
    have hsign : 0 ≤ y - y ^ 2 := by
      nlinarith only [mul_nonneg hy0 (sub_nonneg.mpr hy)]
    have hquad : (22 / 25 : ℝ) * (y - y ^ 2) ≤
        (193 / 200 : ℝ) * (y - 3 / 5) ^ 2 + 27 / 125 := by
      nlinarith only [sq_nonneg (y - 1019 / 1845)]
    change (12 * q⁻¹ ^ 4 - 12 * q⁻¹ ^ 7) * d ≤
      12 * ((193 / 200 : ℝ) * (y - 3 / 5) ^ 2 + 27 / 125)
    have hfactor : (12 * q⁻¹ ^ 4 - 12 * q⁻¹ ^ 7) * d = 12 * ((y - y ^ 2) * (d / q)) := by
      dsimp only [y]
      field_simp [hq.ne'] <;> ring
    rw [hfactor]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      (y - y ^ 2) * (d / q) ≤ (y - y ^ 2) * (22 / 25 : ℝ) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hdiv) hsign
      _ ≤ _ := by
        rw [mul_comm (y - y ^ 2)]
        exact hquad
  · have hi : 1 ≤ q⁻¹ := by
      simpa only [inv_one] using
        (inv_le_inv₀ (by norm_num : (0 : ℝ) < 1) hq).2 (lt_of_not_ge hfar).le
    have hy : 1 ≤ y := by
      simpa [y] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hi 3
    have hinv : q⁻¹ ≤ ((2173 / 2500 : ℝ) ^ 2)⁻¹ :=
      (inv_le_inv₀ hq hc).2 hcut.le
    have htop : y ≤ (58 / 25 : ℝ) := by
      calc
        y ≤ (((2173 / 2500 : ℝ) ^ 2)⁻¹) ^ 3 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hq.le) hinv 3
        _ ≤ _ := by norm_num
    have hsign : 0 ≤ y ^ 2 - y := by
      nlinarith only [mul_nonneg (show 0 ≤ y from by linarith only [hy]) (sub_nonneg.mpr hy)]
    -- The difference between the majorant and the repulsive virial is decreasing here.
    have hdiff : 0 ≤ (58 / 25 - y) * ((7 / 200 : ℝ) * (y + 58 / 25) + 79 / 500) :=
      mul_nonneg (sub_nonneg.mpr htop) (by linarith only [hy])
    have hquad : y ^ 2 - y ≤ (193 / 200 : ℝ) * (y - 3 / 5) ^ 2 + 27 / 125 := by
      nlinarith only [hdiff]
    apply (projected_force_le_abs X i j k hshort hq).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    change |q⁻¹ ^ 6 - y| ≤ (193 / 200 : ℝ) * (y - 3 / 5) ^ 2 + 27 / 125
    have hp : y ^ 2 = q⁻¹ ^ 6 := by
      dsimp only [y]
      rw [← pow_mul]
    rw [← hp, abs_of_nonneg hsign]
    exact hquad

private theorem lj8_projection_weight_sum (X : Config 8)
    (hstat : HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1) :
    (∑ p ∈ unorderedPairs 8, projectionWeight (sqDist X p.1 p.2)) =
      (1 / 5 : ℝ) * ljEnergy X + 28 * (3 / 5 : ℝ) ^ 2 := by
  have hcard : (unorderedPairs 8).card = 28 := by decide
  calc
    _ = ∑ p ∈ unorderedPairs 8, ((1 / 5 : ℝ) *
        ((1 + 4) * (sqDist X p.1 p.2)⁻¹ ^ 6 -
          (2 + 4) * (sqDist X p.1 p.2)⁻¹ ^ 3) + (3 / 5 : ℝ) ^ 2) := by
      apply Finset.sum_congr rfl
      intro p _
      unfold projectionWeight
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ljEnergy_virial_shift X hstat 4]
      simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] <;> norm_num

private theorem lj8_endpoint_projection_budget (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X)
    (hcut : ∀ i j, i ≠ j → (2173 / 2500 : ℝ) ^ 2 < sqDist X i j)
    (i j : Fin 8) (hij : i ≠ j) (haxis : sqDist X i j ≤ (22 / 25 : ℝ) ^ 2)
    (hshort : ∀ k, k ≠ i → sqDist X i j ≤ sqDist X i k) :
    ((sqDist X i j)⁻¹ ^ 3) ^ 2 - (sqDist X i j)⁻¹ ^ 3 ≤ (193 / 200 : ℝ) *
      (∑ k ∈ (Finset.univ.erase i).erase j, projectionWeight (sqDist X i k)) +
      6 * (27 / 125) := by
  let S := (Finset.univ.erase i).erase j
  let q := sqDist X i j
  have hq : q ≠ 0 := (hmin.1 i j hij).ne'
  have hbalance := stationary_axial_force_balance X hmin.1 i j hij
    (lj_axial_stationary_of_global_minimum X hmin.1 hmin.2 i j)
  have hleft : 12 * (q⁻¹ ^ 7 - q⁻¹ ^ 4) * q = 12 * ((q⁻¹ ^ 3) ^ 2 - q⁻¹ ^ 3) := by
    field_simp [hq] <;> ring
  change 12 * (q⁻¹ ^ 7 - q⁻¹ ^ 4) * q = _ at hbalance
  rw [hleft] at hbalance
  have hsum := Finset.sum_le_sum (s := S) (fun k hk =>
    have hki := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
    projected_pair_le X i j k (hshort k hki) haxis (hcut i k hki.symm))
  rw [← hbalance, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hcard : S.card = 6 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
      Finset.card_erase_of_mem (Finset.mem_univ i)] <;> decide
  simp only [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  change (q⁻¹ ^ 3) ^ 2 - q⁻¹ ^ 3 ≤ (193 / 200 : ℝ) *
    (∑ k ∈ S, projectionWeight (sqDist X i k)) + 6 * (27 / 125)
  linarith only [hsum]

/-- Global LJ8 minimizers have every pair distance strictly above 0.872. -/
theorem lj8_global_minimizer_separation_projection (X : Config 8)
    (hmin : LJ8RigidityUniqueness.globalMinimizer X) :
    ∀ i j, i ≠ j → (109 / 125 : ℝ) ^ 2 < sqDist X i j := by
  let T := unorderedPairs 8
  let f (p : Fin 8 × Fin 8) := sqDist X p.1 p.2
  let D := T.image f
  have hD : D.Nonempty := ⟨f (0, 1), Finset.mem_image_of_mem f (by decide)⟩
  obtain ⟨⟨i, j⟩, hp, heq⟩ := Finset.mem_image.mp (Finset.min'_mem D hD)
  have hij := (Finset.mem_filter.mp hp).2
  have hord (a b : Fin 8) (hab : a < b) : sqDist X i j ≤ sqDist X a b := by
    have hm : (a, b) ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
    change f (i, j) ≤ f (a, b)
    rw [heq]
    exact Finset.min'_le D _ (Finset.mem_image_of_mem f hm)
  have hshort (u v : Fin 8) (huv : u ≠ v) : sqDist X i j ≤ sqDist X u v := by
    rcases lt_or_gt_of_ne huv with h | h
    · exact hord u v h
    · rw [lj_sqDist_symm X u v]
      exact hord v u h
  have hclosest : (109 / 125 : ℝ) ^ 2 < sqDist X i j := by
    by_contra! h
    have haxis : sqDist X i j ≤ (22 / 25 : ℝ) ^ 2 := h.trans (by norm_num)
    have hprior := lj8_global_minimizer_separation_budget X hmin
    have hi := lj8_endpoint_projection_budget X hmin hprior i j hij.ne haxis
      (fun k hk => hshort i k hk.symm)
    have hj := lj8_endpoint_projection_budget X hmin hprior j i hij.ne.symm
      (by rwa [lj_sqDist_symm X j i])
      (fun k hk => (lj_sqDist_symm X j i).le.trans (hshort j k hk.symm))
    rw [lj_sqDist_symm X j i] at hj
    have hweight := two_endpoint_sum_le X i j hij projectionWeight
      (fun q => sq_nonneg (q⁻¹ ^ 3 - 3 / 5))
    rw [lj8_projection_weight_sum X (global_minimum_dilation_stationary X hmin)] at hweight
    obtain ⟨hfree, htrial⟩ := lj8_Cs_witness_upper_bound
    have hE : ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper :=
      (hmin.2 csConfig hfree).trans htrial.le
    let y : ℝ := (sqDist X i j)⁻¹ ^ 3
    let a : ℝ := (((109 / 125 : ℝ) ^ 2)⁻¹) ^ 3
    have hay : a ≤ y := pow_le_pow_left₀ (by positivity)
      ((inv_le_inv₀ (by norm_num) (hmin.1 i j hij.ne)).2 h) 3
    change _ + _ ≤ (1 / 5 : ℝ) * ljEnergy X + 28 * (3 / 5 : ℝ) ^ 2 - (y - 3 / 5) ^ 2
      at hweight
    change y ^ 2 - y ≤ _ at hi
    change y ^ 2 - y ≤ _ at hj
    have hbudget : 2 * (y ^ 2 - y) ≤ (193 / 200 : ℝ) *
        ((1 / 5 : ℝ) * LJ8RigidityUniqueness.energyUpper + 28 * (3 / 5 : ℝ) ^ 2 -
          (y - 3 / 5) ^ 2) + 12 * (27 / 125) := by
      linarith only [hi, hj, hweight, hE]
    have ha : (2 : ℝ) ≤ a := by norm_num [a]
    have hmono : 0 ≤ (y - a) * ((593 / 200 : ℝ) * (y + a) - 1579 / 500) :=
      mul_nonneg (sub_nonneg.mpr hay) (by linarith only [ha, hay])
    have hgap : 0 < 2 * (a ^ 2 - a) - (193 / 200 : ℝ) *
        ((1 / 5 : ℝ) * LJ8RigidityUniqueness.energyUpper + 28 * (3 / 5 : ℝ) ^ 2 -
          (a - 3 / 5) ^ 2) - 12 * (27 / 125) := by
      norm_num [a, LJ8RigidityUniqueness.energyUpper]
    nlinarith only [hbudget, hmono, hgap]
  exact fun u v huv => hclosest.trans_le (hshort u v huv)

end Coelestis.ClassicalDynamics
