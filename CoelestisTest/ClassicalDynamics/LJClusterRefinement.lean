import Coelestis.ClassicalDynamics.LJClusterRefinement

/-!
# MD-10 · Stationary sublevel witness

Optimizing the dilation of the imported Cs trial gives a collision-free stationary sublevel
configuration. The optimal energy along the dilation family is the known value −B²/A, where
A and B are the sums of the inverse twelfth and sixth powers of the pair distances.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open LJ8SoundnessKernel
open scoped BigOperators Topology

private theorem lj8_stationary_cs_witness :
    ∃ X : Config 8, CollisionFree X ∧
      HasDerivAt (fun σ => ljEnergy (dilate σ X)) 0 1 ∧
      ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper := by
  let Y := LJ8UpperAndSeparation.csConfig
  obtain ⟨hfree, hE⟩ := LJ8UpperAndSeparation.lj8_Cs_witness_upper_bound
  change CollisionFree Y at hfree
  change ljEnergy Y < LJ8RigidityUniqueness.energyUpper at hE
  let A := ∑ p ∈ unorderedPairs 8, (sqDist Y p.1 p.2)⁻¹ ^ 6
  let B := ∑ p ∈ unorderedPairs 8, (sqDist Y p.1 p.2)⁻¹ ^ 3
  have hex : (unorderedPairs 8).Nonempty := ⟨(0, 1), by decide⟩
  have hpos (p : Fin 8 × Fin 8) (hp : p ∈ unorderedPairs 8) :
      0 < (sqDist Y p.1 p.2)⁻¹ :=
    inv_pos.mpr ((collisionFree_iff_pair_positive Y).mp hfree p hp)
  have hA : 0 < A := Finset.sum_pos (fun p hp => pow_pos (hpos p hp) 6) hex
  have hB : 0 < B := Finset.sum_pos (fun p hp => pow_pos (hpos p hp) 3) hex
  let r : ℝ := (B / A) ^ (1 / 6 : ℝ)
  let X := dilate r⁻¹ Y
  have hr : 0 < r := Real.rpow_pos_of_pos (div_pos hB hA) _
  have hrpow : r ^ (6 : ℕ) = B / A := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast (div_pos hB hA).le]
    norm_num
  have hpoly (σ : ℝ) :
      ljEnergy (dilate σ Y) = A * (σ⁻¹ ^ 6 - B / A) ^ 2 - B ^ 2 / A := by
    rw [ljEnergy_dilate, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    change σ⁻¹ ^ 12 * A - 2 * σ⁻¹ ^ 6 * B = _
    generalize σ⁻¹ = w
    field_simp [hA.ne'] <;> ring
  have hX : ljEnergy X = -(B ^ 2) / A := by
    change ljEnergy (dilate r⁻¹ Y) = _
    rw [hpoly, inv_inv, hrpow]
    ring
  have hlower (σ : ℝ) : ljEnergy X ≤ ljEnergy (dilate σ Y) := by
    rw [hX, hpoly]
    linarith only [mul_nonneg hA.le (sq_nonneg (σ⁻¹ ^ 6 - B / A))]
  have hXfree : CollisionFree X := by
    intro i j hij
    have hdist : sqDist X i j = (r⁻¹) ^ 2 * sqDist Y i j := by
      simp only [X, sqDist, dilate, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hdist]
    exact mul_pos (pow_pos (inv_pos.mpr hr) 2) (hfree i j hij)
  have hlocal : IsLocalMin (fun σ => ljEnergy (dilate σ X)) 1 := by
    change ∀ᶠ σ : ℝ in 𝓝 1, ljEnergy (dilate (1 : ℝ) X) ≤ ljEnergy (dilate σ X)
    have hone : dilate (1 : ℝ) X = X := by
      funext i k
      simp [dilate]
    rw [hone]
    exact Filter.Eventually.of_forall fun σ => by
      have hscale : dilate σ X = dilate (σ * r⁻¹) Y := by
        funext i k
        exact (mul_assoc σ r⁻¹ (Y i k)).symm
      rw [hscale]
      exact hlower _
  have hY : dilate (1 : ℝ) Y = Y := by
    funext i k
    simp [dilate]
  have hXY := hlower 1
  rw [hY] at hXY
  exact ⟨X, hXfree, dilation_stationary_of_isLocalExtr X (Or.inl hlocal), hXY.trans hE.le⟩

example : ∃ X : Config 8, CollisionFree X ∧ ljEnergy X ≤ LJ8RigidityUniqueness.energyUpper ∧
    (∀ i j, i ≠ j → (104 / 125 : ℝ) ^ 2 < sqDist X i j) ∧
    ∃ p ∈ unorderedPairs 8, (73 / 50 : ℝ) ^ 2 < sqDist X p.1 p.2 := by
  obtain ⟨X, hfree, hstat, hE⟩ := lj8_stationary_cs_witness
  exact ⟨X, hfree, hE, lj8_stationary_sublevel_separation_refined X hfree hstat hE,
    lj8_stationary_sublevel_has_long_pair X hfree hstat hE⟩

end Coelestis.ClassicalDynamics
