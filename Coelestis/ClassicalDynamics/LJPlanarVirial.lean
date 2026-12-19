import Conjectures.MorseAnd2DLJ.LJ2DSeparationAndWitness

/-!
# MD-10 · Virial separation for planar Lennard–Jones minimizers

In reduced units (unit pair equilibrium distance and unit well depth), every collision-free
global minimizer for five, six or seven labeled planar particles has all pair distances
strictly greater than 0.8859, 0.862 or 0.8427, respectively. Differentiability on the
collision-free domain gives stationarity. The virial identity bounds the square of a
selected inverse sixth power after subtracting a constant center. For five particles the
shift also uses the rational trial energy upper bound.

The results concern separation for any attained minimizer. Attainment, graph exclusion
and classification of minimizers remain open here.

Local formalization: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ClassicalDynamics

open GeneralSoundnessKernel (Config CollisionFree sqDist unorderedPairs)
open GeneralRigidityUniqueness (GlobalMinimizer Stationary)
open LJ2DSeparationAndWitness (ljEnergy ljPair)
open scoped BigOperators Matrix.Norms.Frobenius

/-- The reduced planar Lennard–Jones energy is stationary at any global minimizer. -/
theorem lj2d_global_minimizer_stationary {N : ℕ} (X : Config 2 N)
    (hmin : GlobalMinimizer (ljEnergy 2 N) X) : Stationary (ljEnergy 2 N) X := by
  apply GeneralRigidityUniqueness.global_minimizer_stationary hmin
  have hcoord (i : Fin N) (k : Fin 2) :
      DifferentiableAt ℝ (fun Y : GeneralRigidityUniqueness.Points 2 N => Y i k) X := by
    let eval : GeneralRigidityUniqueness.Points 2 N →ₗ[ℝ] ℝ :=
      { toFun := fun Y => Y i k
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact eval.toContinuousLinearMap.differentiableAt
  unfold ljEnergy
  refine DifferentiableAt.fun_sum (u := unorderedPairs N) fun p hp => ?_
  have hdist : DifferentiableAt ℝ
      (fun Y : GeneralRigidityUniqueness.Points 2 N => sqDist Y p.1 p.2) X := by
    unfold sqDist
    exact DifferentiableAt.fun_sum (u := Finset.univ) fun k _ =>
      ((hcoord p.1 k).sub (hcoord p.2 k)).pow 2
  have hinv := hdist.inv (hmin.1 p.1 p.2 (Finset.mem_filter.mp hp).2.ne).ne'
  unfold ljPair
  exact (hinv.pow 6).sub ((hinv.pow 3).const_mul 2)

private theorem lj2d_stationary_separation_of_shift {N : ℕ} (X : Config 2 N)
    (hfree : CollisionFree X) (hstat : Stationary (ljEnergy 2 N) X)
    {a α b B : ℝ} (ha : 0 < a) (hα : 0 ≤ α)
    (hcenter : 2 * (1 + α) * b = 1 + 2 * α) (hab : b ≤ a⁻¹ ^ 3)
    (hbudget : α * ljEnergy 2 N X ≤ B)
    (hcut : B + (N.choose 2 : ℝ) * ((1 + α) * b ^ 2) < (1 + α) * (a⁻¹ ^ 3 - b) ^ 2) :
    ∀ i j, i ≠ j → a < sqDist X i j := by
  let x (p : Fin N × Fin N) : ℝ := (sqDist X p.1 p.2)⁻¹ ^ 3
  let weight (p : Fin N × Fin N) : ℝ := (1 + α) * (x p - b) ^ 2
  have hvirial : (∑ p ∈ unorderedPairs N, (x p ^ 2 - x p)) = 0 := by
    simpa only [x, ← pow_mul] using
      LJ2DSeparationAndWitness.lj2d_stationary_virial_zero X hfree hstat
  have hterm (p : Fin N × Fin N) :
      weight p = (x p ^ 2 - x p) + α * ljPair (sqDist X p.1 p.2) + (1 + α) * b ^ 2 := by
    have hpair : ljPair (sqDist X p.1 p.2) = x p ^ 2 - 2 * x p := by
      simp only [ljPair, x, ← pow_mul]
    rw [hpair]
    dsimp only [weight]
    linear_combination -(x p) * hcenter
  have htotal : (∑ p ∈ unorderedPairs N, weight p) =
      α * ljEnergy 2 N X + (N.choose 2 : ℝ) * ((1 + α) * b ^ 2) := by
    simp only [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hvirial, zero_add,
      ljEnergy, Finset.sum_const, nsmul_eq_mul, GeneralSoundnessKernel.unordered_pairs_card]
    ring
  suffices hord : ∀ i j : Fin N, i < j → a < sqDist X i j by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hord i j hlt
    · have hsym : sqDist X j i = sqDist X i j := by
        unfold sqDist
        exact Finset.sum_congr rfl (fun k _ => sub_sq_comm _ _)
      simpa only [hsym] using hord j i hgt
  intro i j hij
  by_contra! hshort
  have hmem : (i, j) ∈ unorderedPairs N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hq := hfree i j hij.ne
  have hax : a⁻¹ ^ 3 ≤ x (i, j) :=
    pow_le_pow_left₀ (inv_nonneg.mpr ha.le) ((inv_le_inv₀ ha hq).2 hshort) 3
  have hα' : 0 ≤ 1 + α := by linarith only [hα]
  have hsq : (1 + α) * (a⁻¹ ^ 3 - b) ^ 2 ≤ weight (i, j) :=
    mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hab) (sub_le_sub_right hax b) 2) hα'
  have hsingle : weight (i, j) ≤ ∑ p ∈ unorderedPairs N, weight p :=
    Finset.single_le_sum (fun p _ => mul_nonneg hα' (sq_nonneg (x p - b))) hmem
  rw [htotal] at hsingle
  exact hcut.not_ge (hsq.trans (hsingle.trans (add_le_add_left hbudget _)))

theorem lj2d_5_global_minimizer_separation_virial (X : Config 2 5)
    (hmin : GlobalMinimizer (ljEnergy 2 5) X) :
    ∀ i j, i ≠ j → (8859 / 10000 : ℝ) ^ 2 < sqDist X i j := by
  obtain ⟨hfree, hE⟩ := LJ2DSeparationAndWitness.lj2d_5_witness_upper_bound
  refine lj2d_stationary_separation_of_shift X hmin.1 (lj2d_global_minimizer_stationary X hmin)
    (α := 1 / 8) (b := 5 / 9) (B := (1 / 8) * -7.1780237)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num [Nat.choose])
  exact mul_le_mul_of_nonneg_left ((hmin.2 _ hfree).trans hE.le) (by norm_num)

theorem lj2d_6_global_minimizer_separation_virial (X : Config 2 6)
    (hmin : GlobalMinimizer (ljEnergy 2 6) X) :
    ∀ i j, i ≠ j → (862 / 1000 : ℝ) ^ 2 < sqDist X i j := by
  exact lj2d_stationary_separation_of_shift X hmin.1 (lj2d_global_minimizer_stationary X hmin)
    (α := 0) (b := 1 / 2) (B := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num [Nat.choose])

theorem lj2d_7_global_minimizer_separation_virial (X : Config 2 7)
    (hmin : GlobalMinimizer (ljEnergy 2 7) X) :
    ∀ i j, i ≠ j → (8427 / 10000 : ℝ) ^ 2 < sqDist X i j := by
  exact lj2d_stationary_separation_of_shift X hmin.1 (lj2d_global_minimizer_stationary X hmin)
    (α := 0) (b := 1 / 2) (B := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num [Nat.choose])

end Coelestis.ClassicalDynamics
