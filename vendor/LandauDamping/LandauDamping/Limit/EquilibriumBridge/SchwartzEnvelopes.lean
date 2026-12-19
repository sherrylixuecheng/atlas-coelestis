import LandauDamping.Limit.EquilibriumBridge.SchwartzHigherMoments
import LandauDamping.Limit.Existence.Envelope

/-!
# Polynomial envelopes for the Schwartz equilibrium

This module packages the rapid decay of each Fourier-transformed velocity moment into the
pointwise envelope used by the limit construction.
-/

namespace LandauDamping
namespace Limit

open CylinderFourier Geometry MultiIndex PeriodicBox
open scoped FourierTransform

noncomputable section

variable {d : ℕ}

/-- An integer polynomial order dominating the requested real envelope order. -/
private def schwartzEnvOrder (q : ℝ) : ℕ := Nat.ceil (max q 0)

/-- A nonnegative Schwartz-seminorm bound for one velocity moment at envelope order `q`. -/
noncomputable def schwartzMomentEnvTerm
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (q : ℝ) (alpha : Fin d → ℕ) : ℝ :=
  2 ^ (schwartzEnvOrder q - 1) *
    (SchwartzMap.seminorm ℝ 0 0
        (𝓕 (momentSchwartz alpha f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) +
      SchwartzMap.seminorm ℝ (schwartzEnvOrder q) 0
        (𝓕 (momentSchwartz alpha f0) : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ))

/-- Prefix-summing the individual bounds makes the budget monotone in moment order. -/
noncomputable def schwartzMomentEnvConst
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (q : ℝ) (N : ℕ) : ℝ :=
  ∑ alpha ∈ multiIndexLeDeg d N, schwartzMomentEnvTerm f0 q alpha

theorem schwartzMomentEnvTerm_nonneg
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (q : ℝ) (alpha : Fin d → ℕ) :
    0 ≤ schwartzMomentEnvTerm f0 q alpha := by
  unfold schwartzMomentEnvTerm
  positivity

theorem schwartzMomentEnvConst_nonneg
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (q : ℝ) (N : ℕ) :
    0 ≤ schwartzMomentEnvConst f0 q N := by
  exact Finset.sum_nonneg fun alpha _ => schwartzMomentEnvTerm_nonneg f0 q alpha

theorem schwartzMomentEnvConst_monotone
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (q : ℝ) :
    Monotone (schwartzMomentEnvConst f0 q) := by
  intro N M hNM
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro alpha halpha
    rw [mem_multiIndexLeDeg] at halpha ⊢
    exact halpha.trans hNM
  · intro alpha _ _
    exact schwartzMomentEnvTerm_nonneg f0 q alpha

private theorem moment_env_le_term
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (q : ℝ) (alpha : Fin d → ℕ)
    (eta : EuclideanSpace ℝ (Fin d)) :
    mixedBracket (0 : LatticeVec d) eta ^ q *
        ‖analyticMomentFamilyOfSchwartz f0 alpha 0 eta‖ ≤
      schwartzMomentEnvTerm f0 q alpha := by
  let n := schwartzEnvOrder q
  let g : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ := 𝓕 (momentSchwartz alpha f0)
  have hq : q ≤ (n : ℝ) := by
    exact (le_max_left q 0).trans (Nat.le_ceil (max q 0))
  have hj1 : (1 : ℝ) ≤ jbr eta := one_le_jbr eta
  have hpow : jbr eta ^ q ≤ jbr eta ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hj1 hq
  have hj : jbr eta ≤ 1 + ‖eta‖ := jbr_le_one_add_norm eta
  have hn : jbr eta ^ (n : ℝ) ≤ (1 + ‖eta‖) ^ n := by
    rw [Real.rpow_natCast]
    exact pow_le_pow_left₀ (jbr_pos eta).le hj n
  have hadd : (1 + ‖eta‖) ^ n ≤ 2 ^ (n - 1) * (1 + ‖eta‖ ^ n) := by
    simpa using add_pow_le (zero_le_one : (0 : ℝ) ≤ 1) (norm_nonneg eta) n
  have h0 : ‖g eta‖ ≤ SchwartzMap.seminorm ℝ 0 0 g := SchwartzMap.norm_le_seminorm ℝ g eta
  have hnsem : ‖eta‖ ^ n * ‖g eta‖ ≤ SchwartzMap.seminorm ℝ n 0 g :=
    SchwartzMap.norm_pow_mul_le_seminorm ℝ g n eta
  rw [show mixedBracket (0 : LatticeVec d) eta = jbr eta by
      simp [mixedBracket, jbr, latticeNorm_zero],
    analyticMomentFamilyOfSchwartz_zero_eq_fourier_momentSchwartz, norm_mul, norm_pow,
    norm_neg, Complex.norm_I, one_pow, one_mul]
  unfold schwartzMomentEnvTerm
  change _ ≤ 2 ^ (n - 1) * (_ + _)
  calc
    jbr eta ^ q * ‖g eta‖ ≤ (1 + ‖eta‖) ^ n * ‖g eta‖ :=
      mul_le_mul_of_nonneg_right (hpow.trans hn) (norm_nonneg _)
    _ ≤ (2 : ℝ) ^ (n - 1) * (1 + ‖eta‖ ^ n) * ‖g eta‖ :=
      mul_le_mul_of_nonneg_right hadd (norm_nonneg _)
    _ = 2 ^ (n - 1) * (‖g eta‖ + ‖eta‖ ^ n * ‖g eta‖) := by ring
    _ ≤ 2 ^ (n - 1) *
        (SchwartzMap.seminorm ℝ 0 0 g + SchwartzMap.seminorm ℝ n 0 g) := by
      gcongr

/-- Every velocity moment of a Schwartz equilibrium has a polynomial Fourier envelope, with a
budget monotone in the total moment order. -/
theorem exists_envBound_analyticMomentFamilyOfSchwartz
    (f0 : SchwartzMap (EuclideanSpace ℝ (Fin d)) ℂ) (q : ℝ) :
    ∃ S : ℕ → ℝ, Monotone S ∧ ∀ alpha : Fin d → ℕ,
      EnvBound q (S (∑ j, alpha j)) (analyticMomentFamilyOfSchwartz f0 alpha) := by
  refine ⟨schwartzMomentEnvConst f0 q, schwartzMomentEnvConst_monotone f0 q, ?_⟩
  intro alpha k eta
  by_cases hk : k = 0
  · subst k
    refine (moment_env_le_term f0 q alpha eta).trans ?_
    unfold schwartzMomentEnvConst
    refine Finset.single_le_sum
      (fun beta _ => schwartzMomentEnvTerm_nonneg f0 q beta) ?_
    exact mem_multiIndexLeDeg.mpr le_rfl
  · rw [analyticMomentFamilyOfSchwartz, momentFamilyOfProfile_of_ne _ _ hk, norm_zero, mul_zero]
    exact Finset.sum_nonneg fun beta _ => schwartzMomentEnvTerm_nonneg f0 q beta

end
end Limit
end LandauDamping
