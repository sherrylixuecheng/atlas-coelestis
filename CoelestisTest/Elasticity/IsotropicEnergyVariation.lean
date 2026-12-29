import Coelestis.Elasticity.IsotropicEnergyVariation

set_option autoImplicit false

namespace Coelestis.Elasticity

open MeasureTheory

example :
    lameDensity 2 3 4 5 (fun _ _ : Fin 1 => 1) (fun _ _ : Fin 1 => 2) = 52 := by
  norm_num [lameDensity, Fin.sum_univ_one]

example (x : ℝ) : lameDensity 2 3 x x (fun _ _ : Fin 0 => 0) (fun _ _ : Fin 0 => 0) = 2 * x ^ 2 := by
  simp [lameDensity, pow_two]

/-- A unit-volume scalar strain variation includes the work term in its derivative. -/
example : HasDerivAt (fun t : ℝ =>
    (2 * (1 + t * 2) ^ 2 + 6 * (1 + t * 2) ^ 2) / 2 - (3 + t * 4)) 12 0 := by
  have h := isotropic_energy_first_variation (Measure.dirac ()) 2 3
    (fun _ => 1) (fun _ => 2) (fun _ => 3) (fun _ => 4)
    (fun _ _ _ => 1 : Unit → Fin 1 → Fin 1 → ℝ)
    (fun _ _ _ => 2 : Unit → Fin 1 → Fin 1 → ℝ)
    (integrable_const _) (integrable_const _) (integrable_const _)
  convert h using 1
  · funext t
    simp only [integral_dirac, lameDensity, Fin.sum_univ_one, pow_two]
    ring
  · norm_num [lameDensity, Fin.sum_univ_one]

end Coelestis.Elasticity

-- ==== appended: R-AM06-FL23-EA18 (Claude Opus 5.5 medium, 2026-12-25) ====

namespace Coelestis.Elasticity.EA30Test

open MeasureTheory
open scoped ContDiff

/-- Known answer: the energy of `u` relative to itself is zero. -/
example {n : ℕ} (lam μ : ℝ) (b u : Fin n → (Fin n → ℝ) → ℝ) :
    relativeLameEnergy lam μ b u u = 0 := by
  simp [relativeLameEnergy]

private lemma res_zero {n : ℕ} (lam μ : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    ContinuumMechanics.NavierLame.res lam μ (0 : Fin n → (Fin n → ℝ) → ℝ) i x = 0 := by
  have hpd : ∀ (j : Fin n) (y : Fin n → ℝ),
      ContinuumMechanics.Korn.pd (0 : (Fin n → ℝ) → ℝ) j y = 0 := fun j y => by
    simp [ContinuumMechanics.Korn.pd]
  have hdiv : ContinuumMechanics.Korn.div (0 : Fin n → (Fin n → ℝ) → ℝ) = 0 := by
    funext y
    simp [ContinuumMechanics.Korn.div, hpd]
  have hstrain : ∀ k l, ContinuumMechanics.Korn.strain (0 : Fin n → (Fin n → ℝ) → ℝ) k l = 0 :=
    fun k l => by
      funext y
      simp [ContinuumMechanics.Korn.strain, hpd]
  simp [ContinuumMechanics.NavierLame.res, hdiv, hstrain, hpd]

/-- Non-vacuity: with no body force the undeformed state has zero first variation along every
smooth compactly supported variation in any open set. -/
example (U : Set (Fin 2 → ℝ)) (hU : IsOpen U) (lam μ : ℝ) :
    ∀ v : Fin 2 → (Fin 2 → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) →
      (∀ i, HasCompactSupport (v i)) → (∀ i, tsupport (v i) ⊆ U) →
      HasDerivAt (fun t : ℝ => relativeLameEnergy lam μ 0 0 (0 + t • v)) 0 0 :=
  (hasDerivAt_relativeLameEnergy_iff_res_eq (lam := lam) (μ := μ)
    (u := (0 : Fin 2 → (Fin 2 → ℝ) → ℝ)) (b := (0 : Fin 2 → (Fin 2 → ℝ) → ℝ))
    (fun _ => contDiff_const) (fun _ => continuous_const) hU).2
    fun i x _ => res_zero lam μ i x

/-- Known answer: under a nonzero uniform body force the undeformed state is not stationary;
some test variation has nonzero first variation. -/
example (lam μ : ℝ) :
    ¬ ∀ v : Fin 1 → (Fin 1 → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (v i)) →
      (∀ i, HasCompactSupport (v i)) → (∀ i, tsupport (v i) ⊆ Set.univ) →
      HasDerivAt (fun t : ℝ =>
        relativeLameEnergy lam μ (fun _ _ => 1) 0 (0 + t • v)) 0 0 := by
  rw [hasDerivAt_relativeLameEnergy_iff_res_eq (lam := lam) (μ := μ)
    (u := (0 : Fin 1 → (Fin 1 → ℝ) → ℝ)) (b := fun _ _ => (1 : ℝ))
    (fun _ => contDiff_const) (fun _ => continuous_const) isOpen_univ]
  intro h
  have := h 0 0 (Set.mem_univ _)
  rw [res_zero] at this
  norm_num at this

end Coelestis.Elasticity.EA30Test
