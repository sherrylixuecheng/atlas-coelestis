import Coelestis.DefectsDiffusion.DiffusionSolutions
import Mathlib

/-!
# DD-09 · Exact half-space memory for a stepwise wall history

At an observation time strictly after a specified finite set of wall
jumps, superpose delayed complementary Gaussian profiles, one per
jump. This field satisfies the heat equation and its boundary value
is the sum of jump amplitudes. Its outward Fick flux weights each jump
by the inverse square root of its elapsed time. This derives a memory
law for piecewise constant boundary data between jumps. A continuous
history and the coupled longitudinal grain-boundary evolution remain
separate.
-/

set_option autoImplicit false
namespace Coelestis.DefectsDiffusion

/-- Bulk response to the jumps that have occurred before the observation time. -/
noncomputable def fisherStepBulk {ι : Type*} (active : Finset ι)
    (D : ℝ) (time jump : ι → ℝ) (t x : ℝ) : ℝ :=
  ∑ i ∈ active, diffusionCoupleProfile (2 * jump i) 0 D (t - time i) x

/-- The delayed superposition satisfies the bulk heat equation between jumps. -/
theorem fisher_step_heat {ι : Type*} (active : Finset ι) (D t x : ℝ)
    (time jump : ι → ℝ) (hD : 0 < D) (ht : ∀ i ∈ active, time i < t) :
    HasDerivAt (fun s => fisherStepBulk active D time jump s x)
      (D * deriv (deriv (fisherStepBulk active D time jump t)) x) t := by
  let f := fun i => diffusionCoupleProfile (2 * jump i) 0 D (t - time i)
  have hPDE (i : ι) (hi : i ∈ active) (y : ℝ) :=
    diffusionCouple_diffusion_equation (c₁ := 2 * jump i) (c₂ := 0)
      hD (sub_pos.mpr (ht i hi)) y
  have hTime (i : ι) (hi : i ∈ active) :
      HasDerivAt (fun s => diffusionCoupleProfile (2 * jump i) 0 D (s - time i) x)
        (D * deriv (deriv (f i)) x) t := by
    simpa only [Function.comp_def, f, mul_one] using
      ((hPDE i hi x).2.comp t ((hasDerivAt_id' t).sub_const (time i)))
  have hFirst : deriv (fisherStepBulk active D time jump t) =
      fun y => ∑ i ∈ active, deriv (f i) y := by
    funext y
    unfold fisherStepBulk
    exact deriv_fun_sum fun i hi => ((hPDE i hi y).1.differentiable (by norm_num)) y
  have hSecond : deriv (deriv (fisherStepBulk active D time jump t)) x =
      ∑ i ∈ active, deriv (deriv (f i)) x := by
    rw [hFirst]
    apply deriv_fun_sum
    intro i hi
    change DifferentiableAt ℝ (deriv (diffusionCoupleProfile
      (2 * jump i) 0 D (t - time i))) x
    rw [deriv_diffusionCoupleProfile_x hD (sub_pos.mpr (ht i hi))]
    exact (thinFilmProfile_hasDerivAt_x hD (sub_pos.mpr (ht i hi)) x).differentiableAt
  rw [hSecond, Finset.mul_sum]
  exact HasDerivAt.fun_sum hTime

/-- Wall concentration and one-face flux for a finite step history. -/
theorem fisher_step_wall_flux {ι : Type*} (active : Finset ι) (D t : ℝ)
    (time jump : ι → ℝ) (hD : 0 < D) (ht : ∀ i ∈ active, time i < t) :
    fisherStepBulk active D time jump t 0 = ∑ i ∈ active, jump i ∧
      -D * deriv (fisherStepBulk active D time jump t) 0 =
        ∑ i ∈ active, D * jump i / (Real.sqrt Real.pi * Real.sqrt (D * (t - time i))) := by
  constructor
  · unfold fisherStepBulk
    apply Finset.sum_congr rfl
    intro i _
    simp [diffusionCoupleProfile, erf] <;> ring
  · unfold fisherStepBulk
    rw [deriv_fun_sum, Finset.mul_sum]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [deriv_diffusionCoupleProfile_x hD (sub_pos.mpr (ht i hi)), thinFilmProfile,
        sqrt_pi_mul]
      simp <;> ring
    · intro i hi
      exact (diffusionCoupleProfile_hasDerivAt_x hD (sub_pos.mpr (ht i hi)) 0).differentiableAt

end Coelestis.DefectsDiffusion
