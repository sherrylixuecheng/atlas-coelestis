import CoelestisStatements.CondensedMatter.GLCriticalWholeLine
import CoelestisStatements.CondensedMatter.GLCriticalGradient
import CoelestisStatements.CondensedMatter.GLPlanarInterfaceIntegral

/-!
# CD-20 · An admissible planar interface with exact whole-line energy

Use symmetric interval exhaustion for the Gibbs integral. The boundary
term tends to zero at the normal end by the uniform bound on A f.
The critical interface yields one and the same positive gradient
integral L for every κ, so its energy is (κ⁻²−2)L.
The critical profile is therefore an admissible trial state for every κ, and on
the supercritical side it gives a strictly negative upper bound on the energy.
-/

set_option autoImplicit false
open Filter Set
open scoped Topology
namespace Coelestis.CondensedMatter

/-- Smooth interfaces with superconducting and normal end conditions.
The boundary decay is stated explicitly, as is the chosen exhaustion. -/
def glInterfaceEnergies (κ : ℝ) : Set ℝ :=
  {E | ∃ f df A dA : ℝ → ℝ,
    (∀ x, HasDerivAt f (df x) x) ∧ (∀ x, HasDerivAt A (dA x) x) ∧
    Continuous df ∧ Continuous dA ∧
    Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 0) ∧
    Tendsto A atBot (𝓝 0) ∧ Tendsto dA atBot (𝓝 0) ∧
    Tendsto dA atTop (𝓝 (1 / Real.sqrt 2)) ∧
    Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0) ∧
    Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => ∫ x in -(n:ℝ)..(n:ℝ),
      glPlanarDensity κ (f x) (df x) (A x) (dA x)) atTop (𝓝 E)}

/-- No profile, gradient integrability or endpoint correction is assumed. -/
theorem gl_exact_whole_line_trial :
    ∃ L : ℝ, 0 < L ∧ ∀ κ : ℝ, ((κ^2)⁻¹ - 2) * L ∈ glInterfaceEnergies κ := by
  obtain ⟨f,A,h,df',da',fl,fr,al,_,bound⟩ := gl_critical_whole_line
  let df := fun x => -(A x * f x) / Real.sqrt 2
  let dA := fun x => (1 - f x ^ 2) / Real.sqrt 2
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x => (df' x).continuousAt
  have ca : Continuous A := continuous_iff_continuousAt.mpr fun x => (da' x).continuousAt
  have cd : Continuous df := by unfold df; fun_prop
  have cb : Continuous dA := by unfold dA; fun_prop
  have hr : 0 < Real.sqrt 2 := by positivity
  have neg (x) : df x < 0 := div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (h x).2.2 (h x).1)) hr
  have low (x) : -2 ≤ df x := (le_div_iff₀ hr).mpr (by linarith [bound x])
  obtain ⟨L,hl,lim⟩ := gl_critical_gradient_limit f df (fun x => ⟨(h x).1,(h x).2.1⟩)
    df' cd neg low
  have bl : Tendsto (fun x => A x * f x ^ 2) atBot (𝓝 0) := by
    simpa using al.mul (fl.pow 2)
  have br : Tendsto (fun x => A x * f x ^ 2) atTop (𝓝 0) := by
    have up : Tendsto (fun x => 2 * Real.sqrt 2 * f x) atTop (𝓝 0) := by
      simpa using fr.const_mul (2 * Real.sqrt 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
      (fun x => mul_nonneg (h x).2.2.le (sq_nonneg _)) ?_
    intro x
    change A x * f x ^ 2 ≤ 2 * Real.sqrt 2 * f x
    rw [pow_two, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (bound x) (h x).1.le
  refine ⟨L,hl,fun κ => ⟨f,df,A,dA,df',da',cd,cb,fl,fr,al,?_,?_,bl,br,?_⟩⟩
  · simpa [dA] using ((fl.pow 2).const_sub 1).div_const (Real.sqrt 2)
  · simpa [dA] using ((fr.pow 2).const_sub 1).div_const (Real.sqrt 2)
  · have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have b := ((br.comp ht).sub (bl.comp (tendsto_neg_atTop_atBot.comp ht))).const_mul
      (Real.sqrt 2)
    have lim' := (lim.const_mul ((κ^2)⁻¹ - 2)).sub b
    rw [sub_zero, mul_zero, sub_zero] at lim'
    refine lim'.congr (fun n => ?_)
    have e := glPlanar_integrated_bogomolny κ (-(n:ℝ)) (n:ℝ) f df A dA df' da' cd cb
    have hg (x) : Real.sqrt 2 * df x + A x * f x = 0 := by
      unfold df
      rw [mul_div_cancel₀ _ hr.ne', neg_add_cancel]
    simp only [dA, sub_self, hg, zero_pow (by decide : 2 ≠ 0), add_zero,
      intervalIntegral.integral_zero, zero_add] at e
    exact (eq_sub_of_add_eq e).symm

end Coelestis.CondensedMatter
