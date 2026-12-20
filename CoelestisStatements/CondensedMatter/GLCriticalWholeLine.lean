import CoelestisStatements.CondensedMatter.GLPlanarScalarReconstruction

/-!
# CD-20 · Whole-line critical planar interface

Use u(s) = exp(−exp s) to resolve both singular endpoints. The physical
coordinate has derivative √2 exp(s)/A(u(s)). Since exp(−2z) ≤ 1/(1+2z)
for z>0, the denominator is at most 2z. The coordinate is therefore
onto the whole real line. Inverting it constructs the critical profile
without assuming a heteroclinic solution. Global minimization away from
criticality is separate.
-/

set_option autoImplicit false
open Set Filter
open scoped Topology
namespace Coelestis.CondensedMatter

noncomputable def glParam (s : ℝ) : ℝ := Real.exp (-Real.exp s)

noncomputable def glClockRate (s : ℝ) : ℝ :=
  Real.sqrt 2 * Real.exp s / glCriticalPotential (glParam s)

/-- A uniform clock bound resolves both ends of the physical line. -/
theorem gl_clock_rate_lower (s : ℝ) : 1/2 ≤ glClockRate s := by
  let z := Real.exp s
  have hz : 0 < z := Real.exp_pos _
  have hu : glParam s < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hz)
  have ha := gl_critical_potential_pos (u := glParam s) (Real.exp_pos _) hu
  have hsq : glParam s ^ 2 = (Real.exp (2*z))⁻¹ := by
    rw [glParam, pow_two, ← Real.exp_add, ← Real.exp_neg]
    congr 1 <;> dsimp [z] <;> ring
  have hbound : (Real.exp (2*z))⁻¹ ≤ (1+2*z)⁻¹ :=
    inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (2*z)])
  have hb : glCriticalPotential (glParam s) ≤ 2*z := by
    unfold glCriticalPotential
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [hsq, glParam, Real.log_exp]
    change (Real.exp (2*z))⁻¹ - 1 - 2*(-z) ≤ (2*z)^2
    have ht : (1+2*z)⁻¹ ≤ (2*z)^2 + 1 - 2*z := by
      rw [← one_div, div_le_iff₀ (by positivity : 0 < 1+2*z)]
      nlinarith [show 0 < z^3 by positivity]
    linarith
  rw [glClockRate, le_div_iff₀ ha]
  have hr : 1 ≤ Real.sqrt 2 := by
    simpa using Real.sqrt_le_sqrt (by norm_num : (1:ℝ) ≤ 2)
  change _ ≤ Real.sqrt 2 * z
  nlinarith [mul_le_mul_of_nonneg_right hr hz.le]

/-- The inverse clock exists globally and has the reciprocal derivative. -/
theorem gl_inverse_clock :
    ∃ e : ℝ ≃o ℝ, ∀ x, HasDerivAt (fun t => e t) (glClockRate (e x))⁻¹ x := by
  have hc : Continuous glClockRate := by
    have hp : Continuous glParam := by unfold glParam; fun_prop
    have ha : Continuous (fun x => glCriticalPotential (glParam x)) := by
      unfold glCriticalPotential
      exact (((hp.pow 2).sub continuous_const).sub
        (continuous_const.mul (hp.log (fun _ => (Real.exp_pos _).ne')))).sqrt
    exact (continuous_const.mul Real.continuous_exp).div ha (fun x =>
      (gl_critical_potential_pos (Real.exp_pos _) (show glParam x < 1 from
        Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos x)))).ne')
  let F := fun s => ∫ t in (0:ℝ)..s, glClockRate t
  have hd (s : ℝ) : HasDerivAt F (glClockRate s) s :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hp (s) : 0 < glClockRate s := lt_of_lt_of_le (by norm_num) (gl_clock_rate_lower s)
  have hm : StrictMono F := strictMono_of_deriv_pos fun s => by rw [(hd s).deriv]; exact hp s
  have slope : Monotone (fun s => F s - s * (1/2)) := by
    have d (s : ℝ) : HasDerivAt (fun t => F t - t * (1/2)) (glClockRate s - 1/2) s := by
      simpa only [id_eq, one_mul] using
        (hd s).fun_sub ((hasDerivAt_id' s).mul_const (1/2))
    exact monotone_of_hasDerivAt_nonneg d fun s => sub_nonneg.mpr (gl_clock_rate_lower s)
  have sur : Function.Surjective F := by
    intro y
    have h0 : F 0 = 0 := by simp [F]
    have l := slope (show -(2*|y|) ≤ 0 by exact neg_nonpos.mpr (by positivity))
    have r := slope (show 0 ≤ 2*|y| by positivity)
    change F (-(2*|y|)) - (-(2*|y|)) * (1/2) ≤ F 0 - 0 * (1/2) at l
    change F 0 - 0 * (1/2) ≤ F (2*|y|) - (2*|y|) * (1/2) at r
    apply intermediate_value_univ (-(2*|y|)) (2*|y|) (continuous_iff_continuousAt.mpr
      (fun s => (hd s).continuousAt))
    exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  let e := StrictMono.orderIsoOfSurjective F hm sur
  refine ⟨e.symm, fun x => ?_⟩
  exact (hd (e.symm x)).of_local_left_inverse e.symm.continuous.continuousAt
    (hp _).ne' (Eventually.of_forall fun t => e.apply_symm_apply t)

/-- Global Bogomolny profile, with a superconducting left end and a normal right end. -/
theorem gl_critical_whole_line :
    ∃ f A : ℝ → ℝ, (∀ x, 0 < f x ∧ f x < 1 ∧ 0 < A x) ∧
      (∀ x, HasDerivAt f (-(A x * f x) / Real.sqrt 2) x) ∧
      (∀ x, HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x) ∧
      Tendsto f atBot (𝓝 1) ∧ Tendsto f atTop (𝓝 0) ∧
      Tendsto A atBot (𝓝 0) ∧ Tendsto (deriv A) atTop (𝓝 (1 / Real.sqrt 2)) ∧
      (∀ x, A x * f x ≤ 2 * Real.sqrt 2) := by
  obtain ⟨e,he⟩ := gl_inverse_clock
  let f := fun x => glParam (e x)
  let A := fun x => glCriticalPotential (f x)
  have hf (x) : 0 < f x := Real.exp_pos _
  have hu (x) : f x < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (Real.exp_pos _))
  have ha (x) : 0 < A x := gl_critical_potential_pos (hf x) (hu x)
  have df (x) : HasDerivAt f (-(A x * f x) / Real.sqrt 2) x := by
    apply (he x).exp.neg.exp.congr_deriv
    change f x * -(Real.exp (e x) * (Real.sqrt 2 * Real.exp (e x) / A x)⁻¹) = _
    field_simp [(ha x).ne', (Real.exp_pos (e x)).ne', Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2)] <;> ring
  have da (x) : HasDerivAt A ((1 - f x ^ 2) / Real.sqrt 2) x :=
    gl_critical_scalar_reconstruction f x (hf x) (hu x) (df x)
  have left : Tendsto f atBot (𝓝 1) := by
    have h := (Real.tendsto_exp_atBot.comp e.tendsto_atBot).neg
    simpa [f, glParam, Function.comp_def] using
      (Real.continuous_exp.continuousAt.tendsto.comp h)
  have right : Tendsto f atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.comp e.tendsto_atTop))
  refine ⟨f,A,fun x => ⟨hf x,hu x,ha x⟩,df,da,left,right,?_,?_,?_⟩
  · simpa [A, glCriticalPotential] using (((left.pow 2).sub_const 1).sub
      ((left.log one_ne_zero).const_mul 2)).sqrt
  · have eq : deriv A = fun x => (1 - f x ^ 2) / Real.sqrt 2 := funext fun x => (da x).deriv
    rw [eq]
    simpa using ((right.pow 2).const_sub 1).div_const (Real.sqrt 2)
  · intro x
    have h := (le_div_iff₀ (ha x)).mp (gl_clock_rate_lower (e x))
    have hb : A x ≤ 2 * Real.sqrt 2 * Real.exp (e x) := by linarith
    have hg : Real.exp (e x) ≤ Real.exp (Real.exp (e x)) := by
      linarith [Real.add_one_le_exp (Real.exp (e x))]
    change A x * Real.exp (-Real.exp (e x)) ≤ _
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact hb.trans (mul_le_mul_of_nonneg_left hg (by positivity))

end Coelestis.CondensedMatter
