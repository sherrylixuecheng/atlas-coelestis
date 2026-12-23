import Coelestis.CondensedMatter.GLPlanarCompetitor

/-!
Tests for CD-20 (sign of the whole-line energy of a planar competitor).

Non-vacuity of `gl_planar_competitor_nonneg`: the uniform superconducting profile
f = 1, A = 0 at κ = 1/2 satisfies every hypothesis, with limiting energy 0.
Partial witness for `gl_planar_competitor_pos`: the Fermi-type kink
f(x) = (1 + eˣ)⁻¹ with A = 0 satisfies the regularity, endpoint-limit and
boundary hypotheses together with the strict κ condition; the convergence of its
whole-line energy (`hEnergy`) is not constructed here.
Known answer: the energy density of the field-free normal state is 1/2.
-/

set_option autoImplicit false

open Filter
open scoped Topology

namespace Coelestis.CondensedMatter

/-- The uniform superconducting profile has zero energy on every symmetric interval. -/
private lemma glTestUniformEnergy :
    Tendsto (fun n : ℕ => ∫ _x in -(n : ℝ)..(n : ℝ), glPlanarDensity (1 / 2) 1 0 0 0)
      atTop (𝓝 0) := by
  simpa [glPlanarDensity] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))

-- Non-vacuity witness: all hypotheses of `gl_planar_competitor_nonneg` hold
-- together for the uniform superconducting profile at κ = 1/2.
example : ∃ E : ℝ,
    Tendsto (fun n : ℕ => ∫ _x in -(n : ℝ)..(n : ℝ), glPlanarDensity (1 / 2) 1 0 0 0)
      atTop (𝓝 E) ∧ 0 ≤ E :=
  ⟨0, glTestUniformEnergy,
    gl_planar_competitor_nonneg (1 / 2) 0 (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      (fun x => hasDerivAt_const x 1) (fun x => hasDerivAt_const x 0)
      continuous_const continuous_const
      (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0)))
      (by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)))
      glTestUniformEnergy (by norm_num)⟩

/-- Fermi-type kink from the superconducting value 1 to the normal value 0. -/
private noncomputable def glTestKink (x : ℝ) : ℝ := (1 + Real.exp x)⁻¹

/-- Its derivative. -/
private noncomputable def glTestKinkDeriv (x : ℝ) : ℝ :=
  -Real.exp x / (1 + Real.exp x) ^ 2

private lemma glTestKink_hasDerivAt (x : ℝ) :
    HasDerivAt glTestKink (glTestKinkDeriv x) x := by
  show HasDerivAt (fun y => (1 + Real.exp y)⁻¹) (-Real.exp x / (1 + Real.exp x) ^ 2) x
  exact ((Real.hasDerivAt_exp x).const_add 1).inv (by positivity : (0 : ℝ) < 1 + Real.exp x).ne'

private lemma glTestKinkDeriv_continuous : Continuous glTestKinkDeriv := by
  show Continuous fun x => -Real.exp x / (1 + Real.exp x) ^ 2
  exact Continuous.div₀ (by fun_prop) (by fun_prop)
    fun x => (by positivity : (0 : ℝ) < (1 + Real.exp x) ^ 2).ne'

private lemma glTestKink_atBot : Tendsto glTestKink atBot (𝓝 1) := by
  have h : Tendsto (fun x => 1 + Real.exp x) atBot (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add Real.tendsto_exp_atBot
  change Tendsto (fun x => (1 + Real.exp x)⁻¹) atBot (𝓝 1)
  simpa using h.inv₀ (by norm_num)

private lemma glTestKink_atTop : Tendsto glTestKink atTop (𝓝 0) := by
  show Tendsto (fun x => (1 + Real.exp x)⁻¹) atTop (𝓝 0)
  exact (tendsto_atTop_add_const_left atTop 1 Real.tendsto_exp_atTop).inv_tendsto_atTop

-- Partial witness for `gl_planar_competitor_pos`: every hypothesis except the
-- convergence of the whole-line energy holds together for the kink with A = 0.
example :
    (∀ x, HasDerivAt glTestKink (glTestKinkDeriv x) x) ∧
      (∀ x, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 x) ∧
      Continuous glTestKinkDeriv ∧ Continuous (fun _ : ℝ => (0 : ℝ)) ∧
      Tendsto glTestKink atBot (𝓝 1) ∧ Tendsto glTestKink atTop (𝓝 0) ∧
      Tendsto (fun x => (0 : ℝ) * glTestKink x ^ 2) atBot (𝓝 0) ∧
      Tendsto (fun x => (0 : ℝ) * glTestKink x ^ 2) atTop (𝓝 0) ∧
      0 < (((1 : ℝ) / 2) ^ 2)⁻¹ - 2 :=
  ⟨glTestKink_hasDerivAt, fun x => hasDerivAt_const x 0, glTestKinkDeriv_continuous,
    continuous_const, glTestKink_atBot, glTestKink_atTop,
    by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atBot (𝓝 0)),
    by simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0)),
    by norm_num⟩

-- Known answer: the field-free normal state f = 0 carries condensation density 1/2.
example (κ : ℝ) : glPlanarDensity κ 0 0 0 0 = 1 / 2 := by
  norm_num [glPlanarDensity]

end Coelestis.CondensedMatter

open Filter
open scoped Topology

namespace GLTest
open Coelestis.CondensedMatter

-- The normal state f = 0 in the critical field A = x/√2 has zero density pointwise
-- (1/2 - 1 + 1/2) although A is not constant.
private theorem normal_density (κ x : ℝ) :
    glPlanarDensity κ 0 0 (x / Real.sqrt 2) (1 / Real.sqrt 2) = 0 := by
  have h1 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have h2 : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by field_simp
  simp only [glPlanarDensity]
  rw [h1, h2]
  ring

-- Hypothesis witness: every assumption of the theorem holds for the normal state above, whose
-- energy limit is 0 by direct computation; the theorem's bound `0 ≤ E` is then `0 ≤ 0`.
example : ∃ E : ℝ, Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity (1 / 2) ((fun _ : ℝ => (0 : ℝ)) x) 0 (x / Real.sqrt 2) (1 / Real.sqrt 2))
      atTop (𝓝 E) ∧ 0 ≤ E := by
  have hE : Tendsto (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
      glPlanarDensity (1 / 2) ((fun _ : ℝ => (0 : ℝ)) x) 0 (x / Real.sqrt 2) (1 / Real.sqrt 2))
      atTop (𝓝 0) := by
    have hz : (fun n : ℕ => ∫ x in -(n : ℝ)..(n : ℝ),
        glPlanarDensity (1 / 2) ((fun _ : ℝ => (0 : ℝ)) x) 0 (x / Real.sqrt 2)
          (1 / Real.sqrt 2)) = fun _ => 0 := by
      funext n
      simp only [normal_density, intervalIntegral.integral_zero]
    rw [hz]
    exact tendsto_const_nhds
  exact ⟨0, hE, gl_planar_competitor_nonneg (1 / 2) 0 (fun _ => 0) (fun _ => 0)
    (fun x => x / Real.sqrt 2) (fun _ => 1 / Real.sqrt 2)
    (fun x => hasDerivAt_const x 0)
    (fun x => by simpa using (hasDerivAt_id x).div_const (Real.sqrt 2))
    continuous_const continuous_const
    (by simp)
    (by simp)
    hE (by norm_num)⟩

end GLTest
