import Coelestis.Plasma.VlasovPoissonSelfConsistentEnergy

/-!
# PL-05 · Tests for the self-consistent Vlasov–Poisson energy

* Witness: the field `E(t, x) = t x` with density `ρ(t, x) = t`, background `0` and current
  `j(t, x) = -x` satisfies Gauss's law and the continuity equation, so
  `vlasov_poisson_mixed_field_derivative` applies and gives the nonzero mixed derivative `1`.
* Known answer: the velocity moment `vlasovDensity` of the Maxwellian `f = exp(-v²)` is `√π`.
-/

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma

example (t x : ℝ) :
    HasDerivAt (fun y => fderiv ℝ (fun z : ℝ × ℝ => z.1 * z.2) (t, y) (1, 0)) 1 x := by
  let E : ℝ × ℝ → ℝ := fun z => z.1 * z.2
  let ρ : ℝ → ℝ → ℝ := fun s _ => s
  let j : ℝ → ℝ → ℝ := fun _ y => -y
  have hE : ContDiff ℝ 2 E := contDiff_fst.mul contDiff_snd
  have hGauss (s y : ℝ) : fderiv ℝ E (s, y) (0, 1) = ρ s y - 0 := by
    have hd := (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, y))).mul (hasFDerivAt_snd (𝕜 := ℝ) (p := (s, y)))
    change HasFDerivAt E _ (s, y) at hd
    rw [hd.fderiv]
    simp [ρ, ContinuousLinearMap.smul_apply]
  have hj (s y : ℝ) : deriv (j s) y = -1 := (hasDerivAt_id' y).neg.deriv
  have hCont (s y : ℝ) : HasDerivAt (fun u => ρ u y) (-deriv (j s) y) s := by
    rw [hj s y, neg_neg]
    exact hasDerivAt_id' s
  simpa only [hj, neg_neg] using vlasov_poisson_mixed_field_derivative E ρ j 0 hE hGauss hCont t x

/-- Known answer: the density of the Maxwellian `exp(-v²)` is the Gaussian integral `√π`. -/
example (t x : ℝ) :
    vlasovDensity (fun _ _ v => Real.exp (-v ^ 2)) t x = Real.sqrt Real.pi := by
  have h := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h
  simpa [vlasovDensity] using h

open MeasureTheory Filter
open scoped Topology

/-- The Maxwellian `exp(-v²)` decays at both velocity infinities. -/
private lemma pl42_decay :
    Tendsto (fun v : ℝ => Real.exp (-v ^ 2)) (cocompact ℝ) (𝓝 0) :=
  (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_pos (0 : ℝ)).congr fun v => by simp

/-- Its second moment weight also decays. -/
private lemma pl42_weighted_decay :
    Tendsto (fun v : ℝ => v ^ 2 / 2 * Real.exp (-v ^ 2)) (cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_pos (2 : ℝ)).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun v => ?_
  rw [Real.rpow_two, sq_abs]
  ring_nf

private lemma pl42_current_integrable :
    Integrable fun v : ℝ => v * Real.exp (-v ^ 2) :=
  (integrable_mul_exp_neg_mul_sq one_pos).congr (ae_of_all _ fun v => by ring_nf)

private lemma pl42_flux_integrable :
    Integrable fun v : ℝ => -2 * v * Real.exp (-v ^ 2) :=
  (pl42_current_integrable.const_mul (-2)).congr (ae_of_all _ fun v => by ring)

private lemma pl42_moment_integrable :
    Integrable fun v : ℝ => v ^ 2 / 2 * (-2 * v * Real.exp (-v ^ 2)) := by
  have h3 : Integrable fun v : ℝ => v ^ (3 : ℝ) * Real.exp (-1 * v ^ 2) :=
    integrable_rpow_mul_exp_neg_mul_sq one_pos (by norm_num)
  refine (h3.const_mul (-1)).congr (ae_of_all _ fun v => ?_)
  have hv : v ^ (3 : ℝ) = v ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast v 3
  simp only [hv]
  ring_nf

private lemma pl42_hasDerivAt (v : ℝ) :
    HasDerivAt (fun w : ℝ => Real.exp (-w ^ 2)) (-2 * v * Real.exp (-v ^ 2)) v := by
  have h := ((hasDerivAt_pow 2 v).neg).exp
  simp only [Pi.neg_apply] at h
  convert h using 1
  push_cast
  ring

private lemma pl42_density (t x : ℝ) :
    vlasovDensity (fun _ _ v => Real.exp (-v ^ 2)) t x = Real.sqrt Real.pi := by
  have h := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h
  simpa [vlasovDensity] using h

/-- Non-vacuity of the headline energy theorem with a nonzero distribution: the spatially
uniform Maxwellian `exp(-v²)` with neutralizing background `√π` and zero field. Every
hypothesis, including Gauss's law with nonzero density and the velocity decay and moment
integrability conditions on an unbounded velocity line, is discharged. -/
example (t s : ℝ) :
    vlasovKineticEnergy (fun _ _ v => Real.exp (-v ^ 2)) t +
        (∫ x in (0 : ℝ)..1, ((fun _ : ℝ × ℝ => (0 : ℝ)) (t, x)) ^ 2 / 2) =
      vlasovKineticEnergy (fun _ _ v => Real.exp (-v ^ 2)) s +
        (∫ x in (0 : ℝ)..1, ((fun _ : ℝ × ℝ => (0 : ℝ)) (s, x)) ^ 2 / 2) :=
  vlasov_poisson_unbounded_total_energy (fun _ _ v => Real.exp (-v ^ 2)) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ v => -2 * v * Real.exp (-v ^ 2)) (fun _ => 0) (Real.sqrt Real.pi)
    contDiff_const (fun _ => by simp)
    (fun t x => by rw [pl42_density]; simp)
    (fun _ x _ => hasDerivAt_const x _) (fun _ _ v => pl42_hasDerivAt v)
    (fun _ _ _ => by ring) (fun _ _ => rfl)
    (fun t x => by
      show HasDerivAt (fun _ : ℝ => ∫ v : ℝ, Real.exp (-v ^ 2)) (∫ _v : ℝ, (0 : ℝ)) t
      rw [integral_zero]
      exact hasDerivAt_const _ _)
    (fun t x => by
      show HasDerivAt (fun _ : ℝ => ∫ v : ℝ, v * Real.exp (-v ^ 2)) (∫ v : ℝ, v * (0 : ℝ)) x
      simp only [mul_zero, integral_zero]
      exact hasDerivAt_const _ _)
    (fun _ _ => pl42_flux_integrable) (fun _ _ => by simp)
    (fun _ _ => pl42_decay.mono_left atTop_le_cocompact)
    (fun _ _ => pl42_decay.mono_left atBot_le_cocompact)
    (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ _ => pl42_moment_integrable) (fun _ _ => pl42_current_integrable)
    (fun _ _ => pl42_weighted_decay.mono_left atTop_le_cocompact)
    (fun _ _ => pl42_weighted_decay.mono_left atBot_le_cocompact)
    (fun _ => by simp) (fun _ => by simp) (fun _ => by simp)
    (fun t => by
      show HasDerivAt (fun _ : ℝ => ∫ x in (0 : ℝ)..1, ∫ v : ℝ, v ^ 2 / 2 * Real.exp (-v ^ 2))
        (∫ x in (0 : ℝ)..1, ∫ v : ℝ, v ^ 2 / 2 * (0 : ℝ)) t
      simp only [mul_zero, integral_zero, intervalIntegral.integral_zero]
      exact hasDerivAt_const _ _)
    (fun t => by simpa using hasDerivAt_const t (0 : ℝ))
    t s

/-- Non-vacuity of the Casimir theorem with `G = id` on the same nonzero Maxwellian. -/
example (t s : ℝ) :
    (∫ x in (0 : ℝ)..1, ∫ v, (fun y : ℝ => y) ((fun _ _ v => Real.exp (-v ^ 2)) t x v)) =
      ∫ x in (0 : ℝ)..1, ∫ v, (fun y : ℝ => y) ((fun _ _ v => Real.exp (-v ^ 2)) s x v) := by
  have hd : ∀ y : ℝ, deriv (fun y : ℝ => y) y = 1 := fun y => deriv_id y
  exact vlasov_unbounded_periodic_casimir (fun _ _ v => Real.exp (-v ^ 2)) (fun _ _ _ => 0)
    (fun _ _ _ => 0) (fun _ _ v => -2 * v * Real.exp (-v ^ 2)) (fun _ => 0) (fun y => y)
    differentiable_id (fun _ _ v => pl42_hasDerivAt v) (fun _ _ _ => by ring) (fun _ _ => rfl)
    (fun _ _ => by simp only [hd, one_mul]; exact pl42_flux_integrable)
    (fun _ _ => by simp)
    (fun _ _ => pl42_decay.mono_left atTop_le_cocompact)
    (fun _ _ => pl42_decay.mono_left atBot_le_cocompact)
    (fun t x => by
      simp only [mul_zero, integral_zero]
      exact hasDerivAt_const _ _)
    (fun t x => by
      simp only [mul_zero, integral_zero]
      exact hasDerivAt_const _ _)
    (fun _ => by simp)
    (fun t => by
      simp only [mul_zero, integral_zero, intervalIntegral.integral_zero]
      exact hasDerivAt_const _ _)
    t s

end CoelestisTest.Plasma
