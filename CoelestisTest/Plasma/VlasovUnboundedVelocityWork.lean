import Coelestis.Plasma.VlasovUnboundedVelocityWork

set_option autoImplicit false

namespace CoelestisTest.Plasma

open Coelestis.Plasma MeasureTheory Filter
open scoped Topology

example : (∫ v : ℝ, v ^ 2 / 2 * 0) = -(∫ v : ℝ, v * 0) :=
  vlasov_velocity_moment_parts (fun _ => 0) (fun _ => 0)
    (fun v => hasDerivAt_const v 0) (by simp) (by simp) (by simp)
    (by simp)

/-- A Gaussian velocity profile, nonzero everywhere and with unbounded support. -/
private noncomputable def gaussF (v : ℝ) : ℝ := Real.exp (-v ^ 2)

/-- Its velocity derivative. -/
private noncomputable def gaussDF (v : ℝ) : ℝ := -2 * v * Real.exp (-v ^ 2)

private lemma gaussF_hasDerivAt (v : ℝ) : HasDerivAt gaussF (gaussDF v) v := by
  show HasDerivAt (fun x => Real.exp (-x ^ 2)) _ v
  have h := ((hasDerivAt_pow 2 v).neg).exp
  simp only [Pi.neg_apply] at h
  convert h using 1
  show -2 * v * Real.exp (-v ^ 2) = _
  push_cast
  ring

private lemma gauss_moment_integrable : Integrable fun v : ℝ => v ^ 2 / 2 * gaussDF v := by
  have h3 : Integrable fun v : ℝ => v ^ (3 : ℝ) * Real.exp (-1 * v ^ 2) :=
    integrable_rpow_mul_exp_neg_mul_sq one_pos (by norm_num)
  refine (h3.const_mul (-1)).congr (ae_of_all _ fun v => ?_)
  have hv : v ^ (3 : ℝ) = v ^ (3 : ℕ) := by exact_mod_cast Real.rpow_natCast v 3
  simp only [gaussDF, hv]
  ring_nf

private lemma gauss_current_integrable : Integrable fun v : ℝ => v * gaussF v := by
  refine (integrable_mul_exp_neg_mul_sq one_pos).congr (ae_of_all _ fun v => ?_)
  simp only [gaussF]
  ring_nf

private lemma gauss_decay : Tendsto (fun v : ℝ => v ^ 2 / 2 * gaussF v) (Filter.cocompact ℝ) (𝓝 0) := by
  have h := (tendsto_rpow_abs_mul_exp_neg_mul_sq_cocompact one_pos (2 : ℝ)).const_mul (1 / 2 : ℝ)
  rw [mul_zero] at h
  refine h.congr fun v => ?_
  rw [Real.rpow_two, sq_abs]
  simp only [gaussF]
  ring_nf

/-- Velocity integration by parts holds for a Gaussian, which has unbounded
support and nonzero values everywhere. -/
example : (∫ v, v ^ 2 / 2 * gaussDF v) = -(∫ v, v * gaussF v) :=
  vlasov_velocity_moment_parts gaussF gaussDF gaussF_hasDerivAt
    gauss_moment_integrable gauss_current_integrable
    (gauss_decay.mono_left atTop_le_cocompact) (gauss_decay.mono_left atBot_le_cocompact)

/-- The headline theorem applies to a spatially uniform Gaussian snapshot in the
unit field `E = 1`, with `∂ₜf = -E ∂ᵥf` from the Vlasov equation. With
`K t = t W`, where `W` is the time integral of the kinetic density, uniqueness
of derivatives turns the conclusion into a nontrivial identity: the kinetic
power equals the electrostatic work. -/
example :
    (∫ x in (0 : ℝ)..1, ∫ v, v ^ 2 / 2 * -gaussDF v) =
      ∫ x in (0 : ℝ)..1, (1 : ℝ) * ∫ v, v * gaussF v := by
  set W : ℝ := ∫ x in (0 : ℝ)..1, ∫ v, v ^ 2 / 2 * -gaussDF v with hW
  have htime : HasDerivAt (fun s : ℝ => s * W) W 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const W
  have hmom : ∀ _x : ℝ, Integrable fun v : ℝ => v ^ 2 / 2 * gaussDF v :=
    fun _ => gauss_moment_integrable
  have h := vlasov_unbounded_periodic_kinetic_work
    (f := fun _ v => gaussF v) (ft := fun _ v => -gaussDF v) (fx := fun _ _ => 0)
    (fv := fun _ v => gaussDF v) (E := fun _ => 1) (K := fun s => s * W) (t := 0)
    (fun x _ => hasDerivAt_const x _) (fun _ v => gaussF_hasDerivAt v)
    (fun _ _ => by ring) (fun _ => rfl) (by simp) (by simp) hmom
    (fun _ => gauss_current_integrable)
    (fun _ => gauss_decay.mono_left atTop_le_cocompact)
    (fun _ => gauss_decay.mono_left atBot_le_cocompact)
    (by simp) (by simp) (continuous_const.intervalIntegrable _ _) htime
  exact htime.unique h

end CoelestisTest.Plasma
