import CoelestisStatements.Plasma.PenroseSingleSignChange

/-!
# PL-13 · Growing Vlasov–Poisson modes for an even single-sign-change quotient

The normalized one-dimensional electrostatic Fourier equations with field of
unit amplitude determine the velocity perturbation. For even integrable
g(v) with equilibrium derivative v g(v), the growing-mode velocity pole
lies off the real axis and the perturbation is integrable. Pairing reflected
velocities recovers the symmetric Penrose response. The existing root
criterion then gives necessity and sufficiency for growing normal modes in
this sign class. The equations here are in Fourier variables. General
equilibrium profiles and an initial-value stability theorem are separate.
-/

set_option autoImplicit false
namespace Coelestis.Plasma

open MeasureTheory Filter

/-- The velocity profile determined by the Fourier Vlasov equation at unit field. -/
noncomputable def penroseModeProfile (g : ℝ → ℝ) (z : ℂ) (v : ℝ) : ℂ :=
  (g v : ℂ) * ((v : ℂ) / ((v : ℂ) - z))

private theorem penrose_mode_sub_ne (z : ℂ) (hz : 0 < z.im) (v : ℝ) :
    (v : ℂ) - z ≠ 0 := by
  intro h
  have hi := congrArg Complex.im (sub_eq_zero.mp h)
  exact hz.ne' (by simpa using hi.symm)

private theorem penrose_mode_profile_integrable (g : ℝ → ℝ) (hg : Integrable g)
    (z : ℂ) (hz : 0 < z.im) : Integrable (penroseModeProfile g z) := by
  let W := fun v : ℝ => (v : ℂ) / ((v : ℂ) - z)
  let C := 1 + ‖z‖ / z.im
  have hW : Continuous W :=
    (by fun_prop : Continuous (fun v : ℝ => (v : ℂ))).div (by fun_prop)
      (penrose_mode_sub_ne z hz)
  apply (hg.norm.mul_const C).mono'
    ((hg.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul hW.aestronglyMeasurable)
  refine Eventually.of_forall fun v => ?_
  have hd : z.im ≤ ‖(v : ℂ) - z‖ := by
    simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((v : ℂ) - z)
  have hdpos := hz.trans_le hd
  have ht : ‖(v : ℂ)‖ ≤ ‖(v : ℂ) - z‖ + ‖z‖ := by
    simpa using norm_add_le ((v : ℂ) - z) z
  change ‖(g v : ℂ) * W v‖ ≤ ‖g v‖ * C
  rw [norm_mul, Complex.norm_real]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  dsimp only [W, C]
  rw [norm_div]
  calc
    _ ≤ (‖(v : ℂ) - z‖ + ‖z‖) / ‖(v : ℂ) - z‖ :=
      div_le_div_of_nonneg_right ht hdpos.le
    _ = 1 + ‖z‖ / ‖(v : ℂ) - z‖ := by rw [add_div, div_self hdpos.ne']
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg z) hz hd) 1

private theorem penrose_mode_profile_pair (g : ℝ → ℝ) (heven : Function.Even g)
    (z : ℂ) (hz : 0 < z.im) (v : ℝ) :
    (g v : ℂ) * ((v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2)) =
      (2 : ℂ)⁻¹ * (penroseModeProfile g z v + penroseModeProfile g z (-v)) := by
  have hp := penrose_mode_sub_ne z hz v
  have hn := penrose_mode_sub_ne z hz (-v)
  push_cast at hn
  have hm : (v : ℂ) + z ≠ 0 := by
    intro h
    apply hn
    linear_combination -h
  simp only [penroseModeProfile, heven v, Complex.ofReal_neg]
  rw [show -(v : ℂ) - z = -((v : ℂ) + z) by ring, neg_div_neg_eq, sq_sub_sq]
  field_simp [hp, hm]
  ring

/-- Reflection identifies the integral of the actual velocity profile with the symmetric response. -/
theorem penrose_mode_profile_integral (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (z : ℂ) (hz : 0 < z.im) :
    (∫ v, penroseModeProfile g z v) = penroseSymmetricResponse g z := by
  let F : ℝ → ℂ := penroseModeProfile g z
  let R : ℝ → ℂ := fun v => F (-v)
  have hF : Integrable F := penrose_mode_profile_integrable g hg z hz
  have hR : Integrable R := hF.comp_neg
  have hReflect : (∫ v, R v) = ∫ v, F v := integral_neg_eq_self F (volume : Measure ℝ)
  calc
    (∫ v, penroseModeProfile g z v) = (2 : ℂ)⁻¹ * ((∫ v, F v) + (∫ v, F v)) := by
      rw [← two_mul (∫ v, F v), ← mul_assoc,
        inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_mul]
    _ = ∫ v, (2 : ℂ)⁻¹ * (F v + R v) := by
      rw [integral_const_mul, integral_add hF hR, hReflect]
    _ = penroseSymmetricResponse g z :=
      congrArg (fun f : ℝ → ℂ => ∫ v, f v) (funext (penrose_mode_profile_pair g heven z hz)).symm

/-- A normalized growing Fourier mode exists exactly below the threshold in wavenumber squared. -/
theorem penrose_normalized_mode_threshold (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (c : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    (∃ (z : ℂ) (f : ℝ → ℂ), 0 < z.im ∧ Integrable f ∧
      (∀ v : ℝ, ((v : ℂ) - z) * f v = (g v : ℂ) * (v : ℂ)) ∧
      (∫ v, f v) = (k : ℂ) ^ 2) ↔ k ^ 2 < ∫ v, g v := by
  rw [← penrose_single_sign_change_criterion g hg c hsign k hk]
  constructor
  · rintro ⟨z, f, hz, _, hTransport, hPoisson⟩
    have hEq : f = penroseModeProfile g z := by
      funext v
      rw [penroseModeProfile, ← mul_div_assoc]
      exact (eq_div_iff (penrose_mode_sub_ne z hz v)).2 (by simpa [mul_comm] using hTransport v)
    rw [hEq, penrose_mode_profile_integral g hg heven z hz] at hPoisson
    exact ⟨z, hz, hPoisson⟩
  · rintro ⟨z, hz, hRoot⟩
    refine ⟨z, penroseModeProfile g z, hz, penrose_mode_profile_integrable g hg z hz, ?_, ?_⟩
    · intro v
      dsimp only [penroseModeProfile]
      field_simp [penrose_mode_sub_ne z hz v] <;> ring
    · exact (penrose_mode_profile_integral g hg heven z hz).trans hRoot

end Coelestis.Plasma
