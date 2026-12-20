import CoelestisStatements.Plasma.PenroseContinuousResponse

/-!
# PL-13 · Penrose threshold for the even single-sign-change quotient

For even equilibrium data write g(v)=f₀′(v)/v. The symmetric
susceptibility is the integral of g(v) v²/(v²-z²). The sign assumption
is g(v)(v²-c²) ≤ 0 for some c ≥ 0. An off-axis complex root with a
positive real susceptibility is impossible: subtract a multiple of the
imaginary integrand from the real integrand to leave the given sign.
On the imaginary axis, comparison of the response weight with its
value at c makes the threshold necessary. The existing continuous-axis
argument proves sufficiency. The kinetic derivation of the dispersion
relation and equilibria outside this sign class are separate.
-/

set_option autoImplicit false

namespace Coelestis.Plasma

open MeasureTheory Filter

/-- Susceptibility after pairing the velocities of an even equilibrium. -/
noncomputable def penroseSymmetricResponse (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ v : ℝ, (g v : ℂ) * ((v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2))

private theorem penrose_denominator_nonzero (z : ℂ) (hz : 0 < z.im) (v : ℝ) :
    (v : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  rw [sq_sub_sq]
  apply mul_ne_zero <;> intro hh
  all_goals have him := congrArg Complex.im hh
  all_goals simp at him
  all_goals linarith

private theorem penrose_symmetric_integrable (g : ℝ → ℝ) (hg : Integrable g)
    (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun v : ℝ => (g v : ℂ) * ((v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2))) := by
  let Q := fun v : ℝ => (v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2)
  let C := (1 + ‖z‖ / z.im) ^ 2
  have hQ : Continuous Q := (by fun_prop : Continuous (fun v : ℝ => (v : ℂ) ^ 2)).div
    (by fun_prop) (penrose_denominator_nonzero z hz)
  have hnorm (v : ℝ) : ‖Q v‖ ≤ C := by
    have h₁ : z.im ≤ ‖(v : ℂ) - z‖ := by
      simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((v : ℂ) - z)
    have h₂ : z.im ≤ ‖(v : ℂ) + z‖ := by
      simpa [abs_of_pos hz] using Complex.abs_im_le_norm ((v : ℂ) + z)
    have h₁p := hz.trans_le h₁
    have h₂p := hz.trans_le h₂
    have ht₁ : ‖(v : ℂ)‖ ≤ ‖(v : ℂ) - z‖ + ‖z‖ := by
      simpa using norm_add_le ((v : ℂ) - z) z
    have ht₂ : ‖(v : ℂ)‖ ≤ ‖(v : ℂ) + z‖ + ‖z‖ := by
      simpa using norm_sub_le ((v : ℂ) + z) z
    have hq (d : ℝ) (hd : z.im ≤ d) (ht : ‖(v : ℂ)‖ ≤ d + ‖z‖) :
        ‖(v : ℂ)‖ / d ≤ 1 + ‖z‖ / z.im := by
      have hd' := hz.trans_le hd
      calc
        _ ≤ (d + ‖z‖) / d := div_le_div_of_nonneg_right ht hd'.le
        _ = 1 + ‖z‖ / d := by rw [add_div, div_self hd'.ne']
        _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (norm_nonneg _) hz hd) _
    dsimp only [Q, C]
    rw [sq_sub_sq, norm_div, norm_mul, norm_pow, pow_two, pow_two, mul_div_mul_comm]
    exact mul_le_mul (hq _ h₂ ht₂) (hq _ h₁ ht₁) (by positivity) (by positivity)
  apply (hg.norm.mul_const C).mono'
    ((hg.ofReal (𝕜 := ℂ)).aestronglyMeasurable.mul hQ.aestronglyMeasurable)
  exact Eventually.of_forall fun v => by
    change ‖(g v : ℂ) * Q v‖ ≤ ‖g v‖ * C
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (hnorm v) (norm_nonneg _)

/-- On the upper imaginary axis the complex susceptibility is real. -/
theorem penrose_symmetric_response_on_axis (g : ℝ → ℝ) (s : ℝ) (hs : 0 < s) :
    penroseSymmetricResponse g (Complex.I * (s : ℂ)) =
      (penroseImaginaryResponse g s : ℂ) := by
  rw [penroseSymmetricResponse, penroseImaginaryResponse, ← integral_complex_ofReal]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  rw [mul_pow, Complex.I_sq]
  push_cast
  ring

/-- For an even-profile derivative quotient of one sign change, a growing
dispersion root exists exactly above the zero-speed threshold. -/
theorem penrose_single_sign_change_criterion (g : ℝ → ℝ) (hg : Integrable g)
    (c : ℝ) (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    (∃ z : ℂ, 0 < z.im ∧ penroseSymmetricResponse g z = (k : ℂ) ^ 2) ↔
      k ^ 2 < ∫ v, g v := by
  constructor
  · rintro ⟨z, hz, hroot⟩
    let F := fun v : ℝ => (g v : ℂ) * ((v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2))
    have hF : Integrable F := penrose_symmetric_integrable g hg z hz
    have hroot' : ∫ v, F v = ((k ^ 2 : ℝ) : ℂ) := by simpa [F, penroseSymmetricResponse] using hroot
    have hre : (∫ v, RCLike.re (F v)) = k ^ 2 := by
      rw [integral_re hF, hroot']
      exact Complex.ofReal_re (k ^ 2)
    have him : (∫ v, RCLike.im (F v)) = 0 := by
      rw [integral_im hF, hroot']
      exact Complex.ofReal_im (k ^ 2)
    have hAxis : z.re = 0 := by
      by_contra hn
      let R := (z ^ 2).re
      let I := (z ^ 2).im
      let L := (c ^ 2 - R) / I
      have hI : I ≠ 0 := by
        dsimp [I]
        rw [pow_two, Complex.mul_im]
        convert mul_ne_zero (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hn) hz.ne' using 1
        <;> ring
      have hsign' : ∀ᵐ v : ℝ ∂volume, (F v).re - L * (F v).im ≤ 0 := by
        filter_upwards [hsign] with v hv
        have hD : 0 < Complex.normSq ((v : ℂ) ^ 2 - z ^ 2) :=
          Complex.normSq_pos.mpr (penrose_denominator_nonzero z hz v)
        have he :
            (F v).re - L * (F v).im =
              (g v * (v ^ 2 - c ^ 2)) * v ^ 2 / Complex.normSq ((v : ℂ) ^ 2 - z ^ 2) := by
          simp only [F, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im,
            Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_pow,
            Complex.sub_re, Complex.sub_im, zero_mul, mul_zero, add_zero, sub_zero, zero_sub]
          dsimp [L, R, I] at *
          field_simp [hI, hD.ne'] <;> ring
        rw [he]
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hv (sq_nonneg _)) hD.le
      have hnonpos := integral_nonpos_of_ae hsign'
      change (∫ x, RCLike.re (F x) - L * RCLike.im (F x)) ≤ 0 at hnonpos
      rw [integral_sub hF.re (hF.im.const_mul L), integral_const_mul, hre, him, mul_zero,
        sub_zero] at hnonpos
      exact (sq_pos_of_pos hk).not_ge hnonpos
    have hzi : z = Complex.I * (z.im : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hAxis]
    have hR : penroseImaginaryResponse g z.im = k ^ 2 := by
      rw [hzi, penrose_symmetric_response_on_axis g z.im hz] at hroot
      exact Complex.ofReal_injective (by simpa using hroot)
    let W := fun v : ℝ => v ^ 2 / (v ^ 2 + z.im ^ 2)
    have hW : 0 ≤ W c ∧ W c < 1 :=
      ⟨by dsimp [W]; positivity, (div_lt_one (add_pos_of_nonneg_of_pos (sq_nonneg c) (sq_pos_of_pos hz))).mpr
        (lt_add_of_pos_right _ (sq_pos_of_pos hz))⟩
    have hbound : ∀ᵐ v ∂volume, g v * W v ≤ W c * g v := by
      filter_upwards [hsign] with v hv
      have hp (u : ℝ) : 0 < u ^ 2 + z.im ^ 2 := by positivity
      have hdiff : g v * W v - W c * g v =
          (g v * (v ^ 2 - c ^ 2)) * z.im ^ 2 /
            ((v ^ 2 + z.im ^ 2) * (c ^ 2 + z.im ^ 2)) := by
        dsimp [W]
        field_simp [(hp v).ne', (hp c).ne'] <;> ring
      exact sub_nonpos.mp (hdiff.trans_le
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hv (sq_nonneg _))
          (mul_nonneg (hp v).le (hp c).le)))
    have hWi : Integrable (fun v => g v * W v) := by
      have hcW : Continuous W := by
        exact (continuous_id.pow 2).div ((continuous_id.pow 2).add continuous_const)
          (fun u => (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hz)).ne')
      apply hg.mono (hg.aestronglyMeasurable.mul hcW.aestronglyMeasurable)
      exact Eventually.of_forall fun v => by
        change ‖g v * W v‖ ≤ ‖g v‖
        rw [norm_mul, Real.norm_of_nonneg (by dsimp [W]; positivity : 0 ≤ W v)]
        exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one₀ (add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos hz))).mpr (by linarith [sq_nonneg z.im]))
    have hle := integral_mono_ae hWi (hg.const_mul (W c)) hbound
    rw [integral_const_mul] at hle
    change penroseImaginaryResponse g z.im ≤ W c * ∫ v, g v at hle
    rw [hR] at hle
    have hpos : 0 < ∫ v, g v := by
      by_contra! hn
      exact (sq_pos_of_pos hk).not_ge (hle.trans (mul_nonpos_of_nonneg_of_nonpos hW.1 hn))
    exact hle.trans_lt (mul_lt_of_lt_one_left hpos hW.2)
  · intro hTh
    obtain ⟨s, hs, hroot⟩ := penrose_continuous_imaginary_root g hg k hk hTh
    refine ⟨Complex.I * (s : ℂ), by simpa [Complex.mul_im] using hs, ?_⟩
    rw [penrose_symmetric_response_on_axis g s hs, hroot]
    push_cast
    <;> rfl

end Coelestis.Plasma
