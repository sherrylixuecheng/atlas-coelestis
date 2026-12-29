import Coelestis.Plasma.PenroseSeparatedPDE

/-!
# PL-13 · Unique growing phase speed for an even single-sign-change quotient

For an even equilibrium derivative of the form `v g(v)`, consider the symmetric
Penrose response of an integrable quotient `g` whose sign obeys
`g(v)(v²-c²) ≤ 0` almost everywhere. A weighted imaginary part of the
response excludes off-axis growing roots. On the imaginary axis the response
times `c²+s²` is nonincreasing in `s > 0`, while the weighted right-hand
side of the dielectric equation is strictly increasing. This gives
uniqueness, and the existing threshold supplies existence. The result also
identifies a unique growing phase speed for the normalized separated PDE
with an integrable velocity profile.

Catalogue id: PL-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Filter

namespace Coelestis.Plasma

/-- The pointwise separated Vlasov–Poisson equations with unit potential and
integrable velocity profile. -/
def PenroseIntegrableSeparatedMode (g : ℝ → ℝ) (k : ℝ) (z : ℂ) (f : ℝ → ℂ) : Prop :=
  Integrable f ∧
  (∀ t x v : ℝ,
    deriv (fun s => penrosePlaneWave k z s x * f v) t +
      (v : ℂ) * deriv (fun y => penrosePlaneWave k z t y * f v) x =
      deriv (penrosePlaneWave k z t) x * ((g v : ℂ) * (v : ℂ))) ∧
  (∀ t x : ℝ,
    -deriv (deriv (penrosePlaneWave k z t)) x =
      ∫ v, penrosePlaneWave k z t x * f v)

private theorem penrose_single_sign_axis_den_ne (z : ℂ) (hz : 0 < z.im) (v : ℝ) :
    (v : ℂ) ^ 2 - z ^ 2 ≠ 0 := by
  rw [sq_sub_sq]
  apply mul_ne_zero <;> intro hh
  all_goals have him := congrArg Complex.im hh
  all_goals simp at him
  all_goals linarith

private theorem penrose_single_sign_axis_integrable (g : ℝ → ℝ) (hg : Integrable g)
    (z : ℂ) (hz : 0 < z.im) :
    Integrable (fun v : ℝ => (g v : ℂ) * ((v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2))) := by
  let Q := fun v : ℝ => (v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2)
  let C := (1 + ‖z‖ / z.im) ^ 2
  have hQ : Continuous Q := (by fun_prop : Continuous (fun v : ℝ => (v : ℂ) ^ 2)).div
    (by fun_prop) (penrose_single_sign_axis_den_ne z hz)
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

/-- Every upper-half-plane root of the single-sign-change symmetric
Penrose response is purely imaginary. -/
theorem penrose_single_sign_change_root_on_axis (g : ℝ → ℝ) (hg : Integrable g)
    (c : ℝ) (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) (z : ℂ) (hz : 0 < z.im)
    (hRoot : penroseSymmetricResponse g z = (k : ℂ) ^ 2) : z.re = 0 := by
  let F := fun v : ℝ => (g v : ℂ) * ((v : ℂ) ^ 2 / ((v : ℂ) ^ 2 - z ^ 2))
  have hF : Integrable F := penrose_single_sign_axis_integrable g hg z hz
  have hRoot' : ∫ v, F v = ((k ^ 2 : ℝ) : ℂ) := by simpa [F, penroseSymmetricResponse] using hRoot
  have hre : (∫ v, RCLike.re (F v)) = k ^ 2 := by
    rw [integral_re hF, hRoot']
    exact Complex.ofReal_re (k ^ 2)
  have him : (∫ v, RCLike.im (F v)) = 0 := by
    rw [integral_im hF, hRoot']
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
        Complex.normSq_pos.mpr (penrose_single_sign_axis_den_ne z hz v)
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
  exact hAxis

private theorem penrose_single_sign_weighted_axis_le (g : ℝ → ℝ) (hg : Integrable g)
    (c : ℝ) (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (s t : ℝ) (hs : 0 < s) (hst : s < t) :
    (c ^ 2 + t ^ 2) * penroseImaginaryResponse g t ≤
      (c ^ 2 + s ^ 2) * penroseImaginaryResponse g s := by
  let W (u v : ℝ) := v ^ 2 / (v ^ 2 + u ^ 2)
  have hDen (u : ℝ) (hu : 0 < u) (v : ℝ) : 0 < v ^ 2 + u ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg v) (sq_pos_of_pos hu)
  have hIntegrable (u : ℝ) (hu : 0 < u) : Integrable (fun v => g v * W u v) := by
    have hW : Continuous (W u) :=
      (continuous_id.pow 2).div ((continuous_id.pow 2).add continuous_const)
        fun v => (hDen u hu v).ne'
    apply hg.mono (hg.aestronglyMeasurable.mul hW.aestronglyMeasurable)
    exact Eventually.of_forall fun v => by
      change ‖g v * W u v‖ ≤ ‖g v‖
      have hWNonneg : 0 ≤ W u v := div_nonneg (sq_nonneg v) (hDen u hu v).le
      have hWOne : W u v ≤ 1 :=
        (div_le_one₀ (hDen u hu v)).mpr (le_add_of_nonneg_right (sq_nonneg u))
      rw [norm_mul, Real.norm_of_nonneg hWNonneg]
      exact mul_le_of_le_one_right (norm_nonneg _) hWOne
  have ht : 0 < t := hs.trans hst
  have hSquare : s ^ 2 < t ^ 2 := (sq_lt_sq₀ hs.le ht.le).mpr hst
  have hBound : ∀ᵐ v : ℝ ∂volume,
      (c ^ 2 + t ^ 2) * (g v * W t v) ≤ (c ^ 2 + s ^ 2) * (g v * W s v) := by
    filter_upwards [hsign] with v hv
    have hDiff :
        (c ^ 2 + t ^ 2) * (g v * W t v) - (c ^ 2 + s ^ 2) * (g v * W s v) =
          (g v * (v ^ 2 - c ^ 2)) * (v ^ 2 * (t ^ 2 - s ^ 2)) /
            ((v ^ 2 + t ^ 2) * (v ^ 2 + s ^ 2)) := by
      dsimp only [W]
      field_simp [(hDen t ht v).ne', (hDen s hs v).ne'] <;> ring
    apply sub_nonpos.mp
    rw [hDiff]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hv (mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hSquare.le)))
      (mul_nonneg (hDen t ht v).le (hDen s hs v).le)
  change (c ^ 2 + t ^ 2) * (∫ v, g v * W t v) ≤ (c ^ 2 + s ^ 2) * ∫ v, g v * W s v
  simp only [← integral_const_mul]
  exact integral_mono_ae ((hIntegrable t ht).const_mul _) ((hIntegrable s hs).const_mul _) hBound

private theorem penrose_single_sign_growing_speed_eq (g : ℝ → ℝ) (hg : Integrable g)
    (c : ℝ) (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (hZ : penroseSymmetricResponse g z = (k : ℂ) ^ 2)
    (hW : penroseSymmetricResponse g w = (k : ℂ) ^ 2) : z = w := by
  have hAxis (r : ℂ) (hr : 0 < r.im) (hRoot : penroseSymmetricResponse g r = (k : ℂ) ^ 2) :
      r.re = 0 := penrose_single_sign_change_root_on_axis g hg c hsign k hk r hr hRoot
  have hReal (r : ℂ) (hr : 0 < r.im) (hRoot : penroseSymmetricResponse g r = (k : ℂ) ^ 2) :
      penroseImaginaryResponse g r.im = k ^ 2 := by
    have hR : r = Complex.I * (r.im : ℂ) := by
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, hAxis r hr hRoot]
    have hEq : penroseSymmetricResponse g (Complex.I * (r.im : ℂ)) = (k : ℂ) ^ 2 := by
      exact (congrArg (penroseSymmetricResponse g) hR).symm.trans hRoot
    rw [penrose_symmetric_response_on_axis g r.im hr, ← Complex.ofReal_pow] at hEq
    exact Complex.ofReal_injective hEq
  have hNoLt (s t : ℝ) (hs : 0 < s) (hst : s < t)
      (hAtS : penroseImaginaryResponse g s = k ^ 2)
      (hAtT : penroseImaginaryResponse g t = k ^ 2) : False := by
    have hLe := penrose_single_sign_weighted_axis_le g hg c hsign s t hs hst
    rw [hAtS, hAtT] at hLe
    have hSq : s ^ 2 < t ^ 2 := (sq_lt_sq₀ hs.le (hs.trans hst).le).mpr hst
    have hLt : (c ^ 2 + s ^ 2) * k ^ 2 < (c ^ 2 + t ^ 2) * k ^ 2 :=
      mul_lt_mul_of_pos_right (add_lt_add_of_le_of_lt le_rfl hSq) (sq_pos_of_pos hk)
    exact hLt.not_ge hLe
  have hRealZ := hReal z hz hZ
  have hRealW := hReal w hw hW
  have hIm : z.im = w.im := by
    apply le_antisymm
    · exact le_of_not_gt fun hLt => hNoLt w.im z.im hw hLt hRealW hRealZ
    · exact le_of_not_gt fun hLt => hNoLt z.im w.im hz hLt hRealZ hRealW
  exact Complex.ext ((hAxis z hz hZ).trans (hAxis w hw hW).symm) hIm

/-- The strict zero-speed threshold characterizes existence of a unique growing root. -/
theorem penrose_single_sign_change_unique_root (g : ℝ → ℝ) (hg : Integrable g)
    (c : ℝ) (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0)
    (k : ℝ) (hk : 0 < k) :
    (∃! z : ℂ, 0 < z.im ∧ penroseSymmetricResponse g z = (k : ℂ) ^ 2) ↔
      k ^ 2 < ∫ v, g v := by
  have hCriterion := penrose_single_sign_change_criterion g hg c hsign k hk
  constructor
  · intro hExists
    exact hCriterion.mp hExists.exists
  · intro hThreshold
    obtain ⟨z, hz, hRoot⟩ := hCriterion.mpr hThreshold
    exact ⟨z, ⟨hz, hRoot⟩, fun w hw =>
      penrose_single_sign_growing_speed_eq g hg c hsign k hk w z hw.1 hz hw.2 hRoot⟩

private theorem penrose_single_sign_separated_mode_response (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (k : ℝ) (hk : 0 < k) (z : ℂ) (hz : 0 < z.im)
    (f : ℝ → ℂ) (hMode : PenroseIntegrableSeparatedMode g k z f) :
    penroseSymmetricResponse g z = (k : ℂ) ^ 2 := by
  obtain ⟨_, hVlasov, hPoisson⟩ := hMode
  have hWaveZero : penrosePlaneWave k z 0 0 = 1 := by simp [penrosePlaneWave]
  have hSpace (x : ℝ) : HasDerivAt (penrosePlaneWave k z 0)
      ((Complex.I * (k : ℂ)) * penrosePlaneWave k z 0 x) x := by
    unfold penrosePlaneWave
    have hPhase := (hasDerivAt_id x).ofReal_comp.sub_const (z * ((0 : ℝ) : ℂ))
    simpa [mul_comm] using (hPhase.const_mul (Complex.I * (k : ℂ))).cexp
  have hTime : HasDerivAt (fun s => penrosePlaneWave k z s 0)
      (Complex.I * (k : ℂ) * (-z) * penrosePlaneWave k z 0 0) 0 := by
    unfold penrosePlaneWave
    have hPhase := ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul z).const_sub ((0 : ℝ) : ℂ)
    simpa [mul_comm] using (hPhase.const_mul (Complex.I * (k : ℂ))).cexp
  have hFourier (v : ℝ) : ((v : ℂ) - z) * f v = (g v : ℂ) * (v : ℂ) := by
    have hOrigin := hVlasov 0 0 v
    rw [(hTime.mul_const _).deriv, ((hSpace 0).mul_const _).deriv, (hSpace 0).deriv] at hOrigin
    simp only [hWaveZero, mul_one] at hOrigin
    have hkComplex : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hkComplex)
    calc
      _ = Complex.I * (k : ℂ) * (-z) * f v + (v : ℂ) * (Complex.I * (k : ℂ) * f v) := by
        ring
      _ = _ := hOrigin
  have hCharge : (∫ v, f v) = (k : ℂ) ^ 2 := by
    have hFirst : deriv (penrosePlaneWave k z 0) =
        fun x => (Complex.I * (k : ℂ)) * penrosePlaneWave k z 0 x :=
      funext fun x => (hSpace x).deriv
    have hOrigin := hPoisson 0 0
    rw [hFirst, ((hSpace 0).const_mul _).deriv] at hOrigin
    simp only [hWaveZero, mul_one, one_mul] at hOrigin
    calc
      _ = -(Complex.I * (k : ℂ) * (Complex.I * (k : ℂ))) := hOrigin.symm
      _ = -(Complex.I ^ 2) * (k : ℂ) ^ 2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hProfile (v : ℝ) : f v = penroseModeProfile g z v := by
    have hDen : (v : ℂ) - z ≠ 0 := by
      intro hZero
      exact hz.ne' (by simpa [Complex.sub_im] using congrArg Complex.im hZero)
    unfold penroseModeProfile
    rw [← mul_div_assoc]
    exact (eq_div_iff hDen).mpr (by rw [mul_comm, hFourier v])
  rw [← penrose_mode_profile_integral g hg heven z hz]
  simp_rw [← hProfile]
  exact hCharge

/-- The strict threshold characterizes existence of a unique growing phase speed
for the normalized separated PDE. -/
theorem penrose_single_sign_change_unique_separated_speed (g : ℝ → ℝ) (hg : Integrable g)
    (heven : Function.Even g) (c : ℝ)
    (hsign : ∀ᵐ v : ℝ ∂volume, g v * (v ^ 2 - c ^ 2) ≤ 0) (k : ℝ) (hk : 0 < k) :
    (∃! z : ℂ, 0 < z.im ∧ ∃ f : ℝ → ℂ, PenroseIntegrableSeparatedMode g k z f) ↔
      k ^ 2 < ∫ v, g v := by
  have hCriterion := penrose_separated_pde_threshold g hg heven c hsign k hk
  constructor
  · intro hExists
    obtain ⟨z, hz, f, hf, hV, hP⟩ := hExists.exists
    exact hCriterion.mp ⟨z, f, hz, hf, hV, hP⟩
  · intro hThreshold
    obtain ⟨z, f, hz, hf, hV, hP⟩ := hCriterion.mpr hThreshold
    have hMode : PenroseIntegrableSeparatedMode g k z f := ⟨hf, hV, hP⟩
    have hRoot := penrose_single_sign_separated_mode_response g hg heven k hk z hz f hMode
    refine ⟨z, ⟨hz, f, hMode⟩, ?_⟩
    rintro w ⟨hw, fOther, hOther⟩
    have hRootOther := penrose_single_sign_separated_mode_response g hg heven k hk w hw fOther hOther
    exact penrose_single_sign_growing_speed_eq g hg c hsign k hk w z hw hz hRootOther hRoot

end Coelestis.Plasma
