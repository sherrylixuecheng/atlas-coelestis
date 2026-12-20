import CoelestisStatements.ContinuumMechanics.RayleighBenardVerticalCompleteness
import CoelestisStatements.ContinuumMechanics.RayleighBenardGrowth

/-!
# FL-20 · Exchange of stabilities for arbitrary smooth vertical normal modes

The linearized stress-free Boussinesq equations after horizontal Fourier
separation and pressure elimination are taken in their vertical form.
Sine completeness finds a nonzero velocity coefficient. Projection of
the two differential equations gives the characteristic polynomial, so
every nondecaying vertical normal mode is real and occurs at or above
the free-free threshold. An initial-value evolution estimate is separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set MeasureTheory intervalIntegral

/-- The vertical Helmholtz operator on the real and imaginary components. -/
noncomputable def rayleighComplexVertical (k : ℝ) (u : ℝ → ℂ) (z : ℝ) : ℂ :=
  ⟨rayleighBenardVertical k (fun y => (u y).re) z,
    rayleighBenardVertical k (fun y => (u y).im) z⟩

private theorem rayleigh_real_profile_projection (n : ℕ) (k : ℝ) (u : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (h₀ : u 0 = 0) (h₁ : u 1 = 0) :
    rayleighSineCoefficient n (rayleighBenardVertical k u) =
      -(k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) * rayleighSineCoefficient n u := by
  have hD : ContDiff ℝ 1 (deriv u) :=
    contDiff_iff_contDiffAt.mpr fun z => hu.contDiffAt.derivWithin (by norm_num)
  have hD₂ : Continuous (deriv (deriv u)) := hD.continuous_deriv_one
  have hp := rayleigh_sine_project_second_derivative n u (deriv u) (deriv (deriv u))
    (fun z => (hu.differentiable (by norm_num) z).hasDerivAt)
    (fun z => (hD.differentiable (by norm_num) z).hasDerivAt) hD₂ h₀ h₁
  have hsin : Continuous (fun z : ℝ => Real.sin (n * Real.pi * z)) := by fun_prop
  have hi := (hD₂.fun_mul hsin).intervalIntegrable (μ := volume) 0 1
  have hj := ((hu.continuous.fun_mul hsin).const_mul (k ^ 2)).intervalIntegrable (μ := volume) 0 1
  change rayleighSineCoefficient n (deriv (deriv u)) = _ at hp
  unfold rayleighSineCoefficient rayleighBenardVertical
  simp only [sub_mul, mul_assoc (k ^ 2)]
  rw [intervalIntegral.integral_sub hi hj, intervalIntegral.integral_const_mul]
  change rayleighSineCoefficient n (deriv (deriv u)) - k ^ 2 * rayleighSineCoefficient n u = _
  rw [hp]
  unfold rayleighSineCoefficient
  ring

private theorem rayleigh_complex_components_continuous (u : ℝ → ℂ)
    (hr : Continuous (fun x => (u x).re)) (hi : Continuous (fun x => (u x).im)) :
    Continuous u := by
  have he : u = fun x => ((u x).re : ℂ) + ((u x).im : ℂ) * Complex.I := by
    funext x
    apply Complex.ext <;> simp
  rw [he]
  exact (Complex.continuous_ofReal.comp hr).add ((Complex.continuous_ofReal.comp hi).mul_const _)

private theorem rayleigh_complex_vertical_continuous (k : ℝ) (u : ℝ → ℂ)
    (hr : ContDiff ℝ 2 (fun z => (u z).re))
    (hi : ContDiff ℝ 2 (fun z => (u z).im)) :
    Continuous (rayleighComplexVertical k u) := by
  apply rayleigh_complex_components_continuous
  · have hd : ContDiff ℝ 1 (deriv (fun z => (u z).re)) :=
      contDiff_iff_contDiffAt.mpr fun z => hr.contDiffAt.derivWithin (by norm_num)
    change Continuous (fun z => deriv (deriv (fun y => (u y).re)) z - k ^ 2 * (u z).re)
    exact hd.continuous_deriv_one.sub (hr.continuous.const_mul _)
  · have hd : ContDiff ℝ 1 (deriv (fun z => (u z).im)) :=
      contDiff_iff_contDiffAt.mpr fun z => hi.contDiffAt.derivWithin (by norm_num)
    change Continuous (fun z => deriv (deriv (fun y => (u y).im)) z - k ^ 2 * (u z).im)
    exact hd.continuous_deriv_one.sub (hi.continuous.const_mul _)

private noncomputable def complexSineCoefficient (n : ℕ) (u : ℝ → ℂ) : ℂ :=
  ∫ z in (0 : ℝ)..1, u z * (Real.sin (n * Real.pi * z) : ℂ)

private theorem complex_sine_weight_int (n : ℕ) (u : ℝ → ℂ) (hu : Continuous u) :
    IntervalIntegrable (fun z => u z * (Real.sin (n * Real.pi * z) : ℂ)) volume 0 1 := by
  apply Continuous.intervalIntegrable
  exact hu.mul (Complex.continuous_ofReal.comp (by fun_prop))

private theorem complex_sine_coefficient_re (n : ℕ) (u : ℝ → ℂ) (hu : Continuous u) :
    (complexSineCoefficient n u).re = rayleighSineCoefficient n (fun z => (u z).re) := by
  unfold complexSineCoefficient rayleighSineCoefficient
  rw [← RCLike.re_to_complex, ← intervalIntegral.intervalIntegral_re (complex_sine_weight_int n u hu)]
  simp_rw [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

private theorem complex_sine_coefficient_im (n : ℕ) (u : ℝ → ℂ) (hu : Continuous u) :
    (complexSineCoefficient n u).im = rayleighSineCoefficient n (fun z => (u z).im) := by
  unfold complexSineCoefficient rayleighSineCoefficient
  rw [← RCLike.im_to_complex, ← intervalIntegral.intervalIntegral_im (complex_sine_weight_int n u hu)]
  simp_rw [RCLike.im_to_complex, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]

private theorem complex_sine_project_vertical (n : ℕ) (k : ℝ) (u : ℝ → ℂ)
    (hr : ContDiff ℝ 2 (fun z => (u z).re))
    (hi : ContDiff ℝ 2 (fun z => (u z).im))
    (h₀ : u 0 = 0) (h₁ : u 1 = 0) :
    complexSineCoefficient n (rayleighComplexVertical k u) =
      -((k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) * complexSineCoefficient n u := by
  have hu := rayleigh_complex_components_continuous u hr.continuous hi.continuous
  have hLu := rayleigh_complex_vertical_continuous k u hr hi
  apply Complex.ext
  · rw [complex_sine_coefficient_re n _ hLu]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero, complex_sine_coefficient_re n _ hu]
    exact rayleigh_real_profile_projection n k _ hr (by simp [h₀]) (by simp [h₁])
  · rw [complex_sine_coefficient_im n _ hLu]
    simp only [Complex.mul_im, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, add_zero, complex_sine_coefficient_im n _ hu]
    exact rayleigh_real_profile_projection n k _ hi (by simp [h₀]) (by simp [h₁])

private theorem complex_sine_project_linear (n : ℕ) (a b : ℂ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    complexSineCoefficient n (fun z => a * f z - b * g z) =
      a * complexSineCoefficient n f - b * complexSineCoefficient n g := by
  unfold complexSineCoefficient
  simp only [sub_mul, mul_assoc a, mul_assoc b]
  rw [intervalIntegral.integral_sub ((complex_sine_weight_int n f hf).const_mul a)
    ((complex_sine_weight_int n g hg).const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Every nondecaying normal mode of the separated free-free problem has
zero oscillatory frequency and lies at or above the critical Rayleigh number. -/
theorem rayleigh_benard_nondamped_vertical_profile (k Pr Ra : ℝ) (σ : ℂ)
    (hk : 0 < k) (hPr : 0 < Pr) (hσ : 0 ≤ σ.re)
    (w θ : ℝ → ℂ)
    (hwR : ContDiff ℝ 2 (fun z => (w z).re)) (hwI : ContDiff ℝ 2 (fun z => (w z).im))
    (hθR : ContDiff ℝ 2 (fun z => (θ z).re)) (hθI : ContDiff ℝ 2 (fun z => (θ z).im))
    (hLwR : ContDiff ℝ 2 (fun z => (rayleighComplexVertical k w z).re))
    (hLwI : ContDiff ℝ 2 (fun z => (rayleighComplexVertical k w z).im))
    (hw₀ : w 0 = 0) (hw₁ : w 1 = 0)
    (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 0)
    (hL₀ : rayleighComplexVertical k w 0 = 0) (hL₁ : rayleighComplexVertical k w 1 = 0)
    (hne : ∃ z ∈ Icc (0 : ℝ) 1, w z ≠ 0)
    (hMomentum : ∀ z, (Pr : ℂ) * rayleighComplexVertical k (rayleighComplexVertical k w) z -
      σ * rayleighComplexVertical k w z = ((Pr * Ra * k ^ 2 : ℝ) : ℂ) * θ z)
    (hHeat : ∀ z, σ * θ z - rayleighComplexVertical k θ z = w z) :
    σ.im = 0 ∧ 27 * Real.pi ^ 4 / 4 ≤ Ra := by
  have hw := rayleigh_complex_components_continuous w hwR.continuous hwI.continuous
  have hθ := rayleigh_complex_components_continuous θ hθR.continuous hθI.continuous
  obtain ⟨n, hn⟩ : ∃ n, complexSineCoefficient n w ≠ 0 := by
    by_contra! hc
    obtain ⟨z, hz, hz'⟩ := hne
    apply hz'
    apply Complex.ext
    · exact rayleigh_sine_complete (fun y => (w y).re) hwR.continuous (by simp [hw₀])
        (by simp [hw₁]) (fun n => by simp only [← complex_sine_coefficient_re n w hw, hc n, Complex.zero_re]) z hz
    · exact rayleigh_sine_complete (fun y => (w y).im) hwI.continuous (by simp [hw₀])
        (by simp [hw₁]) (fun n => by simp only [← complex_sine_coefficient_im n w hw, hc n, Complex.zero_im]) z hz
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun h => by
    subst n
    simp [complexSineCoefficient] at hn
  let L := rayleighComplexVertical k
  let C := complexSineCoefficient n
  let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
  have hq : 0 < q := add_pos_of_pos_of_nonneg (sq_pos_of_pos hk) (sq_nonneg _)
  have hwL : C (L w) = -(q : ℂ) * C w :=
    complex_sine_project_vertical n k w hwR hwI hw₀ hw₁
  have hθL : C (L θ) = -(q : ℂ) * C θ :=
    complex_sine_project_vertical n k θ hθR hθI hθ₀ hθ₁
  have hwLL : C (L (L w)) = -(q : ℂ) * C (L w) :=
    complex_sine_project_vertical n k (L w) hLwR hLwI hL₀ hL₁
  have hm : (Pr : ℂ) * C (L (L w)) - σ * C (L w) = ((Pr * Ra * k ^ 2 : ℝ) : ℂ) * C θ := by
    have hProjected := complex_sine_project_linear n (Pr : ℂ) σ (L (L w)) (L w)
      (rayleigh_complex_vertical_continuous k (L w) hLwR hLwI)
      (rayleigh_complex_vertical_continuous k w hwR hwI)
    have hScale (a : ℂ) : C (fun z => a * θ z) = a * C θ := by
      simp only [C, complexSineCoefficient, mul_assoc a, intervalIntegral.integral_const_mul]
    exact hProjected.symm.trans ((congrArg C (funext hMomentum)).trans (hScale _))
  have ht : σ * C θ - 1 * C (L θ) = C w := by
    have h := congrArg C (funext hHeat)
    calc
      _ = C (fun z => σ * θ z - 1 * L θ z) :=
        (complex_sine_project_linear n _ _ _ _ hθ
          (rayleigh_complex_vertical_continuous k θ hθR hθI)).symm
      _ = _ := by simpa only [one_mul] using h
  rw [hwLL, hwL] at hm
  rw [hθL] at ht
  have hθne : C θ ≠ 0 := by
    intro h
    apply hn
    simpa [h] using ht.symm
  have hdisp : (σ + (q : ℂ)) * (σ + ((Pr * q : ℝ) : ℂ)) * (q : ℂ) =
      ((Pr * Ra * k ^ 2 : ℝ) : ℂ) := by
    apply mul_right_cancel₀ hθne
    have heq : (σ + (q : ℂ)) * C θ = C w := by linear_combination ht
    push_cast
    calc
      _ = (σ + (Pr : ℂ) * q) * q * ((σ + q) * C θ) := by ring
      _ = _ := by
        rw [heq]
        push_cast at hm
        linear_combination hm
  have h := rayleigh_benard_nondamped_mode_real hq (sq_pos_of_pos hk) hPr hσ hdisp
  exact ⟨h.1, (rayleigh_benard_free_free_neutral_lower_bound hk hn').trans h.2⟩

end Coelestis.ContinuumMechanics
