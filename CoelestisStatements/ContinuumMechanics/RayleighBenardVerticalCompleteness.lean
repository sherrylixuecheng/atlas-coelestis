import CoelestisStatements.ContinuumMechanics.RayleighBenardSineProjection
import CoelestisStatements.ContinuumMechanics.RayleighBenardSineModes

/-!
# FL-20 · Stationary free-free onset for general vertical profiles

A continuous Dirichlet profile with zero sine coefficients has a
continuous odd extension on the circle of period two. Its complex
Fourier coefficients vanish, so the profile vanishes. For general
smooth stationary separated vertical profiles, applying the existing
projection identity to velocity, its vertical Helmholtz operator,
and temperature gives a nontrivial modal amplitude equation. The
neutral minimum follows, and the fundamental sine realizes it.
Horizontal separation and the time-dependent PDE are inputs or separate.
-/

set_option autoImplicit false

namespace Coelestis.ContinuumMechanics

open Set MeasureTheory intervalIntegral

/-- Continuous Dirichlet profiles with vanishing sine coefficients vanish on the layer. -/
theorem rayleigh_sine_complete (u : ℝ → ℝ) (hu : Continuous u) (h₀ : u 0 = 0)
    (h₁ : u 1 = 0) (hc : ∀ n : ℕ, rayleighSineCoefficient n u = 0) :
    ∀ x ∈ Icc (0 : ℝ) 1, u x = 0 := by
  let f := fun x : ℝ => if 0 ≤ x then (u x : ℂ) else -(u (-x) : ℂ)
  have hf : Continuous f := by
    apply (Complex.continuous_ofReal.comp hu).if _ ((Complex.continuous_ofReal.comp
      (hu.comp continuous_neg)).neg)
    intro x hx
    change x ∈ frontier (Ici (0 : ℝ)) at hx
    rw [frontier_Ici, mem_singleton_iff] at hx
    simp [hx, h₀]
  have hneg (x : ℝ) : f (-x) = -(f x) := by
    rcases lt_trichotomy x 0 with h | rfl | h
    · simp [f, h.not_ge, neg_nonneg.mpr h.le]
    · simp [f, h₀]
    · simp [f, h.le, neg_neg, show ¬ 0 ≤ -x by linarith]
  have hend : f (-1) = f (-1 + 2) := by norm_num [f, h₁]
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let F : C(AddCircle (2 : ℝ), ℂ) := ⟨AddCircle.liftIco 2 (-1) f,
    AddCircle.liftIco_continuous hend hf.continuousOn⟩
  have hsin (n : ℤ) : (∫ x in (0 : ℝ)..1, u x * Real.sin ((n : ℝ) * Real.pi * x)) = 0 := by
    cases n with
    | ofNat n =>
      exact hc n
    | negSucc n =>
      have he (x : ℝ) : u x * Real.sin ((Int.negSucc n : ℝ) * Real.pi * x) =
          -(u x * Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * x)) := by
        simp only [Int.cast_negSucc, neg_mul, Real.sin_neg]
        ring
      simp_rw [he, intervalIntegral.integral_neg]
      exact neg_eq_zero.mpr (hc (n + 1))
  have hcoef (n : ℤ) : AddCircle.fourierCoeff F n = 0 := by
    let K := fun x : ℝ => AddCircle.fourier (-n) (x : AddCircle (2 : ℝ))
    let H := fun x : ℝ => K x * f x
    have hK : Continuous K := (AddCircle.fourier (-n)).continuous.comp
      (AddCircle.continuous_mk' _)
    have hH : Continuous H := hK.mul hf
    have hFourier : AddCircle.fourierCoeff F n =
        (1 / (2 : ℝ)) • (∫ x in (-1 : ℝ)..1, H x) := by
      change AddCircle.fourierCoeff (AddCircle.liftIco 2 (-1) f) n = _
      rw [AddCircle.fourierCoeff_liftIco_eq, AddCircle.fourierCoeffOn_eq_integral]
      norm_num [H, K, smul_eq_mul]
    have hPair (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) :
        H (-x) + H x =
          (-2 * Complex.I) * ((u x * Real.sin ((n : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
      have hx' : 0 ≤ x := by
        rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
        exact hx.1
      have hExp (x : ℝ) : K x = Complex.exp ((-(n : ℝ) * Real.pi * x : ℝ) * Complex.I) := by
        dsimp only [K]
        rw [AddCircle.fourier_coe_apply]
        push_cast
        congr 1
        ring
      change K (-x) * f (-x) + K x * f x = _
      rw [hneg, hExp, hExp]
      have he : -(n : ℝ) * Real.pi * -x = (n : ℝ) * Real.pi * x := by ring
      rw [he, show -(n : ℝ) * Real.pi * x = -((n : ℝ) * Real.pi * x) by ring]
      simp only [Complex.exp_ofReal_mul_I, Real.sin_neg, Real.cos_neg, f, if_pos hx']
      simp only [Complex.ofReal_mul, Complex.ofReal_neg]
      ring
    have hzero : (∫ x in (-1 : ℝ)..1, H x) = 0 := by
      calc
        _ = (∫ x in (-1 : ℝ)..0, H x) + ∫ x in (0 : ℝ)..1, H x :=
          (integral_add_adjacent_intervals (hH.intervalIntegrable _ _) (hH.intervalIntegrable _ _)).symm
        _ = ∫ x in (0 : ℝ)..1, H (-x) + H x := by
          have hnegInt : IntervalIntegrable (fun x : ℝ => H (-x)) volume 0 1 :=
            (hH.comp continuous_neg).intervalIntegrable _ _
          rw [intervalIntegral.integral_add hnegInt (hH.intervalIntegrable _ _),
            intervalIntegral.integral_comp_neg]
          norm_num
        _ = _ := by
          rw [integral_congr hPair, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_ofReal, hsin]
          simp
    simp [hFourier, hzero]
  have hs : Summable (AddCircle.fourierCoeff F) := by
    rw [show AddCircle.fourierCoeff F = 0 from funext hcoef]
    exact summable_zero
  have hF (x : AddCircle (2 : ℝ)) : F x = 0 := by
    have hh := AddCircle.hasSum_fourier_series_apply_of_summable hs x
    simp only [hcoef, zero_smul] at hh
    exact hh.unique hasSum_zero
  intro x hx
  by_cases h : x = 1
  · simpa [h] using h₁
  have hx' : x ∈ Ico (-1 : ℝ) (-1 + 2) :=
    ⟨by linarith [hx.1], by linarith [lt_of_le_of_ne hx.2 h]⟩
  have hz := hF (x : AddCircle (2 : ℝ))
  change AddCircle.liftIco 2 (-1) f (x : AddCircle (2 : ℝ)) = 0 at hz
  rw [AddCircle.liftIco_coe_apply hx'] at hz
  exact Complex.ofReal_eq_zero.mp (by simpa [f, hx.1] using hz)

/-- Any nonzero stationary smooth vertical profile forces the neutral curve
for at least one positive vertical mode. -/
theorem rayleigh_benard_stationary_vertical_mode
    (k Ra : ℝ) (hk : 0 < k) (w θ : ℝ → ℝ)
    (hw : ContDiff ℝ 2 w) (hθ : ContDiff ℝ 2 θ)
    (hLw : ContDiff ℝ 2 (rayleighBenardVertical k w))
    (hw₀ : w 0 = 0) (hw₁ : w 1 = 0)
    (hLw₀ : rayleighBenardVertical k w 0 = 0)
    (hLw₁ : rayleighBenardVertical k w 1 = 0)
    (hθ₀ : θ 0 = 0) (hθ₁ : θ 1 = 0)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, w x ≠ 0)
    (hEq : ∀ z, rayleighBenardVertical k (rayleighBenardVertical k w) z =
      Ra * k ^ 2 * θ z ∧ -rayleighBenardVertical k θ z = w z) :
    ∃ n : ℕ, 1 ≤ n ∧ Ra = (k ^ 2 + ((n : ℝ) * Real.pi) ^ 2) ^ 3 / k ^ 2 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, rayleighSineCoefficient n w ≠ 0 := by
    by_contra! hh
    obtain ⟨z, hz, hval⟩ := hne
    exact hval (rayleigh_sine_complete w hw.continuous hw₀ hw₁ hh z hz)
  have hn' : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr fun he => by
    subst n
    simp [rayleighSineCoefficient] at hn
  let c := rayleighSineCoefficient n
  let q := k ^ 2 + ((n : ℝ) * Real.pi) ^ 2
  have hproj (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (h₀ : f 0 = 0) (h₁ : f 1 = 0) :
      c (rayleighBenardVertical k f) = -q * c f := by
    have hDf : ContDiff ℝ 1 (deriv f) :=
      contDiff_iff_contDiffAt.mpr fun z => hf.contDiffAt.derivWithin (by norm_num)
    have hD₂ : Continuous (deriv (deriv f)) := hDf.continuous_deriv_one
    have he := rayleigh_sine_project_second_derivative n f (deriv f) (deriv (deriv f))
      (fun z => (hf.differentiable (by norm_num) z).hasDerivAt)
      (fun z => (hDf.differentiable (by norm_num) z).hasDerivAt) hD₂ h₀ h₁
    change c (deriv (deriv f)) = _ at he
    have hsin : Continuous (fun z : ℝ => Real.sin (n * Real.pi * z)) := by fun_prop
    have hi := (hD₂.mul hsin).intervalIntegrable (μ := volume) 0 1
    have hj := ((hf.continuous.mul hsin).const_mul (k ^ 2)).intervalIntegrable (μ := volume) 0 1
    unfold c rayleighSineCoefficient rayleighBenardVertical
    simp only [sub_mul, mul_assoc (k ^ 2)]
    calc
      _ = (∫ z in (0 : ℝ)..1, deriv (deriv f) z * Real.sin (n * Real.pi * z)) -
          ∫ z in (0 : ℝ)..1, k ^ 2 * (f z * Real.sin (n * Real.pi * z)) :=
        intervalIntegral.integral_sub hi hj
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        change c (deriv (deriv f)) - k ^ 2 * c f = -q * c f
        rw [he]
        dsimp [q]
        ring
  have hmodal₁ : q ^ 2 * c w = Ra * k ^ 2 * c θ := by
    have hh : c (rayleighBenardVertical k (rayleighBenardVertical k w)) = Ra * k ^ 2 * c θ := by
      unfold c rayleighSineCoefficient
      simp_rw [funext (fun z => (hEq z).1)]
      simp only [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hproj _ hLw hLw₀ hLw₁, hproj _ hw hw₀ hw₁] at hh
    linear_combination hh
  have hmodal₂ : q * c θ = c w := by
    have hh : c w = -c (rayleighBenardVertical k θ) := by
      unfold c rayleighSineCoefficient
      simp_rw [← funext (fun z => (hEq z).2), neg_mul, intervalIntegral.integral_neg]
    rw [hproj _ hθ hθ₀ hθ₁] at hh
    linear_combination -hh
  refine ⟨n, hn', (rayleigh_benard_stationary_mode_iff (sq_pos_of_pos hk)
    (sq_pos_of_pos (mul_pos (by exact_mod_cast (show 0 < n from hn')) Real.pi_pos))).1 ?_⟩
  exact ⟨c w, c θ, hn, hmodal₁, hmodal₂⟩

end Coelestis.ContinuumMechanics
