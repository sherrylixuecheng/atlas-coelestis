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
  sorry

private theorem rayleigh_complex_components_continuous (u : ℝ → ℂ)
    (hr : Continuous (fun x => (u x).re)) (hi : Continuous (fun x => (u x).im)) :
    Continuous u := by
  sorry

private theorem rayleigh_complex_vertical_continuous (k : ℝ) (u : ℝ → ℂ)
    (hr : ContDiff ℝ 2 (fun z => (u z).re))
    (hi : ContDiff ℝ 2 (fun z => (u z).im)) :
    Continuous (rayleighComplexVertical k u) := by
  sorry

private noncomputable def complexSineCoefficient (n : ℕ) (u : ℝ → ℂ) : ℂ :=
  ∫ z in (0 : ℝ)..1, u z * (Real.sin (n * Real.pi * z) : ℂ)

private theorem complex_sine_weight_int (n : ℕ) (u : ℝ → ℂ) (hu : Continuous u) :
    IntervalIntegrable (fun z => u z * (Real.sin (n * Real.pi * z) : ℂ)) volume 0 1 := by
  sorry

private theorem complex_sine_coefficient_re (n : ℕ) (u : ℝ → ℂ) (hu : Continuous u) :
    (complexSineCoefficient n u).re = rayleighSineCoefficient n (fun z => (u z).re) := by
  sorry

private theorem complex_sine_coefficient_im (n : ℕ) (u : ℝ → ℂ) (hu : Continuous u) :
    (complexSineCoefficient n u).im = rayleighSineCoefficient n (fun z => (u z).im) := by
  sorry

private theorem complex_sine_project_vertical (n : ℕ) (k : ℝ) (u : ℝ → ℂ)
    (hr : ContDiff ℝ 2 (fun z => (u z).re))
    (hi : ContDiff ℝ 2 (fun z => (u z).im))
    (h₀ : u 0 = 0) (h₁ : u 1 = 0) :
    complexSineCoefficient n (rayleighComplexVertical k u) =
      -((k ^ 2 + ((n : ℝ) * Real.pi) ^ 2 : ℝ) : ℂ) * complexSineCoefficient n u := by
  sorry

private theorem complex_sine_project_linear (n : ℕ) (a b : ℂ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    complexSineCoefficient n (fun z => a * f z - b * g z) =
      a * complexSineCoefficient n f - b * complexSineCoefficient n g := by
  sorry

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
  sorry

end Coelestis.ContinuumMechanics
