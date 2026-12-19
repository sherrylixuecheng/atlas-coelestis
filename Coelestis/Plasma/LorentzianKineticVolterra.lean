import Coelestis.Plasma.LorentzianEquilibriumMemory
import Coelestis.Plasma.VlasovModeDuhamel

/-!
# PL-08 · The self-consistent Volterra law for a Lorentzian equilibrium

For a nonzero spatial wave number the linearized Fourier mode streams at
frequency k v and is forced by its own integrated charge density times
the equilibrium velocity derivative. Under the stated differentiability
and integrability hypotheses, Duhamel's formula and Fubini reduce this
kinetic equation to a closed Volterra equation with the explicit Lorentzian
kernel. This is a reduction for classical mode solutions. General equilibrium
profiles and existence for arbitrary initial perturbations are separate.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

/-- Free streaming in velocity followed by velocity integration. -/
noncomputable def lorentzianFreeDensity (f₀ : ℝ → ℂ) (k t : ℝ) : ℂ :=
  ∫ v : ℝ, Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * f₀ v

/-- The actual charge density of a classical Lorentzian kinetic mode satisfies
the closed memory equation. The sign corresponds to the repulsive Poisson coupling. -/
theorem lorentzian_kinetic_volterra (f : ℝ → ℝ → ℂ) (w k ω t : ℝ)
    (hw : 0 < w) (hk : k ≠ 0) (ht : 0 ≤ t)
    (hρ : Continuous (fun s : ℝ => ∫ v : ℝ, f s v))
    (hODE : ∀ v : ℝ, ∀ s ∈ uIcc 0 t,
      HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s)
    (hFree : Integrable (fun v : ℝ =>
      Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * f 0 v))
    (hMixed : Integrable
      (fun p : ℝ × ℝ => Complex.exp (-(Complex.I * k * ((t - p.1 : ℝ) : ℂ)) * (p.2 : ℂ)) *
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ v : ℝ, f p.1 v) *
          lorentzianEquilibriumDerivative w p.2))
      ((volume.restrict (uIoc 0 t)).prod volume)) :
    (∫ v : ℝ, f t v) = lorentzianFreeDensity (f 0) k t +
      ∫ s in (0 : ℝ)..t, ((-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
        (Real.exp (-(w * |k|) * (t - s)) : ℂ)) * (∫ v : ℝ, f s v) := by
  let q : ℂ := -(ω : ℂ) ^ 2 / (Complex.I * k)
  let ρ : ℝ → ℂ := fun s => ∫ v : ℝ, f s v
  let F : ℝ → ℝ → ℂ := fun s v =>
    Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) *
      (q * ρ s * lorentzianEquilibriumDerivative w v)
  have hProd : Integrable (Function.uncurry F)
      ((volume.restrict (uIoc 0 t)).prod volume) := hMixed
  have hD (v : ℝ) :
      f t v = Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * f 0 v +
        ∫ s in (0 : ℝ)..t, F s v := by
    have hS : Continuous (fun s => q * ρ s * lorentzianEquilibriumDerivative w v) :=
      (continuous_const.mul hρ).mul continuous_const
    have h := vlasov_mode_duhamel (Complex.I * k * (v : ℂ)) (fun r => f r v)
      _ t (hODE v) hS
    have hInitial : -(Complex.I * (k : ℂ) * (v : ℂ)) * (t : ℂ) =
        -(Complex.I * k * t) * v := by ring
    have hPhase (s : ℝ) : -(Complex.I * (k : ℂ) * (v : ℂ)) * ((t : ℂ) - s) =
        -(Complex.I * k * ((t - s : ℝ) : ℂ)) * v := by push_cast <;> ring
    simpa only [hInitial, hPhase, F] using h
  have hTime : Integrable (fun v : ℝ => ∫ s in (0 : ℝ)..t, F s v) := by
    have h := hProd.integral_prod_right
    simpa only [Function.uncurry, intervalIntegral.integral_of_le ht,
      uIoc_of_le ht] using h
  calc
    (∫ v : ℝ, f t v) = lorentzianFreeDensity (f 0) k t +
        ∫ v : ℝ, ∫ s in (0 : ℝ)..t, F s v := by
      unfold lorentzianFreeDensity
      rw [← integral_add hFree hTime]
      exact integral_congr_ae (Filter.Eventually.of_forall hD)
    _ = lorentzianFreeDensity (f 0) k t +
        ∫ s in (0 : ℝ)..t, ∫ v : ℝ, F s v := by
      rw [intervalIntegral_integral_swap hProd]
    _ = _ := by
      congr 1
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have hComm (v : ℝ) : F s v =
          ρ s * (q * (Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) *
            lorentzianEquilibriumDerivative w v)) := by
        unfold F
        ring
      simp_rw [hComm, MeasureTheory.integral_const_mul]
      rw [lorentzian_equilibrium_kinetic_memory w k (t - s) ω hw hk hts]
      ring

end Coelestis.Plasma
