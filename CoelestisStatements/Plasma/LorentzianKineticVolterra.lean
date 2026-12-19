import CoelestisStatements.Plasma.LorentzianEquilibriumMemory
import CoelestisStatements.Plasma.VlasovModeDuhamel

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
  sorry

end Coelestis.Plasma
