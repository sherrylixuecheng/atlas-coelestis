import CoelestisStatements.Plasma.VlasovModeDuhamel

/-!
# PL-13 · Density reduction of the single Fourier mode initial-value problem

For a real nonzero spatial wave number, the normalized linearized
Vlasov–Poisson mode streams at frequency `kv`. Its source is the velocity
derivative of the equilibrium multiplied by the charge density and the
Poisson factor `i/k`. An integrable initial profile and integrable
equilibrium derivative permit velocity integration of the Duhamel formula.
Continuity of the density supplies integrability on each finite time
interval. Fubini then yields a Volterra law with the Fourier transform
of the equilibrium derivative as its kernel.

Conversely, a continuous density satisfying that law reconstructs the
classical-in-time kinetic mode with the prescribed initial profile. For
a fixed density the reconstruction is unique on forward times. The
equivalence is conditional on a continuous solution of the scalar
Volterra equation.

Catalogue id: PL-13. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace Coelestis.Plasma

/-- The free-streaming factor at wave number `k`, time lag `t` and velocity `v`. -/
noncomputable def penroseKineticStream (k t v : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (k : ℂ) * (t : ℂ)) * (v : ℂ))

/-- Velocity integration of a free-streaming profile. -/
noncomputable def penroseStreamingDensity (F : ℝ → ℂ) (k t : ℝ) : ℂ :=
  ∫ v, penroseKineticStream k t v * F v

/-- Duhamel reconstruction for an initial perturbation and a prescribed density history. -/
noncomputable def penroseKineticDuhamelMode (D f₀ ρ : ℝ → ℂ) (k t v : ℝ) : ℂ :=
  penroseKineticStream k t v * f₀ v +
    ∫ s in (0 : ℝ)..t, penroseKineticStream k (t - s) v * (Complex.I / (k : ℂ) * ρ s * D v)

/-- The scalar charge-density equation with the general equilibrium memory kernel. -/
def PenroseDensityVolterra (D f₀ ρ : ℝ → ℂ) (k : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ρ t = penroseStreamingDensity f₀ k t +
      ∫ s in (0 : ℝ)..t, (Complex.I / (k : ℂ) * penroseStreamingDensity D k (t - s)) * ρ s

/-- A classical-in-time forward kinetic mode with the given initial
profile and self-consistent, prescribed charge-density history. -/
def PenroseKineticInitialMode (D f₀ ρ : ℝ → ℂ) (k : ℝ) (f : ℝ → ℝ → ℂ) : Prop :=
  k ≠ 0 ∧ (∀ v, f 0 v = f₀ v) ∧
  ∀ t : ℝ, 0 ≤ t →
    Integrable (f t) ∧ ρ t = (∫ v, f t v) ∧
    ∀ v : ℝ, HasDerivAt (fun s => f s v)
      (Complex.I / (k : ℂ) * ρ t * D v - (Complex.I * (k : ℂ) * (v : ℂ)) * f t v) t

/-- The Duhamel mode is integrable in velocity, and velocity integration
produces the free term and the Volterra convolution. -/
theorem penrose_kinetic_duhamel_density (D f₀ ρ : ℝ → ℂ) (k t : ℝ)
    (hD : Integrable D) (hf₀ : Integrable f₀) (hρ : Continuous ρ) (ht : 0 ≤ t) :
    Integrable (penroseKineticDuhamelMode D f₀ ρ k t) ∧
    (∫ v, penroseKineticDuhamelMode D f₀ ρ k t v) = penroseStreamingDensity f₀ k t +
      ∫ s in (0 : ℝ)..t, (Complex.I / (k : ℂ) * penroseStreamingDensity D k (t - s)) * ρ s := by
  sorry

/-- Every self-consistent forward mode equals the Duhamel reconstruction
from its initial profile and density history. -/
theorem penrose_kinetic_initial_mode_eq_duhamel (D f₀ ρ : ℝ → ℂ) (k : ℝ)
    (hρ : Continuous ρ) (f : ℝ → ℝ → ℂ) (hMode : PenroseKineticInitialMode D f₀ ρ k f)
    (t : ℝ) (ht : 0 ≤ t) :
    f t = penroseKineticDuhamelMode D f₀ ρ k t := by
  sorry

/-- Solving the scalar Volterra law for a continuous density is equivalent
to realizing that density by a forward kinetic mode with the given initial profile. -/
theorem penrose_kinetic_initial_mode_iff_volterra (D f₀ ρ : ℝ → ℂ) (k : ℝ) (hk : k ≠ 0)
    (hD : Integrable D) (hf₀ : Integrable f₀) (hρ : Continuous ρ) :
    (∃ f : ℝ → ℝ → ℂ, PenroseKineticInitialMode D f₀ ρ k f) ↔
      PenroseDensityVolterra D f₀ ρ k := by
  sorry

end Coelestis.Plasma
