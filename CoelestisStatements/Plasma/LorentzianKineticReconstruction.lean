import CoelestisStatements.Plasma.LorentzianKineticVolterra
import CoelestisStatements.Plasma.LorentzianVolterraSolvability

/-!
# PL-08 · Existence of the self-consistent kinetic mode about a Lorentzian equilibrium

**Theory.** Linearized Vlasov–Poisson for one spatial Fourier mode k about a homogeneous
equilibrium F₀: ∂ₜf̂ + i k v f̂ = −(ω²/(i k)) ρ̂(t) F₀′(v) with ρ̂(t) = ∫ f̂(t, v) dv (repulsive
Poisson coupling, plasma frequency ω). This module constructs the kinetic solution for an
arbitrary initial mode, completing the reduction to the density Volterra equation (PL-62) and
its solvability (PL-68).

**Setting and assumptions.** Normalized Lorentzian equilibrium of width w > 0
(`lorentzianEquilibriumDerivative`), nonzero real wave number k, real ω, and an integrable
initial mode f₀ : ℝ → ℂ (no further regularity or decay).

**Results.**
* `lorentzianKineticMode_hasDerivAt`: for any continuous density history ρ, the Duhamel
  formula `lorentzianKineticMode` solves the forced streaming equation at every (t, v).
* `lorentzianKineticMode_density`: for t ≥ 0 its velocity integral is the free-streaming density
  plus the memory term ∫₀ᵗ −ω²(t−s)e^{−w|k|(t−s)} ρ(s) ds.
* `lorentzian_kinetic_mode_exists` (headline): every integrable initial mode is the initial
  value of a classical self-consistent solution f̂ of the linearized Vlasov–Poisson mode
  equation for all t ≥ 0, with continuous density on [0, ∞) obeying the density Volterra law.

**Proof sketch.** Take ρ to be the continuous solution of the Volterra equation with forcing
the (continuous) free-streaming density (PL-68). The Duhamel formula is differentiable by the
fundamental theorem of calculus. Fubini and the Lorentzian memory kernel (PL-08 memory module)
give its velocity integral; the Volterra equation identifies it with ρ.

**Not covered.** Uniqueness of the kinetic solution among all classical modes (PL-62 plus PL-68
give uniqueness of the density only under the integrability hypotheses of PL-62), the
nonlinear problem, general (non-Lorentzian) equilibria, and the Landau-damping rate for general
initial data (cf. the counterexample in PL-61).

Catalogue id: PL-08. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Coelestis.Elasticity
open scoped Topology

namespace Coelestis.Plasma

/-- Duhamel reconstruction of the kinetic Fourier mode from its initial value f₀ and a
density history ρ. -/
noncomputable def lorentzianKineticMode (f₀ ρ : ℝ → ℂ) (w k ω t v : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * k * t) * (v : ℂ)) * f₀ v +
    ∫ s in (0 : ℝ)..t, Complex.exp (-(Complex.I * k * ((t - s : ℝ) : ℂ)) * (v : ℂ)) *
      ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * ρ s * lorentzianEquilibriumDerivative w v)

/-- The Duhamel mode solves the forced streaming equation for every continuous density
history, at every time and velocity. -/
theorem lorentzianKineticMode_hasDerivAt (f₀ ρ : ℝ → ℂ) (w k ω : ℝ) (hρ : Continuous ρ)
    (t v : ℝ) :
    HasDerivAt (fun r => lorentzianKineticMode f₀ ρ w k ω r v)
      ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * ρ t * lorentzianEquilibriumDerivative w v -
        (Complex.I * k * (v : ℂ)) * lorentzianKineticMode f₀ ρ w k ω t v) t := by
  sorry

/-- The velocity derivative of the normalized Lorentzian is continuous and integrable. -/
theorem lorentzianEquilibriumDerivative_continuous_integrable (w : ℝ) (hw : 0 < w) :
    Continuous (lorentzianEquilibriumDerivative w) ∧
      Integrable (lorentzianEquilibriumDerivative w) := by
  sorry

/-- For t ≥ 0 the density of the Duhamel mode is the free-streaming density plus the
Lorentzian memory term of the density history. -/
theorem lorentzianKineticMode_density (f₀ ρ : ℝ → ℂ) (w k ω t : ℝ) (hw : 0 < w) (hk : k ≠ 0)
    (ht : 0 ≤ t) (hf₀ : Integrable f₀) (hρ : Continuous ρ) :
    (∫ v : ℝ, lorentzianKineticMode f₀ ρ w k ω t v) = lorentzianFreeDensity f₀ k t +
      ∫ s in (0 : ℝ)..t, ((-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
        (Real.exp (-(w * |k|) * (t - s)) : ℂ)) * ρ s := by
  sorry

/-- The free-streaming density of an integrable initial mode is continuous in time. -/
theorem lorentzianFreeDensity_continuous (f₀ : ℝ → ℂ) (k : ℝ) (hf₀ : Integrable f₀) :
    Continuous (lorentzianFreeDensity f₀ k) := by
  sorry

/-- **PL-08 (existence of the kinetic mode).** For the normalized Lorentzian equilibrium of
width w > 0 and a nonzero wave number k, every integrable initial Fourier mode f₀ is the
initial value of a classical solution of the self-consistent linearized Vlasov–Poisson mode
equation ∂ₜf + i k v f = −(ω²/(i k)) (∫ f dv) F₀′(v) for all t ≥ 0, whose density is
continuous on [0, ∞) and obeys the density Volterra law. -/
theorem lorentzian_kinetic_mode_exists (f₀ : ℝ → ℂ) (w k ω : ℝ) (hw : 0 < w) (hk : k ≠ 0)
    (hf₀ : Integrable f₀) :
    ∃ f : ℝ → ℝ → ℂ, (∀ v, f 0 v = f₀ v) ∧
      ContinuousOn (fun s => ∫ v : ℝ, f s v) (Ici 0) ∧
      (∀ v : ℝ, ∀ s : ℝ, 0 ≤ s → HasDerivAt (fun r => f r v)
        ((-(ω : ℂ) ^ 2 / (Complex.I * k)) * (∫ y : ℝ, f s y) *
            lorentzianEquilibriumDerivative w v -
          (Complex.I * k * (v : ℂ)) * f s v) s) ∧
      (∀ t : ℝ, 0 ≤ t → (∫ v : ℝ, f t v) = lorentzianFreeDensity f₀ k t +
        ∫ s in (0 : ℝ)..t, ((-(ω : ℂ) ^ 2) * ((t - s : ℝ) : ℂ) *
          (Real.exp (-(w * |k|) * (t - s)) : ℂ)) * (∫ v : ℝ, f s v)) := by
  sorry

end Coelestis.Plasma
