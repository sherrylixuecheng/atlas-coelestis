import CoelestisStatements.AMOPhysics.FanoElasticBackground
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# AM-28 · A flat continuum produces the elastic Fano pole

A flat finite band with positive coupling density g gives the projected
discrete-level self-energy g ∫ (z−u)⁻¹ du. Evaluate the integral in the
upper half-plane and take its interior boundary value. The principal shift
is g log((x−a)/(b−x)) and the half-width is πg. Feed the resulting discrete
resolvent into the on-shell elastic single-channel scattering formula.
The normalized elastic background then gives the Fano line shape in the
energy-dependent detuning. General densities and inelastic optical
vertices are outside this flat-band result.
-/

set_option autoImplicit false
open Complex Filter Set
open scoped ComplexConjugate Topology
namespace Coelestis.AMOPhysics

/-- Constant coupling spectral density on the finite band [a,b]. -/
noncomputable def fanoFlatSelfEnergy (a b g : ℝ) (z : ℂ) : ℂ :=
  ∫ u in a..b, (g : ℂ) / (z - (u : ℂ))

/-- The interior real shift of the flat-band self-energy. -/
noncomputable def fanoFlatShift (a b g x : ℝ) : ℝ :=
  g * (Real.log (x - a) - Real.log (b - x))

/-- Exact continuum resolvent integral in the upper half-plane. -/
theorem fano_flat_self_energy_eval (a b g : ℝ) (z : ℂ) (hz : 0 < z.im) :
    fanoFlatSelfEnergy a b g z =
      (g : ℂ) * (Complex.log (z - (a : ℂ)) - Complex.log (z - (b : ℂ))) := by
  sorry

/-- Eliminating the continuously indexed flat-band channel equations gives
the projected discrete resolvent with its self-energy integral. -/
theorem fano_flat_channel_elimination
    (a b E₀ : ℝ) (c z A : ℂ) (ψ : ℝ → ℂ) (hz : 0 < z.im)
    (hDiscrete : (z - (E₀ : ℂ)) * A - (∫ u in a..b, conj c * ψ u) = 1)
    (hChannel : ∀ u : ℝ, (z - (u : ℂ)) * ψ u = c * A) :
    A = (z - (E₀ : ℂ) - fanoFlatSelfEnergy a b (Complex.normSq c) z)⁻¹ := by
  sorry

/-- The imaginary part is the continuum decay half-width, and the real part
is the cutoff-band principal shift. -/
theorem fano_flat_self_energy_boundary (a b g x : ℝ) (ha : a < x) (hb : x < b) :
    Tendsto (fun ε : ℝ => fanoFlatSelfEnergy a b g ((x : ℂ) + (ε : ℂ) * I))
      (𝓝[>] 0) (𝓝 ((fanoFlatShift a b g x : ℂ) - (Real.pi * g : ℝ) * I)) := by
  sorry

/-- The actual continuum discrete resolvent yields the elastic Fano profile
when inserted into the on-shell single-channel scattering formula. -/
theorem fano_flat_continuum_profile (a b g x E₀ : ℝ) (ha : a < x) (hb : x < b)
    (hg : 0 < g) (B : ℂ) (hB : Complex.normSq B = 1) (hB₀ : B ≠ 1) :
    let Γ := Real.pi * g
    let ε₀ := (x - E₀ - fanoFlatShift a b g x) / Γ
    Tendsto (fun ε : ℝ =>
      let z := (x : ℂ) + (ε : ℂ) * I
      let R := (z - (E₀ : ℂ) - fanoFlatSelfEnergy a b g z)⁻¹
      Complex.normSq ((B * (1 - 2 * I * (Γ : ℂ) * R) - 1) / (B - 1)))
      (𝓝[>] 0) (𝓝 (((fanoElasticResidue B).re + ε₀) ^ 2 / (1 + ε₀ ^ 2))) := by
  sorry

end Coelestis.AMOPhysics
