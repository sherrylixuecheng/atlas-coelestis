import CoelestisStatements.QuantumFieldTheory.SchwingerFockCARAssembly

/-!
# Relative Dirac scattering phases and the finite Schwinger Fock gate (QF-25)

In a longitudinal field with sweep rate b > 0, reflect the time coordinate
of a normalized incoming two-component spinor about its kinetic-momentum
crossing. The reflected spinor with its lower component negated gives the
outgoing positive-energy state. Its conjugate orthogonal partner gives the
outgoing negative-energy state. These exact solutions fix a relative phase
convention. Conservation of two Wronskians gives the complex connection
coefficients from the components at the crossing, and the existing
Landau–Zener connection gives the positive-energy coefficient's modulus.

For a finite family of independent channels, these complex coefficients
determine the pair gate and its complex empty-state amplitude. Cohen and
McGady, arXiv:0807.1117, Sections II–III, supply the physical
vacuum-overlap and constant-field scattering setting. The reflection-fixed
coordinates are local to this proof. No comparison with an independently
phase-normalized adiabatic basis, continuum implementability or
renormalized effective action is claimed.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Reflection in the time of zero kinetic momentum. -/
noncomputable def schwingerDiracReflectTime (b k t : ℝ) : ℝ := -(2 * (k / b)) - t

/-- Amplitude of the outgoing negative-energy state in the reflected frame. -/
noncomputable def schwingerDiracRelativeAlpha (b k : ℝ) (u v : ℝ → ℂ) : ℂ :=
  2 * u (-k / b) * v (-k / b)

/-- Amplitude of the outgoing positive-energy state in the reflected frame. -/
noncomputable def schwingerDiracRelativeBeta (b k : ℝ) (u v : ℝ → ℂ) : ℂ :=
  ((Complex.normSq (u (-k / b)) - Complex.normSq (v (-k / b)) : ℝ) : ℂ)

/-- The reflected exact solutions form an outgoing frame for the incoming
spinor, with constant complex coefficients fixed by its crossing values. -/
theorem schwinger_dirac_relative_scattering_amplitudes (b k M : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u (-k / b)) + Complex.normSq (v (-k / b)) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0)) :
    let r := schwingerDiracReflectTime b k
    let α := schwingerDiracRelativeAlpha b k u v
    let β := schwingerDiracRelativeBeta b k u v
    IsSchwingerDiracMode b k M (fun t => u (r t)) (fun t => -v (r t)) ∧
    IsSchwingerDiracMode b k M (fun t => star (v (r t))) (fun t => star (u (r t))) ∧
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M (u (r t)) (-v (r t)))
      atTop (𝓝 1) ∧
    Tendsto (fun t => schwingerPositiveEnergyWeight (k + b * t) M
      (star (v (r t))) (star (u (r t)))) atTop (𝓝 0) ∧
    (∀ t, u t = α * star (v (r t)) + β * u (r t) ∧
      v t = α * star (u (r t)) - β * v (r t)) ∧
    Complex.normSq α + Complex.normSq β = 1 ∧
    Complex.normSq β = Real.exp (-Real.pi * M ^ 2 / b) := by
  sorry

/-- The finite Fock gate uses the complex coefficients of the Dirac
scattering frame. Its full vacuum matrix element is their coherent product. -/
theorem schwinger_dirac_scattering_fock_amplitude {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ℝ) (hb : 0 < b) (k M : ι → ℝ) (u v : ι → ℝ → ℂ)
    (hMode : ∀ i, IsSchwingerDiracMode b (k i) (M i) (u i) (v i))
    (hNorm : ∀ i, Complex.normSq (u i (-k i / b)) + Complex.normSq (v i (-k i / b)) = 1)
    (hIncoming : ∀ i, Tendsto (v i) atBot (𝓝 0)) :
    let α := fun i => schwingerDiracRelativeAlpha b (k i) (u i) (v i)
    let β := fun i => schwingerDiracRelativeBeta b (k i) (u i) (v i)
    schwingerFockGate α β ∈ Matrix.unitaryGroup (ι → Fin 4) ℂ ∧
    (∀ i, let G := schwingerPairGate (α i) (β i)
      G * schwingerPairAnn 0 * Gᴴ =
        α i • schwingerPairAnn 0 - β i • (schwingerPairAnn 1)ᴴ ∧
      G * schwingerPairAnn 1 * Gᴴ =
        α i • schwingerPairAnn 1 + β i • (schwingerPairAnn 0)ᴴ) ∧
    schwingerFockGate α β (fun _ => 0) (fun _ => 0) =
      ∏ i, (2 * u i (-k i / b) * v i (-k i / b)) ∧
    schwingerFockPersistence α β = ∏ i, (1 - Real.exp (-Real.pi * M i ^ 2 / b)) := by
  sorry

end Coelestis.QuantumFieldTheory
