import CoelestisStatements.QuantumFieldTheory.SchwingerDiracTensorEvolution

/-!
# Endpoint leakage and switched Schwinger vacuum-rate comparison (QF-25)

For a homogeneous field acting over a finite time interval, evolution
inside the interval is the constant-sweep propagator. At switch-on the
negative-energy state is prepared, and at switch-off its negative-energy
component is measured. In the two scattering frames, the normalized
prepared and analyzed states can each be rephased so that the first
coordinate is real and nonnegative. The second coordinates record the
endpoint leakage into the orthogonal component.

The exact finite-time matrix transfer gives the vacuum amplitude in
these endpoint coordinates. A bound in the two leakage norms controls
the change in the persistence probability. For a growing family of
finite regulators, a uniform positive floor on asymptotic survival,
a pointwise small leakage bound, and a vanishing weighted aggregate
leakage transfer convergence of the reference rate to the switched
rate. These estimates on the endpoint coordinates, including their
uniformity in the longitudinal and transverse momentum labels, remain
inputs. Physical switching and periodic box mode counting follow the
setting of Cohen and McGady, arXiv:0807.1117, Secs. II–III.

Catalogue parent: QF-25. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter
open scoped Topology BigOperators Matrix

namespace Coelestis.QuantumFieldTheory

/-- Real nonnegative first coordinate of a normalized endpoint state with
second coordinate z, after choosing the endpoint phase. -/
noncomputable def schwingerEndpointFirst (z : ℂ) : ℝ :=
  Real.sqrt (1 - Complex.normSq z)

/-- Vacuum amplitude for endpoint coordinates a, c as the second
components, using the reflection-frame scattering coefficients α and β. -/
noncomputable def schwingerEndpointAmplitude (α β a c : ℂ) : ℂ :=
  (schwingerEndpointFirst c : ℂ) * (α * (schwingerEndpointFirst a : ℂ) - star β * a) +
    star c * (β * (schwingerEndpointFirst a : ℂ) + star α * a)

/-- The endpoint vacuum matrix element of the finite-time propagator
equals the endpoint amplitude in scattering coordinates. -/
theorem schwinger_switched_pair_amplitude (b k M s t : ℝ) (hb : 0 < b)
    (u v : ℝ → ℂ) (hMode : IsSchwingerDiracMode b k M u v)
    (hNorm : Complex.normSq (u (-k / b)) + Complex.normSq (v (-k / b)) = 1)
    (hIncoming : Tendsto v atBot (𝓝 0)) (a c : ℂ) :
    let A := schwingerPairGate (schwingerEndpointFirst a) a
    let C := schwingerPairGate (schwingerEndpointFirst c) c
    (Cᴴ * schwingerDiracFramedPairTransfer b k u v s t * A) 0 0 =
      schwingerEndpointAmplitude (schwingerDiracRelativeAlpha b k u v)
        (schwingerDiracRelativeBeta b k u v) a c := by
  sorry

/-- The endpoint leakage norms bound the absolute error in the no-pair
probability, allowing arbitrary complex phases for the second coordinates. -/
theorem schwinger_endpoint_probability_error (α β a c : ℂ)
    (hS : Complex.normSq α + Complex.normSq β = 1)
    (ha : ‖a‖ ≤ 1) (hc : ‖c‖ ≤ 1) :
    |Complex.normSq (schwingerEndpointAmplitude α β a c) - Complex.normSq α| ≤
      24 * (‖a‖ + ‖c‖) := by
  sorry

/-- Transfer of the reference vacuum-decay limit along a sequence of
finite regulators under pointwise survival and aggregate endpoint bounds. -/
theorem schwinger_switched_logRate_tendsto {ι : Type*}
    (bins : ℕ → Finset ι) (weight : ℕ → ι → ℝ)
    (α β a c : ℕ → ι → ℂ) (δ rate : ℝ) (hδ : 0 < δ)
    (hWeight : ∀ n i, i ∈ bins n → 0 ≤ weight n i)
    (hS : ∀ n i, i ∈ bins n → Complex.normSq (α n i) + Complex.normSq (β n i) = 1)
    (ha : ∀ n i, i ∈ bins n → ‖a n i‖ ≤ 1)
    (hc : ∀ n i, i ∈ bins n → ‖c n i‖ ≤ 1)
    (hFloor : ∀ n i, i ∈ bins n → 2 * δ ≤ Complex.normSq (α n i))
    (hPointwise : ∀ n i, i ∈ bins n → 24 * (‖a n i‖ + ‖c n i‖) ≤ δ)
    (hBudget : Tendsto (fun n => ∑ i ∈ bins n, weight n i * (‖a n i‖ + ‖c n i‖))
      atTop (𝓝 0))
    (hReference : Tendsto (fun n => ∑ i ∈ bins n, weight n i * (-Real.log (Complex.normSq (α n i))))
      atTop (𝓝 rate)) :
    Tendsto (fun n => ∑ i ∈ bins n, weight n i *
      (-Real.log (Complex.normSq (schwingerEndpointAmplitude (α n i) (β n i) (a n i) (c n i)))))
      atTop (𝓝 rate) := by
  sorry

end Coelestis.QuantumFieldTheory
