import CoelestisStatements.AdvancedQuantum.LandauClosureSpectrum

/-!
# QA-19 · Gauge covariance of the Landau Hamiltonian (statement)

**Theory.** For the vector potential `A_α = (−α B y, (1 − α) B x)` (QA-37 conventions) one has
`A_α = A_0 + ∇χ`, `χ = −αBxy`, so the gauge transformation is multiplication by
`e^{ieχ/ħ} = e^{−iκxy}`, `κ = αeB/ħ`. It intertwines the Landau-gauge and α-gauge magnetic
Schrödinger operators pointwise on `C²` functions, is a unitary of `L²(ℝ²)` and an automorphism of
`𝓢(ℝ², ℂ)`. Conjugating the closure `H̄` of the Schwartz-core Landau-gauge Hamiltonian gives an
operator `H_α` (domain `G(dom H̄)`, action `G H̄ G⁻¹`) which is self-adjoint with spectrum
`{ħω_c(n + 1/2)}`, contains `𝓢` in its domain and acts there as the α-gauge differential
operator; the α-gauge magnetic translations commute with `H_α`.

**Setting.** QA-37/QA-46 conventions; Lebesgue measure on `ℝ × ℝ`; unitaries are linear
isometric equivalences of `L²`, characterised by their a.e. action; the spectrum is Hilbert6's
`pmapSpectrum`; `landauSchwartzHamiltonian m e B` from `LandauSchwartzCore`.

**Assumptions.** All explicit: `m, e, B > 0` for self-adjointness and the spectrum; no sign
conditions for the pointwise identity, the unitary, the Schwartz automorphism or the
commutation with magnetic translations.

**Not covered.** `𝓢` as a core of `H_α`; weak eigenfunctions; the spectral measure.

Catalogue: toward QA-19 (proposed QA-19.71–QA-19.74).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

namespace Coelestis.AdvancedQuantum

/-- **Gauge covariance of the magnetic Schrödinger operator (pointwise).** For every gauge `α`,
all `m, e, B` and every `C²` wave function `ψ`, multiplying by the gauge phase
`e^{−iκxy}`, `κ = αeB/ħ`, intertwines the Landau-gauge operator with the α-gauge one:
`H_α(e^{−iκxy} ψ) = e^{−iκxy} H_0 ψ`. -/
theorem magneticHamiltonian_gaugeTransform (α m e B : ℝ) (ψ : ℝ → ℝ → ℂ)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) :
    magneticHamiltonian α m e B
        (fun x y => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (x * y) : ℝ) : ℂ))) * ψ x y) =
      fun x y => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (x * y) : ℝ) : ℂ))) *
        magneticHamiltonian 0 m e B ψ x y := by
  sorry

/-- **The gauge transformation is unitary and preserves Schwartz space.** For every gauge `α`
and all `m, e, B` there is a unitary `G` of `L²(ℝ²)` acting a.e. as multiplication by
`e^{−iκxy}`, `κ = αeB/ħ`, and a continuous linear automorphism `S` of `𝓢(ℝ², ℂ)` acting by the
same phase, compatible with the inclusion `𝓢 → L²`, with
`H_α (S s) = S (H_0 s)` pointwise for every Schwartz function `s`. -/
theorem landauGauge_unitary_schwartz (α m e B : ℝ) :
    ∃ G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p) ∧
      ∃ S : 𝓢(ℝ × ℝ, ℂ) ≃L[ℂ] 𝓢(ℝ × ℝ, ℂ),
        (∀ (s : 𝓢(ℝ × ℝ, ℂ)) (p : ℝ × ℝ),
          S s p = cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * s p) ∧
        (∀ s : 𝓢(ℝ × ℝ, ℂ), G (schwartzL2 s) = schwartzL2 (S s)) ∧
        ∀ (s : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ),
          magneticHamiltonian α m e B (fun x' y' => S s (x', y')) x y =
            S (schwartzLandauOp m e B s) (x, y) := by
  sorry

/-- **The α-gauge Landau Hamiltonian is self-adjoint with the Landau spectrum.** For every gauge
`α` and `m, e, B > 0`, with `G` the gauge unitary `e^{−iκxy}`, `κ = αeB/ħ`, there is an operator
`H` on `L²(ℝ²)` with domain `G(dom H̄)` and action `H f = G H̄ G⁻¹ f`, where `H̄` is the closure of
the Schwartz-core Landau-gauge Hamiltonian. It is self-adjoint, its spectrum is
`{ħω_c(n + 1/2) : n ∈ ℕ}`, and every Schwartz class lies in its domain, where `H` acts as the
α-gauge differential operator `(Πₓ² + Π_y²)/(2m)`. -/
theorem landauGaugeHamiltonian_selfAdjoint_spectrum (α m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
    ∃ G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p) ∧
      ∃ H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
        (∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain) ∧
        (∀ f (hf : f ∈ H.domain)
            (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
          H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩)) ∧
        IsSelfAdjoint H ∧
        pmapSpectrum H = Set.range (fun n : ℕ => (landauLevel m e B n : ℂ)) ∧
        ∀ s : 𝓢(ℝ × ℝ, ℂ), ∃ hs : schwartzL2 s ∈ H.domain,
          (H ⟨schwartzL2 s, hs⟩ : ℝ × ℝ → ℂ) =ᵐ[volume]
            fun p => magneticHamiltonian α m e B (fun x y => s (x, y)) p.1 p.2 := by
  sorry

/-- **Magnetic translations commute with the α-gauge Landau Hamiltonian.** For every gauge `α`,
all `m, e, B` and every `(a, b)`: let `G` act a.e. as the gauge phase `e^{−iκxy}`,
`κ = αeB/ħ`, and let `H` have domain `G(dom H̄)` and act as `G H̄ G⁻¹` (`H̄` the closure of the
Schwartz-core Landau-gauge Hamiltonian). Every unitary `U` acting a.e. as the α-gauge magnetic
translation `T^α_{(a,b)}` maps `dom H` onto itself and `H U f = U H f` there. -/
theorem magneticTranslation_L2_commute_gaugeHamiltonian (α m e B a b : ℝ)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p)
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (U : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hU : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (U f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B a b (fun x y => f (x, y)) p.1 p.2) :
    (∀ f, U f ∈ H.domain ↔ f ∈ H.domain) ∧
    ∀ f (hf : f ∈ H.domain) (hUf : U f ∈ H.domain), H ⟨U f, hUf⟩ = U (H ⟨f, hf⟩) := by
  sorry

end Coelestis.AdvancedQuantum
