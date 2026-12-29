import CoelestisStatements.AdvancedQuantum.LandauClosureSpectrum

/-!
# QA-19 · Schwartz core of the α-gauge Landau Hamiltonian; Stone generators (statement)

**Theory.** (1) For the vector potential `A_α = (−α B y, (1 − α) B x)` (QA-37 conventions) and
`m, e, B > 0`, the α-gauge magnetic Schrödinger operator `(Πₓ² + Π_y²)/(2m)` with domain the
Schwartz classes in `L²(ℝ²)` is essentially self-adjoint; its closure is `G_α H̄ G_α⁻¹`
(`G_α = e^{−iαeBxy/ħ}`, `H̄` the closed Landau-gauge Hamiltonian) and has spectrum
`{ħω_c(n + 1/2)}`. (2) For a direction `u`, the magnetic translations `U_{su}` rephased by
`e^{iφ(s)}`, `φ(s) = (eB/ħ)(2α − 1)u₁u₂ s²/2`, form a strongly continuous one-parameter unitary
group whose derivative at `0` on a Schwartz function `f` is `−(i/ħ)K_u f`,
`K_u = u₁(−iħ∂ₓ − (1 − α)eBy) + u₂(−iħ∂_y + αeBx)`.

**Setting.** QA-37/QA-46 conventions; Lebesgue measure on `ℝ × ℝ`; unitaries are linear
isometric equivalences of `L²`, characterised by their a.e. action; `IsEssentiallySelfAdjoint`
means the closure is self-adjoint; the spectrum is Hilbert6's `pmapSpectrum`.

**Assumptions.** All explicit: `m, e, B > 0` in (1); none in (2).

**Not covered.** That `𝓢` is a core for the Stone generator in (2); weak eigenfunctions; the
spectral measure.

Catalogue: toward QA-19 (proposed numbering after QA-19.74).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants
open Hilbert6.Spectral.Unbounded (pmapSpectrum)

namespace Coelestis.AdvancedQuantum

/-- **`𝓢(ℝ²)` is a core of the α-gauge Landau Hamiltonian.** For every gauge `α` and
`m, e, B > 0`, with `G` the gauge unitary `e^{−iκxy}`, `κ = αeB/ħ`, and `H` the operator with
domain `G(dom H̄)` and action `G H̄ G⁻¹` (`H̄` the closure of the Schwartz-core Landau-gauge
Hamiltonian), the α-gauge differential operator `L_α` with domain the Schwartz classes and action
`magneticHamiltonian α m e B` (a.e.) is closable, `closure L_α = H`, `L_α` is essentially
self-adjoint, and its closure has spectrum `{ħω_c(n + 1/2) : n ∈ ℕ}`. -/
theorem landauGaugeHamiltonian_schwartz_core (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) :
    ∃ G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
        fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p) ∧
      ∃ H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
        (∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain) ∧
        (∀ f (hf : f ∈ H.domain)
            (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
          H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩)) ∧
        ∃ Lα : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
          (∀ f, f ∈ Lα.domain ↔ ∃ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s = f) ∧
          (∀ (s : 𝓢(ℝ × ℝ, ℂ)) (hs : schwartzL2 s ∈ Lα.domain),
            (Lα ⟨schwartzL2 s, hs⟩ : ℝ × ℝ → ℂ) =ᵐ[volume]
              fun p => magneticHamiltonian α m e B (fun x y => s (x, y)) p.1 p.2) ∧
          Lα.IsClosable ∧ Lα.closure = H ∧ Lα.IsEssentiallySelfAdjoint ∧
          pmapSpectrum Lα.closure = Set.range (fun n : ℕ => (landauLevel m e B n : ℂ)) := by
  sorry

/-- **Stone generators of the magnetic translations.** For every gauge `α`, all `e, B` and a
direction `u`, let `U` be a family of unitaries of `L²(ℝ²)` acting a.e. as the magnetic
translations `T_v`, and `V_s = e^{iφ(s)} U_{su}` with the phase
`φ(s) = (eB/ħ)(2α − 1)u₁u₂ s²/2` (which cancels the cocycle `ω(su, tu) = (eB/ħ)(2α − 1)u₁u₂ st`).
Then `s ↦ V_s` is a strongly continuous one-parameter group of isometries (`V_0 = 1`,
`V_s V_t = V_{s+t}`, hence unitary), and on every Schwartz class `f` it is differentiable at
`s = 0` in `L²` with derivative `−(i/ħ) K_u f`, where `K_u f` is the Schwartz function
`u₁(−iħ∂ₓ − (1 − α)eBy) f + u₂(−iħ∂_y + αeBx) f` (the magnetic momentum commuting with the
kinetic momenta `Π`). -/
theorem magneticTranslation_L2_stoneGenerator (α e B : ℝ) (u : ℝ × ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U v f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B v.1 v.2 (fun x y => f (x, y)) p.1 p.2) :
    (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * (0 : ℝ) ^ 2 / 2 : ℝ) : ℂ)) •
        U ((0 : ℝ) • u) f = f) ∧
    (∀ (s t : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) (cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * t ^ 2 / 2 : ℝ) : ℂ)) •
          U (t • u) f) =
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * (s + t) ^ 2 / 2 : ℝ) : ℂ)) •
        U ((s + t) • u) f) ∧
    (∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      ‖cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) f‖ = ‖f‖) ∧
    (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), Continuous fun s : ℝ =>
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) f) ∧
    ∀ f : 𝓢(ℝ × ℝ, ℂ), ∃ k : 𝓢(ℝ × ℝ, ℂ),
      (∀ p : ℝ × ℝ, k p =
        (u.1 : ℂ) * (-(I * ((ℏ : ℝ) : ℂ)) * fderiv ℝ f p (1, 0) -
          (((1 - α) * e * B * p.2 : ℝ) : ℂ) * f p) +
        (u.2 : ℂ) * (-(I * ((ℏ : ℝ) : ℂ)) * fderiv ℝ f p (0, 1) +
          ((α * e * B * p.1 : ℝ) : ℂ) * f p)) ∧
      HasDerivAt (fun s : ℝ =>
          cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
            U (s • u) (schwartzL2 f))
        ((-(I / ((ℏ : ℝ) : ℂ))) • schwartzL2 k) 0 := by
  sorry

end Coelestis.AdvancedQuantum
