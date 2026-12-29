import CoelestisStatements.AdvancedQuantum.LandauClosureSpectrum

/-!
# QA-19 · `C_c^∞(ℝ²)` is a core of the α-gauge Landau Hamiltonian; weak eigenfunctions tested on `C_c^∞` (statement)

Spinless particle of charge `e`, mass `m` in a uniform field `B` in the plane, gauge
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions). `H̄` is the closure of the Landau-gauge
Hamiltonian on `𝓢(ℝ²)`; `H_α = G H̄ G⁻¹` with the gauge unitary `G = e^{−iκxy}`, `κ = αeB/ħ`
(round 12); `L_α` is the α-gauge differential operator on the Schwartz classes, essentially
self-adjoint with closure `H_α` (round 13). Proved here (`m, e, B > 0`, every gauge `α`):

1. `landauGaugeHamiltonian_compactSupport_core`: the `L²` classes of smooth compactly supported
   functions form a submodule `S ≤ dom L_α`; the restriction `L_α|_S` (the differential operator on
   `C_c^∞(ℝ²)`) has closure `H_α`, is essentially self-adjoint, and `S` is a core of `H_α`.
   For `α = 0` this is round 11's `landauSchwartzHamiltonian_compactSupport_core`;
2. `landauGaugeHamiltonian_weakEigenfunction_compactSupport`: if `ψ ∈ L²(ℝ²)` satisfies
   `∫ ψ̄ · H_α φ = E ∫ ψ̄ φ` for every smooth compactly supported `φ` (`H_α φ` the pointwise
   differential expression), then `ψ ∈ dom H_α`, `H_α ψ = E ψ`, and for `ψ ≠ 0`, `E` is a Landau
   level `ħω_c(n + 1/2)` and `ψ` lies in the closed span of `{G Ψ_{n,j}}_j` for every planar basis.

**Proof sketch.** With the Schwartz automorphism `S_α` of round 12, `H_α` acts on `𝓢` as the
continuous linear map `T_α = S_α ∘ H_0 ∘ S_α⁻¹ : 𝓢 → 𝓢`, so `φ ↦ ([φ], [T_α φ])` is continuous
from `𝓢` into `L² × L²`. Compactly supported Schwartz functions are dense in `𝓢` (Mathlib
`SchwartzMap.dense_hasCompactSupport`, proved by the cutoffs `χ(·/R) φ`). (1) The graph of `L_α`
lies in the closure of the graph of `L_α|_S`; with round 13 (`closure L_α = H_α`, essentially
self-adjoint) this gives the closure, the core and essential self-adjointness. (2) Both sides of
the weak equation are continuous in `φ ∈ 𝓢` (inner products with `ψ` in `L²`), so the equation
on `C_c^∞` extends to all of `𝓢`, and round 16's `landauGaugeHamiltonian_weakEigenfunction`
applies.

**Assumptions.** All explicit: `m, e, B > 0` (needed for `H_α`, round 13); in (2) the gauge clause
for `G`, the domain/action clauses for `H`, the weak equation as Bochner integrals for every
smooth compactly supported `φ`, `ψ ∈ L²(ℝ²)`.

**Not covered.** Weak eigenfunctions in `L²_loc`/`𝒟'(ℝ²)` (local elliptic regularity); the direct
graph-norm cutoff estimate `‖H_α(φ − χ_R φ)‖ → 0` is not written out here (it is subsumed by
Mathlib's Schwartz-topology density and the continuity of `T_α`).

Catalogue: toward QA-19 (proposed numbering after QA-19.84 in the round-17 report).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants Filter Topology
open QuantumMechanics.OneDimension
open scoped InnerProductSpace LinearPMap ContDiff

namespace Coelestis.AdvancedQuantum

/-- **`C_c^∞(ℝ²)` is a core of the α-gauge Landau Hamiltonian.** For every gauge `α` and
`m, e, B > 0`, with `G` the gauge unitary, `H = G H̄ G⁻¹` (domain/action clauses) and `L_α` the
α-gauge differential operator on the Schwartz classes (domain/action clauses), the `L²` classes
of smooth compactly supported functions form a submodule `S ≤ dom L_α` such that
`closure (L_α|_S) = H`, `L_α|_S` is essentially self-adjoint and `S` is a core of `H`. -/
theorem landauGaugeHamiltonian_compactSupport_core (α m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) :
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
          ∃ S : Submodule ℂ (Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
            (∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), f ∈ S ↔ ∃ g : ℝ × ℝ → ℂ,
              HasCompactSupport g ∧ ContDiff ℝ ∞ g ∧ (f : ℝ × ℝ → ℂ) =ᵐ[volume] g) ∧
            S ≤ Lα.domain ∧ (Lα.domRestrict S).closure = H ∧
            (Lα.domRestrict S).IsEssentiallySelfAdjoint ∧ H.HasCore S := by
  sorry

/-- **Weak eigenfunctions tested on `C_c^∞` are eigenfunctions.** For every gauge `α` and
`m, e, B > 0`, let `G` act a.e. as the gauge phase `e^{−iκxy}` (`κ = αeB/ħ`) and `H` have domain
`G(dom H̄)` and act as `G H̄ G⁻¹`. If `ψ ∈ L²(ℝ²)` satisfies `∫ ψ̄ · H_α φ = E ∫ ψ̄ φ` for every
smooth compactly supported `φ` (`H_α φ` the pointwise differential expression), then `ψ ∈ dom H`
and `H ψ = E ψ`; if `ψ ≠ 0`, `E` is a Landau level `ħω_c(n + 1/2)` and, for every planar Landau
basis `Ψ`, `ψ` lies in the closed span of `{G Ψ_{n,j}}_j`. -/
theorem landauGaugeHamiltonian_weakEigenfunction_compactSupport (α m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p)
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (ψ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (E : ℂ)
    (hW : ∀ φ : ℝ × ℝ → ℂ, HasCompactSupport φ → ContDiff ℝ ∞ φ →
      ∫ p, starRingEnd ℂ (ψ p) * magneticHamiltonian α m e B (fun x y => φ (x, y)) p.1 p.2 =
        E * ∫ p, starRingEnd ℂ (ψ p) * φ p) :
    ∃ hψ : ψ ∈ H.domain, H ⟨ψ, hψ⟩ = E • ψ ∧
      (ψ ≠ 0 → ∃ n : ℕ, E = landauLevel m e B n ∧ ∀ Q' : HarmonicOscillator,
        ψ ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure) := by
  sorry

end Coelestis.AdvancedQuantum
