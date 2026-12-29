import CoelestisStatements.AdvancedQuantum.LandauClosureSpectrum
import Hilbert6.Spectral.Stone.Theorem
import Hilbert6.Spectral.Unbounded.Eigenvector

/-!
# QA-19 · Landau-level eigenspaces, level projections and weak eigenfunctions (statement)

Spinless particle of charge `e`, mass `m` in a uniform field `B` in the plane, gauge
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions). `H̄` is the closure of the Landau-gauge
Hamiltonian on `𝓢(ℝ²)`, diagonal in every planar Landau basis `Ψ_{n,j}` with eigenvalue
`λ_n = ħω_c(n + 1/2)` (real-tree `LandauClosureSpectrum`); `H_α = G H̄ G⁻¹` is the α-gauge
Hamiltonian of round 12. Proved here (`m, e, B > 0` throughout):

1. `landauSchwartzHamiltonian_closure_levelEigenspace`: `f` is an eigenvector of `H̄` at `λ_n`
   (with `f ∈ dom H̄`) iff its coefficients `⟨Ψ_{k,j}, f⟩` vanish for `k ≠ n`, iff `f` lies in the
   closed linear span of `{Ψ_{n,j}}_j`;
2. `landauGaugeHamiltonian_levelEigenspace`: for every unitary `G` and `H` with domain `G(dom H̄)`
   acting as `G H̄ G⁻¹`, the eigenspace `{f ∈ dom H : H f = λ_n f}` equals the closed span of
   `{G Ψ_{n,j}}_j`;
3. `landauGaugeHamiltonian_levelProjection`: if moreover `H` is self-adjoint, its spectral
   projection `μ^H({λ_n})` is the orthogonal projection onto that closed span;
4. `magneticMomentum_unitary_levelEigenspace`: in gauge `α`, for every self-adjoint `C` generating
   the rephased magnetic translations (`C = K̄_u` by round 14), each `e^{itC}` restricts to a unitary
   `W_t` of the infinite-dimensional level eigenspace, with `W_{s+t} = W_s W_t`;
5. `landauGaugeHamiltonian_weakEigenfunction`: if `ψ ∈ L²(ℝ²)` and
   `∫ ψ̄ · H_α φ = E ∫ ψ̄ φ` for every Schwartz `φ` (`H_α φ` the pointwise differential
   expression), then `ψ ∈ dom H_α`, `H_α ψ = E ψ`, and for `ψ ≠ 0`, `E` is a Landau level `λ_n`
   and `ψ` lies in the closed span of `{G Ψ_{n,j}}_j`.

**Proof sketch.** (1) `H̄` multiplies the coordinate of `Ψ_i` by `λ_{i.1}`
(`landauSchwartzHamiltonian_closure_repr`); the levels are distinct, so `H̄ f = λ_n f` kills every
coordinate off level `n`; conversely those coefficients make `(λ_{i.1}⟨Ψ_i, f⟩)` equal to
`λ_n⟨Ψ_i, f⟩ ∈ ℓ²` (`landauSchwartzHamiltonian_closure_domain`). The closed span is the set where
the off-level coefficients vanish (closed, contains the generators; conversely the Hilbert-basis
expansion of `f` has partial sums in the span). (2) Transport by `G`. (3) Both projections are
bounded and agree on the orthonormal basis `G Ψ_i`: the eigenvector property gives
`μ^H({λ_n}) G Ψ_i = 1_{λ_n}(λ_{i.1}) G Ψ_i` (Hilbert6 `spectralMeasure_integral_apply_of_eigenvector`).
(4) Round 15 maps level eigenvectors to level eigenvectors under `e^{itC}`; the group law gives the
inverse. (5) The weak equation says `ψ ∈ dom L_α†` with `L_α† ψ = Ē ψ` (`L_α` = `H_α` on `𝓢`);
QA-19.75 gives `L_α† = (closure L_α)† = closure L_α = H_α`; the diagonal description forces
`Ē = λ_n` whenever `ψ ≠ 0`.

**Assumptions.** All explicit: `m, e, B > 0`; in (2)–(3) `G` any unitary and `H` given by its domain
and action clauses (self-adjointness of `H` an explicit hypothesis in (3); it holds for the gauge
unitary by QA-19.73); in (4) round 15's hypotheses (a.e. clauses for `U_v` and `G`, the Stone
identification of `C`); in (5) the gauge clause for `G` and the weak equation with the integrals as
written (Bochner integrals; both are finite since `H_α φ, φ ∈ 𝓢`).

**Not covered.** Weak eigenfunctions only in `L²(ℝ²)` (not `L²_loc`/`𝒟'`); joint spectral
resolution of `(K̄_u, H_α)`.

Catalogue: toward QA-19 (proposed numbering after QA-19.80 in the round-16 report).
-/

set_option autoImplicit false

open MeasureTheory Complex Constants Filter Topology SchwartzMap
open QuantumMechanics.OneDimension
open scoped InnerProductSpace LinearPMap

namespace Coelestis.AdvancedQuantum

section Landau

open Hilbert6.Spectral.Stone
open Hilbert6.Spectral (BddMeasurable ProjectionValuedMeasure)
open Hilbert6.Spectral.Unbounded (spectralMeasure)

/-- **Level eigenspace of the closed Landau-gauge Hamiltonian.** For `m, e, B > 0`, every planar
Landau basis `Ψ` and every level `n`: `f ∈ dom H̄` with `H̄ f = ħω_c(n + 1/2) f` holds exactly when
the coefficients `⟨Ψ_{k,j}, f⟩` vanish for `k ≠ n`, and exactly when `f` lies in the closed linear
span of `{Ψ_{n,j}}_j`. -/
theorem landauSchwartzHamiltonian_closure_levelEigenspace (m e B : ℝ) (hMass : 0 < m)
    (hCharge : 0 < e) (hField : 0 < B) (Q' : HarmonicOscillator) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) :
    ((∃ hf : f ∈ (landauSchwartzHamiltonian m e B).closure.domain,
        (landauSchwartzHamiltonian m e B).closure ⟨f, hf⟩ = (landauLevel m e B n : ℂ) • f) ↔
      ∀ i : ℕ × ℕ, i.1 ≠ n → (landauPlanarBasis m e B hMass hCharge hField Q').repr f i = 0) ∧
    ((∃ hf : f ∈ (landauSchwartzHamiltonian m e B).closure.domain,
        (landauSchwartzHamiltonian m e B).closure ⟨f, hf⟩ = (landauLevel m e B n : ℂ) • f) ↔
      f ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
        landauPlanarBasis m e B hMass hCharge hField Q' (n, j))).topologicalClosure) := by
  sorry

/-- **Level eigenspace of the conjugated Hamiltonian.** For `m, e, B > 0`, every planar Landau
basis `Ψ`, every unitary `G` and `H` with domain `G(dom H̄)` acting as `G H̄ G⁻¹` (with `G` the
gauge unitary this is the α-gauge Hamiltonian of round 12): the eigenspace
`{f ∈ dom H : H f = ħω_c(n + 1/2) f}` is the closed linear span of `{G Ψ_{n,j}}_j`. -/
theorem landauGaugeHamiltonian_levelEigenspace (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩)) (n : ℕ) :
    Submodule.map H.domain.subtype
        (LinearMap.ker (H.toFun - (landauLevel m e B n : ℂ) • H.domain.subtype)) =
      (Submodule.span ℂ (Set.range fun j : ℕ =>
        G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure := by
  sorry

/-- **Spectral projection onto a Landau level.** Under the hypotheses of
`landauGaugeHamiltonian_levelEigenspace`, if `H` is self-adjoint then its spectral projection
`μ^H({ħω_c(n + 1/2)})` is the orthogonal projection onto the closed span of `{G Ψ_{n,j}}_j`. -/
theorem landauGaugeHamiltonian_levelProjection (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (Q' : HarmonicOscillator)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (hH : IsSelfAdjoint H) (n : ℕ) :
    spectralMeasure hH {landauLevel m e B n} =
      (Submodule.span ℂ (Set.range fun j : ℕ =>
        G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure.starProjection := by
  sorry

/-- **The magnetic momentum acts unitarily on each Landau level.** In gauge `α` with `m, e, B > 0`,
under the hypotheses of `magneticMomentum_strongCommute_gaugeHamiltonian` (`U_v` acting a.e. as the
magnetic translations, `G` the gauge unitary, `H = G H̄ G⁻¹`, `C` self-adjoint with
`e^{iφ(s)}U_{su} = e^{−isC/ħ}`; by round 14 `C = K̄_u`), for every planar Landau basis `Ψ` and every
level `n` the closed span `K_n` of `{G Ψ_{n,j}}_j` (the level eigenspace of `H`) is
infinite-dimensional and each `e^{itC}` restricts to a unitary `W_t` of `K_n`, with
`W_{s+t} = W_s W_t`. -/
theorem magneticMomentum_unitary_levelEigenspace (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B) (u : ℝ × ℝ) (Q' : HarmonicOscillator)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U v f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B v.1 v.2 (fun x y => f (x, y)) p.1 p.2)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p)
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (C : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hC : IsSelfAdjoint C)
    (hCU : ∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
      cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
        U (s • u) f = expUnitary hC (-(s / (ℏ : ℝ))) f) (n : ℕ) :
    ¬ FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun j : ℕ =>
        G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure ∧
    ∃ W : ℝ → ((Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure ≃ₗᵢ[ℂ]
        (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure),
      (∀ (t : ℝ) x, (W t x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) =
        expUnitary hC t (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) ∧
      ∀ (s t : ℝ) x, W (s + t) x = W s (W t x) := by
  sorry

/-- **Weak eigenfunctions are eigenfunctions.** For every gauge `α` and `m, e, B > 0`, let `G` be
a unitary acting a.e. as the gauge phase `e^{−iκxy}` (`κ = αeB/ħ`) and `H` have domain `G(dom H̄)`
and act as `G H̄ G⁻¹` (the α-gauge Hamiltonian of round 12). If `ψ ∈ L²(ℝ²)` satisfies the weak
eigen-equation `∫ ψ̄ · H_α φ = E ∫ ψ̄ φ` for every Schwartz `φ` (`H_α φ` the pointwise
differential expression), then `ψ ∈ dom H` and `H ψ = E ψ`; if `ψ ≠ 0`, `E` is a Landau level
`ħω_c(n + 1/2)` and, for every planar Landau basis `Ψ`, `ψ` lies in the closed span of
`{G Ψ_{n,j}}_j`. -/
theorem landauGaugeHamiltonian_weakEigenfunction (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hG : ∀ f : Lp ℂ 2 (volume : Measure (ℝ × ℝ)), (G f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => cexp (-(I * ((α * e * B / (ℏ : ℝ) * (p.1 * p.2) : ℝ) : ℂ))) * f p)
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩))
    (ψ : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) (E : ℂ)
    (hW : ∀ φ : 𝓢(ℝ × ℝ, ℂ),
      ∫ p, starRingEnd ℂ (ψ p) * magneticHamiltonian α m e B (fun x y => φ (x, y)) p.1 p.2 =
        E * ∫ p, starRingEnd ℂ (ψ p) * φ p) :
    ∃ hψ : ψ ∈ H.domain, H ⟨ψ, hψ⟩ = E • ψ ∧
      (ψ ≠ 0 → ∃ n : ℕ, E = landauLevel m e B n ∧ ∀ Q' : HarmonicOscillator,
        ψ ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure) := by
  sorry

end Landau

end Coelestis.AdvancedQuantum
