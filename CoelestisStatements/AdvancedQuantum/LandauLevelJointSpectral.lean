import CoelestisStatements.AdvancedQuantum.LandauClosureSpectrum
import Hilbert6.Spectral.Stone.Theorem
import Hilbert6.Spectral.Unbounded.Eigenvector

/-!
# QA-19 · Joint spectral data of the pseudo-momentum and the α-gauge Landau Hamiltonian (statement)

Spinless particle of charge `e`, mass `m` in a uniform field `B` in the plane, gauge
`A_α = (−α B y, (1 − α) B x)` (QA-37 conventions). `H_α = G H̄ G⁻¹` is the α-gauge Hamiltonian of
round 12 (`G` the gauge unitary, `H̄` the closure of the Landau-gauge Schwartz-core Hamiltonian),
`K_n` the closed span of `{G Ψ_{n,j}}_j`, which is the eigenspace of `H_α` at the Landau level
`λ_n = ħω_c(n + 1/2)` (round 16), and `C` a self-adjoint operator with `e^{iφ(s)} U_{su} = e^{−isC/ħ}`
(by round 14 `C` is the closed pseudo-momentum `K̄_u`). Proved here:

1. `reducing_of_expUnitary_invariant` (any complex Hilbert space): if a closed subspace `K` is
   invariant under every `e^{itC}` (`C` self-adjoint), then `K` reduces `C`: the orthogonal
   projection `P` onto `K` maps `dom C` into itself with `C P = P C` there; and the part of `C` in
   `K` (domain `K ∩ dom C`, action `C`) is a self-adjoint operator `C_K` on the Hilbert space `K`
   whose unitary group is the restriction of `e^{itC}`.
2. `magneticMomentum_levelReduction`: for every gauge `α`, `m, e, B > 0`, direction `u` and level
   `n`, under round 15/16's hypotheses: the level projection reduces `C`; the part `C_n` of `C` in
   `K_n` is self-adjoint on `K_n` with `e^{itC_n} = e^{itC}|_{K_n}`; and, if `H_α` is self-adjoint,
   the spectral projection `μ^{H_α}({λ_n})` (equal to the projection onto `K_n`) commutes with every
   spectral projection `μ^C(F)`, each of which maps `K_n` into itself.

**Assumptions.** All explicit: in (1) only `C` self-adjoint and `K` complete (closed) and
`e^{itC}`-invariant; in (2) `m, e, B > 0`, the a.e. clauses for the translations `U_v` and the gauge
unitary `G`, the domain/action clauses for `H`, the Stone identification of `C`; self-adjointness
of `H` is a hypothesis of the spectral clause only (it holds for the gauge unitary by QA-19.73).

**Proof sketch.** (1) `e^{itC}` is unitary and `e^{itC}* = e^{−itC}` keeps `K` invariant, so it
also keeps `K^⊥` invariant and commutes with `P`; difference quotients give `P dom C ⊆ dom C`,
`CP = PC` (as round 15 did for `1 − 2P`). The restricted group `W_t = e^{itC}|_K` is a strongly
continuous one-parameter unitary group of `K`; by Stone's theorem (Hilbert6 `stone`) its generator
`C_K` is self-adjoint with `W_t = e^{itC_K}`. The generator quotients of `W` are those of `e^{itC}`
read in `K` (`tendsto_subtype_rng`; `K` closed keeps the limit in `K`), and the generator of
`e^{itC}` is `C` (`generator_expUnitary`), so `dom C_K = K ∩ dom C` and `C_K = C` there.
(2) Invariance of `K_n` is round 16 (`magneticMomentum_unitary_levelEigenspace`); then (1). The
spectral clause is round 15's commutation of spectral projections with round 16's
`μ^{H}({λ_n}) = P_{K_n}`.

**Not covered.** The spectral measure of `C_n` is not identified with the restriction of `μ^C`
(Hilbert6 has no uniqueness theorem for spectral measures); the joint spectrum of `(K̄_u, H_α)` is
not computed.

Catalogue: toward QA-19 (proposed numbering after QA-19.86 in the round-18 report).
-/

set_option autoImplicit false

open MeasureTheory Complex Constants Filter Topology SchwartzMap
open QuantumMechanics.OneDimension
open scoped InnerProductSpace LinearPMap

namespace Coelestis.AdvancedQuantum

section General

open Hilbert6.Spectral.Stone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **An `e^{itC}`-invariant closed subspace reduces `C`.** Let `C` be self-adjoint on a complex
Hilbert space and `K` a complete (closed) subspace with `e^{itC} K ⊆ K` for every `t`. Then the
orthogonal projection `P` onto `K` maps `dom C` into itself with `C P x = P C x`, and the part of
`C` in `K` — domain `{x ∈ K : x ∈ dom C}`, action `x ↦ C x` — is a self-adjoint operator `C_K` on
the Hilbert space `K` whose unitary group `e^{itC_K}` is the restriction of `e^{itC}`. -/
theorem reducing_of_expUnitary_invariant {C : H →ₗ.[ℂ] H} (hC : IsSelfAdjoint C)
    (K : Submodule ℂ H) [CompleteSpace K]
    (hK : ∀ (t : ℝ) x, x ∈ K → expUnitary hC t x ∈ K) :
    (∀ x (hx : x ∈ C.domain), ∃ h : K.starProjection x ∈ C.domain,
      C ⟨K.starProjection x, h⟩ = K.starProjection (C ⟨x, hx⟩)) ∧
    ∃ (CK : K →ₗ.[ℂ] K) (hCK : IsSelfAdjoint CK),
      (∀ x : K, x ∈ CK.domain ↔ (x : H) ∈ C.domain) ∧
      (∀ (x : K) (hx : x ∈ CK.domain) (hx' : (x : H) ∈ C.domain),
        ((CK ⟨x, hx⟩ : K) : H) = C ⟨x, hx'⟩) ∧
      ∀ (t : ℝ) (x : K), ((expUnitary hCK t x : K) : H) = expUnitary hC t (x : H) := by
  sorry

end General

section Landau

open Hilbert6.Spectral.Stone
open Hilbert6.Spectral.Unbounded (spectralMeasure)

/-- **Joint spectral data of `K̄_u` and `H_α` on a Landau level.** For every gauge `α`,
`m, e, B > 0`, direction `u`, planar Landau basis `Ψ` and level `n`, under the hypotheses of
`magneticMomentum_strongCommute_gaugeHamiltonian` (`U_v` acting a.e. as the magnetic translations,
`G` the gauge unitary, `H = G H̄ G⁻¹`, `C` self-adjoint with `e^{iφ(s)}U_{su} = e^{−isC/ħ}`; by
round 14 `C = K̄_u`), let `K_n` be the closed span of `{G Ψ_{n,j}}_j` (the level-`n` eigenspace of
`H`). Then
* the projection `P_n` onto `K_n` maps `dom C` into itself and `C P_n = P_n C` there;
* the part `C_n` of `C` in `K_n` (domain `K_n ∩ dom C`, action `C`) is self-adjoint on `K_n` and
  `e^{itC_n} = e^{itC}` on `K_n`;
* if `H` is self-adjoint, `μ^H({ħω_c(n + 1/2)}) = P_n`, it commutes with every spectral projection
  `μ^C(F)`, and each `μ^C(F)` maps `K_n` into itself. -/
theorem magneticMomentum_levelReduction (α m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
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
    (∀ f (hf : f ∈ C.domain), ∃ h : (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure.starProjection
          f ∈ C.domain,
      C ⟨_, h⟩ = (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure.starProjection
          (C ⟨f, hf⟩)) ∧
    (∃ (Cn : (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure →ₗ.[ℂ]
        (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure)
        (hCn : IsSelfAdjoint Cn),
      (∀ x, x ∈ Cn.domain ↔ (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∈ C.domain) ∧
      (∀ x (hx : x ∈ Cn.domain) (hx' : (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) ∈ C.domain),
        ((Cn ⟨x, hx⟩ : _) : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) = C ⟨x, hx'⟩) ∧
      ∀ (t : ℝ) x, ((expUnitary hCn t x : _) : Lp ℂ 2 (volume : Measure (ℝ × ℝ))) =
        expUnitary hC t (x : Lp ℂ 2 (volume : Measure (ℝ × ℝ)))) ∧
    ∀ hH : IsSelfAdjoint H,
      spectralMeasure hH {landauLevel m e B n} = (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure.starProjection ∧
      (∀ (F : Set ℝ) f, spectralMeasure hC F (spectralMeasure hH {landauLevel m e B n} f) =
        spectralMeasure hH {landauLevel m e B n} (spectralMeasure hC F f)) ∧
      ∀ (F : Set ℝ) f, f ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure →
        spectralMeasure hC F f ∈ (Submodule.span ℂ (Set.range fun j : ℕ =>
          G (landauPlanarBasis m e B hMass hCharge hField Q' (n, j)))).topologicalClosure := by
  sorry

end Landau

end Coelestis.AdvancedQuantum
