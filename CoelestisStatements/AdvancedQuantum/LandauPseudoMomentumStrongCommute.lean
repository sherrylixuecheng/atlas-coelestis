import CoelestisStatements.AdvancedQuantum.LandauClosureSpectrum
import Hilbert6.Spectral.Stone.Theorem
import Hilbert6.Spectral.Unbounded.UnitaryConjugation

/-!
# QA-19 · Strong commutation of the magnetic momentum with the Landau Hamiltonian; infinite degeneracy (statement)

**Theory.** (1) A unitary mapping the domain of a self-adjoint `A` onto itself and commuting with
`A` commutes with every bounded Borel function of `A`. (2) If every `e^{itC}` (`C` self-adjoint)
does so, the unitary groups of `A` and `C` commute and so do all their spectral projections
(strong commutation). (3) For the α-gauge Landau Hamiltonian `H_α = G H̄ G⁻¹` and any self-adjoint
`C` generating the rephased magnetic translations (`C = K̄_u` by round 14), `e^{itC}` preserves
`dom H_α`, commutes with `H_α`, preserves its eigenspaces and, `H_α` being self-adjoint, commutes
strongly with it. (4) For `m, e, B > 0` each Landau level `ħω_c(n + 1/2)` of `G H̄ G⁻¹` (any unitary
`G`) has an orthonormal sequence of eigenvectors; its eigenspace is infinite-dimensional.

**Setting.** Complex Hilbert spaces; Hilbert6's `expUnitary`, `Unbounded.spectralMeasure`,
`BddMeasurable`; Physlib/Mathlib `LinearPMap`; QA-37/QA-46 pointwise operators; Lebesgue measure on
`ℝ × ℝ`.

**Assumptions.** All explicit: self-adjointness of `A`, `C` in (1)–(2) (quantified in the
conclusion for `H_α` in (3)); in (3) the round-12 domain/action clauses for `H_α` and the round-14
identification of the rephased translations, no sign conditions; in (4) `m, e, B > 0`.

**Not covered.** Joint spectral resolution beyond commuting projections; weak eigenfunctions in
`𝒟'(ℝ²)`.

Catalogue: toward QA-19 (proposed numbering after QA-19.78).
-/

set_option autoImplicit false

open MeasureTheory Complex Constants Filter Topology
open scoped InnerProductSpace LinearPMap

namespace Coelestis.AdvancedQuantum

section General

open Hilbert6.Spectral.Stone
open Hilbert6.Spectral (BddMeasurable ProjectionValuedMeasure)
open Hilbert6.Spectral.Unbounded (spectralMeasure functionalCalculus UnitaryCommutes
  functionalCalculus_of_bddMeasurable functionalCalculus_unitaryConj_of_bounded)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Unitaries commuting with `A` commute with its bounded functional calculus.** If the
unitary `V` maps `dom A` onto itself and commutes with the self-adjoint `A` there, then
`V f(A) = f(A) V` for every bounded Borel `f` (`f(A)` the spectral integral). -/
theorem unitary_commute_bddFunctionalCalculus {A : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (V : H ≃ₗᵢ[ℂ] H) (hDom : ∀ x, V x ∈ A.domain ↔ x ∈ A.domain)
    (hAct : ∀ x (hx : x ∈ A.domain) (h : V x ∈ A.domain), A ⟨V x, h⟩ = V (A ⟨x, hx⟩))
    {f : ℝ → ℂ} (hf : f ∈ BddMeasurable ℝ) (ψ : H) :
    V ((spectralMeasure hA).integral f ψ) = (spectralMeasure hA).integral f (V ψ) := by
  sorry

/-- **Strong commutation from commuting unitary groups.** Let `A`, `C` be self-adjoint and let
every `e^{itC}` map `dom A` onto itself and commute with `A` there. Then `e^{itC}` commutes with
every bounded Borel function of `A`, the unitary groups commute, `e^{itC} e^{isA} = e^{isA} e^{itC}`,
and every spectral projection of `A` commutes with every spectral projection of `C`. -/
theorem strongCommute_of_expUnitary_commute {A C : H →ₗ.[ℂ] H} (hA : IsSelfAdjoint A)
    (hC : IsSelfAdjoint C)
    (hDom : ∀ (t : ℝ) x, expUnitary hC t x ∈ A.domain ↔ x ∈ A.domain)
    (hAct : ∀ (t : ℝ) x (hx : x ∈ A.domain) (h : expUnitary hC t x ∈ A.domain),
      A ⟨expUnitary hC t x, h⟩ = expUnitary hC t (A ⟨x, hx⟩)) :
    (∀ f : ℝ → ℂ, f ∈ BddMeasurable ℝ → ∀ (t : ℝ) x,
      expUnitary hC t ((spectralMeasure hA).integral f x) =
        (spectralMeasure hA).integral f (expUnitary hC t x)) ∧
    (∀ (s t : ℝ) x, expUnitary hC t (expUnitary hA s x) = expUnitary hA s (expUnitary hC t x)) ∧
    ∀ (E F : Set ℝ) x, spectralMeasure hC F (spectralMeasure hA E x) =
      spectralMeasure hA E (spectralMeasure hC F x) := by
  sorry

end General

section Landau

open Hilbert6.Spectral.Stone
open Hilbert6.Spectral (BddMeasurable ProjectionValuedMeasure)
open Hilbert6.Spectral.Unbounded (spectralMeasure)

/-- **Strong commutation of the magnetic momentum with the α-gauge Hamiltonian.** For every
gauge `α`, all `m, e, B` and every direction `u`: let `U_v` be unitaries acting a.e. as the
magnetic translations `T_v`, let `H` have domain `G(dom H̄)` and act as `G H̄ G⁻¹` (`G` the gauge
unitary `e^{−iκxy}`, `κ = αeB/ħ`; `H̄` the closure of the Schwartz-core Landau-gauge Hamiltonian),
and let `C` be self-adjoint with `e^{iφ(s)} U_{su} = e^{−isC/ħ}`, `φ(s) = (eB/ħ)(2α − 1)u₁u₂s²/2`
(by round 14, `C = K̄_u`). Then every `e^{itC}` maps `dom H` onto itself, commutes with `H`, and
maps each eigenspace of `H` into itself; if `H` is self-adjoint, `e^{itC}` commutes with every
bounded Borel function of `H`, `e^{itC} e^{isH} = e^{isH} e^{itC}`, and the spectral projections of
`C` and `H` commute. -/
theorem magneticMomentum_strongCommute_gaugeHamiltonian (α m e B : ℝ) (u : ℝ × ℝ)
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
        U (s • u) f = expUnitary hC (-(s / (ℏ : ℝ))) f) :
    (∀ (t : ℝ) f, expUnitary hC t f ∈ H.domain ↔ f ∈ H.domain) ∧
    (∀ (t : ℝ) f (hf : f ∈ H.domain) (h : expUnitary hC t f ∈ H.domain),
      H ⟨expUnitary hC t f, h⟩ = expUnitary hC t (H ⟨f, hf⟩)) ∧
    (∀ (lam : ℂ) (t : ℝ) f (hf : f ∈ H.domain), H ⟨f, hf⟩ = lam • f →
      ∃ h : expUnitary hC t f ∈ H.domain, H ⟨expUnitary hC t f, h⟩ = lam • expUnitary hC t f) ∧
    ∀ hH : IsSelfAdjoint H,
      (∀ g : ℝ → ℂ, g ∈ BddMeasurable ℝ → ∀ (t : ℝ) f,
        expUnitary hC t ((spectralMeasure hH).integral g f) =
          (spectralMeasure hH).integral g (expUnitary hC t f)) ∧
      (∀ (s t : ℝ) f, expUnitary hC t (expUnitary hH s f) = expUnitary hH s (expUnitary hC t f)) ∧
      ∀ (E F : Set ℝ) f, spectralMeasure hC F (spectralMeasure hH E f) =
        spectralMeasure hH E (spectralMeasure hC F f) := by
  sorry

/-- **Infinite degeneracy of the planar Landau levels.** For `m, e, B > 0`, every unitary `G` and
`H` with domain `G(dom H̄)` acting as `G H̄ G⁻¹` (`H̄` the closure of the Schwartz-core Landau-gauge
Hamiltonian; with `G` the gauge unitary this is the α-gauge Hamiltonian of round 12), each Landau
level `ħω_c(n + 1/2)` carries an orthonormal sequence of eigenvectors of `H`, and its eigenspace
`{f ∈ dom H : H f = ħω_c(n + 1/2) f}` is infinite-dimensional. -/
theorem landauGaugeHamiltonian_infiniteDegeneracy (m e B : ℝ) (hMass : 0 < m) (hCharge : 0 < e)
    (hField : 0 < B)
    (G : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (H : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
    (hDom : ∀ f, f ∈ H.domain ↔ G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain)
    (hAct : ∀ f (hf : f ∈ H.domain)
        (hf' : G.symm f ∈ (landauSchwartzHamiltonian m e B).closure.domain),
      H ⟨f, hf⟩ = G ((landauSchwartzHamiltonian m e B).closure ⟨G.symm f, hf'⟩)) (n : ℕ) :
    (∃ v : ℕ → Lp ℂ 2 (volume : Measure (ℝ × ℝ)), Orthonormal ℂ v ∧
      ∀ j, ∃ h : v j ∈ H.domain, H ⟨v j, h⟩ = (landauLevel m e B n : ℂ) • v j) ∧
    ¬ FiniteDimensional ℂ (Submodule.map H.domain.subtype
      (LinearMap.ker (H.toFun - (landauLevel m e B n : ℂ) • H.domain.subtype))) := by
  sorry

end Landau

end Coelestis.AdvancedQuantum
