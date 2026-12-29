import CoelestisStatements.AdvancedQuantum.LandauClosureSpectrum
import Hilbert6.Spectral.Stone.Theorem

/-!
# QA-19 · Invariant cores of Stone generators; the magnetic momentum (statement)

**Theory.** (1) For a strongly continuous one-parameter unitary group `U` with generator `A`
(`U t = e^{itA}`) and a dense subspace `D ⊆ dom A` invariant under every `U t`: `A` is self-adjoint,
`closure (A|_D) = A`, and `A|_D` is essentially self-adjoint. (2) The magnetic momentum
`K_u = u₁(−iħ∂ₓ − (1 − α)eBy) + u₂(−iħ∂_y + αeBx)` commutes pointwise with the kinetic momenta
`Πₓ`, `Π_y` (QA-37, gauge `A = (−α B y, (1 − α) B x)`) on `C²` wave functions and with
`H_α = (Πₓ² + Π_y²)/(2m)` on smooth ones. (3) For any family of unitaries acting a.e. as the
magnetic translations, `K_u` on the Schwartz classes is essentially self-adjoint and
`e^{iφ(s)} U_{su} = e^{−isK̄_u/ħ}`, `φ(s) = (eB/ħ)(2α − 1)u₁u₂ s²/2`, with `K̄_u` unique.

**Setting.** Complex Hilbert spaces; Hilbert6's `generator`, `expUnitary` (`e^{itA}`),
`IsOneParameterUnitaryGroup`, `IsStronglyContinuous`; Physlib's `IsEssentiallySelfAdjoint`
(closure self-adjoint); QA-37/QA-46 pointwise operators; Lebesgue measure on `ℝ × ℝ`.

**Assumptions.** All explicit: group law, strong continuity, density, `D ⊆ dom A`, invariance in (1);
`C²`/smoothness in (2); none on `α, e, B` in (2)–(3).

**Not covered.** Strong commutation of `K̄_u` with the closed Hamiltonian; weak eigenfunctions;
the spectral measure.

Catalogue: toward QA-19 (proposed numbering after QA-19.76).
-/

set_option autoImplicit false

open MeasureTheory Complex SchwartzMap Constants Filter Topology
open scoped InnerProductSpace ContDiff LinearPMap

namespace Coelestis.AdvancedQuantum

/-- Magnetic (pseudo-)momentum `K_u = u₁(−iħ∂ₓ − (1 − α)eBy) + u₂(−iħ∂_y + αeBx)` along the
direction `u`, in the gauge `A = (−α B y, (1 − α) B x)` of QA-37, acting pointwise. -/
noncomputable def magneticMomentum (α e B : ℝ) (u : ℝ × ℝ) (ψ : ℝ → ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun x y => (u.1 : ℂ) * (-(I * (ℏ : ℝ)) * partialX ψ x y - (((1 - α) * e * B * y : ℝ) : ℂ) * ψ x y) +
    (u.2 : ℂ) * (-(I * (ℏ : ℝ)) * partialY ψ x y + ((α * e * B * x : ℝ) : ℂ) * ψ x y)

section Core

open Hilbert6.Spectral.Stone Hilbert6.Spectral.Unbounded

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Invariant-core theorem.** Let `U` be a strongly continuous one-parameter unitary group with
generator `A` (`U t = e^{itA}`), and `D` a dense subspace contained in `dom A` and invariant under
every `U t`. Then `A` is self-adjoint, `D` is a core for `A` (`closure (A|_D) = A`) and `A|_D` is
essentially self-adjoint. -/
theorem stone_invariant_core {U : ℝ → (H ≃ₗᵢ[ℂ] H)} (hU : IsOneParameterUnitaryGroup U)
    (hc : IsStronglyContinuous U) (D : Submodule ℂ H) (hD : Dense (D : Set H))
    (hDA : D ≤ (generator U).domain) (hInv : ∀ (t : ℝ), ∀ φ ∈ D, U t φ ∈ D) :
    IsSelfAdjoint (generator U) ∧ ((generator U).domRestrict D).closure = generator U ∧
      ((generator U).domRestrict D).IsEssentiallySelfAdjoint := by
  sorry

end Core

section Commute

variable {ψ : ℝ → ℝ → ℂ}

/-- **`K_u` commutes with `Πₓ`.** For every gauge, direction `u` and `C²` wave function,
`K_u(Πₓψ) = Πₓ(K_uψ)` pointwise. -/
theorem magneticMomentum_commute_kineticX (α e B : ℝ) (u : ℝ × ℝ)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    magneticMomentum α e B u (kineticX α e B ψ) x y =
      kineticX α e B (magneticMomentum α e B u ψ) x y := by
  sorry

/-- **`K_u` commutes with `Π_y`.** For every gauge, direction `u` and `C²` wave function,
`K_u(Π_yψ) = Π_y(K_uψ)` pointwise. -/
theorem magneticMomentum_commute_kineticY (α e B : ℝ) (u : ℝ × ℝ)
    (hψ : ContDiff ℝ 2 (Function.uncurry ψ)) (x y : ℝ) :
    magneticMomentum α e B u (kineticY α e B ψ) x y =
      kineticY α e B (magneticMomentum α e B u ψ) x y := by
  sorry

/-- **`K_u` commutes with the magnetic Hamiltonian.** For every gauge, mass, direction `u` and
smooth wave function (in particular every Schwartz function), `K_u(H_αψ) = H_α(K_uψ)`. -/
theorem magneticMomentum_commute_hamiltonian (α m e B : ℝ) (u : ℝ × ℝ)
    (hψ : ContDiff ℝ ∞ (Function.uncurry ψ)) :
    magneticMomentum α e B u (magneticHamiltonian α m e B ψ) =
      magneticHamiltonian α m e B (magneticMomentum α e B u ψ) := by
  sorry

end Commute

section Generator

open Hilbert6.Spectral.Stone

/-- **The magnetic momentum generates the magnetic translations.** For every gauge `α`, all `e, B`,
every direction `u` and every family `U_v` of unitaries of `L²(ℝ²)` acting a.e. as the magnetic
translations `T_v`, there is an operator `K` with domain exactly the Schwartz classes, acting on
`f ∈ 𝓢` as the magnetic momentum `K_u f` (again a Schwartz function), which is essentially
self-adjoint, and whose closure `K̄` gives the rephased translations
`e^{iφ(s)} U_{su} = e^{−isK̄/ħ}` (`expUnitary hK (−s/ħ)`, Hilbert6's `e^{itK̄}` at `t = −s/ħ`),
`φ(s) = (eB/ħ)(2α − 1)u₁u₂ s²/2`. `K̄` is the only self-adjoint operator with this property. -/
theorem magneticTranslation_L2_stoneCore (α e B : ℝ) (u : ℝ × ℝ)
    (U : ℝ × ℝ → (Lp ℂ 2 (volume : Measure (ℝ × ℝ)) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ))))
    (hU : ∀ (v : ℝ × ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))), (U v f : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun p => magneticTranslation α e B v.1 v.2 (fun x y => f (x, y)) p.1 p.2) :
    ∃ K : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f, f ∈ K.domain ↔ ∃ s : 𝓢(ℝ × ℝ, ℂ), schwartzL2 s = f) ∧
      (∀ (s : 𝓢(ℝ × ℝ, ℂ)) (hs : schwartzL2 s ∈ K.domain), ∃ k : 𝓢(ℝ × ℝ, ℂ),
        (∀ p : ℝ × ℝ, k p = magneticMomentum α e B u (fun x y => s (x, y)) p.1 p.2) ∧
        K ⟨schwartzL2 s, hs⟩ = schwartzL2 k) ∧
      K.IsEssentiallySelfAdjoint ∧
      ∃ hK : IsSelfAdjoint K.closure,
        (∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
          cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
            U (s • u) f = expUnitary hK (-(s / (ℏ : ℝ))) f) ∧
        ∀ (C : Lp ℂ 2 (volume : Measure (ℝ × ℝ)) →ₗ.[ℂ] Lp ℂ 2 (volume : Measure (ℝ × ℝ)))
          (hC : IsSelfAdjoint C), (∀ (s : ℝ) (f : Lp ℂ 2 (volume : Measure (ℝ × ℝ))),
            cexp (I * ((e * B / (ℏ : ℝ) * (2 * α - 1) * u.1 * u.2 * s ^ 2 / 2 : ℝ) : ℂ)) •
              U (s • u) f = expUnitary hC (-(s / (ℏ : ℝ))) f) → C = K.closure := by
  sorry

end Generator

end Coelestis.AdvancedQuantum
