import QM.Schrodinger.Molecular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import CoelestisShared.QuantumFoundations.KatoMassWeightedTerms

/-!
# QM-25 · Infinitesimal kinetic relative bound for Coulomb sums

The imported molecular Kato estimate fixes the relative-bound coefficient
at one half. The underlying Hardy estimate and a variable Young
inequality give every positive coefficient on the kinetic domain, with
explicit residual constant κ²/(4ε). This also supports transferring the
bound under graph-norm comparison, but no alternative kinetic closure is
constructed here.
-/
namespace Coelestis.QuantumFoundations

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger MeasureTheory SchwartzMap SpaceDHilbertSpace LinearPMap
open scoped SchwartzMap

/-- Every positive relative kinetic coefficient is admissible for the
same finite Coulomb potential sum. -/
theorem coulomb_infinitesimal_relative_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (T : ι → CoulombTerm d) (Q : SpaceDQuantumSystem d)
    (hQ : Q.potential = coulombSum T) {ε : ℝ} (hε : 0 < ε)
    (x : (kineticOperator (Q := Q)).domain) :
    ‖Q.potentialOperator ⟨x, Q.kineticOperator_domain_le_potentialOperator_domain_sum T hQ x.2⟩‖ ≤
      ε * ‖kineticOperator (Q := Q) x‖ + Q.sumKappa T ^ 2 / (4 * ε) * ‖(x : Q.HS)‖ := by
  sorry

end Coelestis.QuantumFoundations

-- ==== appended: R-QM15 (Claude Opus 5.5 medium, 2026-12-25) ====
/-! Appended at registration (2026-12-25 round) from the module `CoelestisStatements.QuantumFoundations.KatoMassWeighted`. -/
section

/-!
# QM-15 · Kato's theorem in mass-weighted coordinates (unequal masses, first step)

**Theory.** Kato (1951) proves that the molecular Hamiltonian
`H_m = -Σ_i ℏ²Δ_i/(2 m_i) + Σ_{i,k} c_ik/|x_i - R_k| + Σ_{i<j} c_ij/|x_i - x_j|`
with particles of *different* masses `m_i > 0` is essentially self-adjoint on Schwartz functions,
with closure domain `H²` and bounded below. The imported lean_dft theorem
(`molecularHamiltonian_isEssentiallySelfAdjoint`) has one common mass only.

**This module (the potential side of the dilation route).** In mass-weighted coordinates
`y_iα = √m_i x_iα` the kinetic energy becomes `-(ℏ²/2) Δ_y` with one common (unit) mass, and the
potential becomes `V_m(y) = V(D⁻¹ y)`, where `D = diag(√m_i)`. We prove:

* `massScale_coord`, `molecularPotential_eq_massWeighted`: `V_m(D x) = V(x)`, so `V_m` is the
  physical molecular potential read in mass-weighted coordinates;
* `massWeightedPotential_eq_coulombSum`: `V_m` is a finite sum of lean_dft Coulomb-type terms;
  the nucleus terms have centre `√m_i R_k` and scale `1/m_i`, and the pair terms use the
  orthonormal directions `(e_iα/√m_i - e_jα/√m_j)/√(1/m_i + 1/m_j)` with scale
  `1/m_i + 1/m_j`;
* `massWeightedHamiltonian_isEssentiallySelfAdjoint`, `massWeightedHamiltonian_closure_domain`,
  `massWeightedHamiltonian_bddBelow`: hence, for every physlib system `Q` whose potential is
  `V_m`, the Hamiltonian `-(ℏ²/(2 Q.m)) Δ_y + V_m` is essentially self-adjoint on Schwartz
  functions, its closure has domain `H²(ℝ^{3N})`, and it is bounded below. With `Q.m = 1` this is
  Kato's operator for unequal masses written in mass-weighted coordinates.

**Setting and assumptions.** `N` particles in `ℝ³`, masses `m i > 0`, fixed centres `R k`, any
real couplings; coordinates on `Space (N * 3)` as in lean_dft (`coord`, `pos`, `idx`).

**Not covered (owed).** The unitary dilation `(Uψ)(x) = (Π_i m_i^{3/4}) ψ(D x)` on
`L²(ℝ^{3N})` and the transfer `U⁻¹ (-(ℏ²/2)Δ_y + V_m) U = -Σ_i ℏ²Δ_i/(2m_i) + V` of essential
self-adjointness, the `H²` domain and the lower bound back to physical coordinates. physlib's
`SpaceDQuantumSystem` has a single mass, so the physical-coordinate operator with unequal masses
is not defined there.

The definitions `massScale`, `massPos`, `massWeightedPotential`, `pairScale`, `massNucleusTerm`,
`massPairTerm` and `massWeightedTerms` live in `CoelestisShared.QuantumFoundations.
KatoMassWeightedTerms` (the term definitions embed proofs).

Catalogue: QM-15 extension (proposed propositions, see `catalog-draft.toml`). Written by Claude
Opus 5.5 medium.
-/

namespace Coelestis.QuantumFoundations

open QuantumMechanics QuantumMechanics.SpaceDQuantumSystem QM.Schrodinger MeasureTheory SchwartzMap
  SpaceDHilbertSpace LinearPMap

variable {N K : ℕ}

theorem massScale_coord (m : Fin N → ℝ) (j : Fin N) (β : Fin 3) (x : Space (N * 3)) :
    coord j β (massScale m x) = Real.sqrt (m j) * coord j β x := by
  sorry

theorem massPos_massScale (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (i : Fin N)
    (x : Space (N * 3)) : massPos m i (massScale m x) = pos i x := by
  sorry

/-- **The mass-weighted potential is the physical potential:** `V_m(D x) = V(x)`. -/
theorem molecularPotential_eq_massWeighted (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (R : Fin K → EuclideanSpace ℝ (Fin 3)) (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ)
    (x : Space (N * 3)) :
    massWeightedPotential m R cN cE (massScale m x) = molecularPotential R cN cE x := by
  sorry

/-! ### Coulomb-type terms in mass-weighted coordinates -/

theorem massNucleusTerm_toFun (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (i : Fin N)
    (R : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (y : Space (N * 3)) :
    (massNucleusTerm m hm i R c).toFun y = c / ‖massPos m i y - R‖ := by
  sorry

theorem massPairTerm_toFun (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) {i j : Fin N} (hij : i ≠ j)
    (c : ℝ) (y : Space (N * 3)) :
    (massPairTerm m hm hij c).toFun y = c / ‖massPos m i y - massPos m j y‖ := by
  sorry

/-- **The mass-weighted molecular potential is a finite sum of Coulomb-type terms.** -/
theorem massWeightedPotential_eq_coulombSum (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (R : Fin K → EuclideanSpace ℝ (Fin 3)) (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ) :
    massWeightedPotential m R cN cE = coulombSum (massWeightedTerms m hm R cN cE) := by
  sorry

/-! ### Kato's theorem in mass-weighted coordinates -/

/-- **Kato, unequal masses, mass-weighted coordinates:** the Hamiltonian
`-(ℏ²/(2 Q.m)) Δ_y + V_m` is essentially self-adjoint on Schwartz functions. -/
theorem massWeightedHamiltonian_isEssentiallySelfAdjoint (Q : SpaceDQuantumSystem (N * 3))
    (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ)
    (hQ : Q.potential = massWeightedPotential m R cN cE) :
    Q.hamiltonianOperator.IsEssentiallySelfAdjoint:= by
  sorry

/-- Its closure has domain `H²(ℝ^{3N})`. -/
theorem massWeightedHamiltonian_closure_domain (Q : SpaceDQuantumSystem (N * 3))
    (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ)
    (hQ : Q.potential = massWeightedPotential m R cN cE) :
    Q.hamiltonianOperator.closure.domain = SobolevSubmodule (N * 3) 2:= by
  sorry

/-- It is bounded below. -/
theorem massWeightedHamiltonian_bddBelow (Q : SpaceDQuantumSystem (N * 3))
    (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ)
    (hQ : Q.potential = massWeightedPotential m R cN cE) :
    ∃ C : ℝ, ∀ ψ : Q.hamiltonianOperator.closure.domain,
      -C * ‖(ψ : Q.HS)‖ ^ 2 ≤ (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re:= by
  sorry

end Coelestis.QuantumFoundations

end
