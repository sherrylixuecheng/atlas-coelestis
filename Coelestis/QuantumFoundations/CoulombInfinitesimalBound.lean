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
  have hx : (x : Q.HS) ∈ SchwartzSubmodule d := by
    rw [← kineticOperator_domain (Q := Q)]
    exact x.2
  obtain ⟨f, hf⟩ := hx
  have ex : x = ⟨schwartzIncl volume f, Q.schwartzIncl_mem_kineticOperator_domain f⟩ := by
    ext1
    exact hf.symm
  subst ex
  rw [Q.potentialOperator_schwartz_sum T hQ f]
  set κ := Q.sumKappa T
  set u := ‖schwartzIncl volume f‖
  set v := ‖kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩‖
  set r := (inner ℂ (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)).re
  have hκ : 0 ≤ κ := Q.sumKappa_nonneg T
  have hr : r ≤ u * v := by
    have h := re_inner_le_norm (𝕜 := ℂ) (schwartzIncl volume f)
      (kineticOperator (Q := Q) ⟨_, Q.schwartzIncl_mem_kineticOperator_domain f⟩)
    rwa [RCLike.re_to_complex] at h
  have hR : 0 ≤ r := Q.re_inner_kineticOperator_nonneg f
  have hYoung : κ * Real.sqrt r ≤ ε * v + κ ^ 2 / (4 * ε) * u := by
    rw [show κ * Real.sqrt r = Real.sqrt (κ ^ 2 * r) by
      rw [Real.sqrt_mul (sq_nonneg κ), Real.sqrt_sq hκ], Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hc : 4 * (ε * v) * (κ ^ 2 / (4 * ε) * u) = κ ^ 2 * (u * v) := by
      field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg κ), hc,
      sq_nonneg (ε * v - (κ ^ 2 / (4 * ε) * u))]
  exact (Q.norm_coulombSum_le T f).trans hYoung

end Coelestis.QuantumFoundations

-- ==== appended: R-QM15 (Claude Opus 5.5 medium, 2026-12-25) ====
/-! Appended at registration (2026-12-25 round) from the module `Coelestis.QuantumFoundations.KatoMassWeighted`. -/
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
  simp only [coord, massScale, inner_sum, real_inner_smul_right, inner_basis_idx, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single β]
    · simp
    · intro α _ hα
      simp [Ne.symm hα]
    · simp
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem massPos_massScale (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (i : Fin N)
    (x : Space (N * 3)) : massPos m i (massScale m x) = pos i x := by
  have hs : Real.sqrt (m i) ≠ 0 := (Real.sqrt_pos.mpr (hm i)).ne'
  ext α
  simp only [massPos, pos, PiLp.smul_apply, smul_eq_mul, massScale_coord]
  field_simp

/-- **The mass-weighted potential is the physical potential:** `V_m(D x) = V(x)`. -/
theorem molecularPotential_eq_massWeighted (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (R : Fin K → EuclideanSpace ℝ (Fin 3)) (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ)
    (x : Space (N * 3)) :
    massWeightedPotential m R cN cE (massScale m x) = molecularPotential R cN cE x := by
  simp only [massWeightedPotential, molecularPotential, massPos_massScale m hm]

/-! ### Coulomb-type terms in mass-weighted coordinates -/

/-- `√ρ = |x_i - R|` for the weight `ρ` of the lean_dft nucleus term. -/
private theorem sqrt_weight_nucleusTerm (i : Fin N) (R : EuclideanSpace ℝ (Fin 3))
    (y : Space (N * 3)) :
    Real.sqrt ((nucleusTerm i R 1).weight y) = ‖pos i y - R‖ := by
  have h := nucleusTerm_toFun i R 1 y
  simp only [CoulombTerm.toFun, nucleusTerm, one_mul, one_div] at h
  exact inv_injective h

theorem massNucleusTerm_toFun (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (i : Fin N)
    (R : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (y : Space (N * 3)) :
    (massNucleusTerm m hm i R c).toFun y = c / ‖massPos m i y - R‖ := by
  have hw : (massNucleusTerm m hm i R c).weight y =
      (nucleusTerm i (Real.sqrt (m i) • R) 1).weight y := rfl
  have hs : 0 < Real.sqrt (m i) := Real.sqrt_pos.mpr (hm i)
  have hnorm : ‖massPos m i y - R‖ = (Real.sqrt (m i))⁻¹ * ‖pos i y - Real.sqrt (m i) • R‖ := by
    rw [massPos, ← norm_smul_of_nonneg (inv_nonneg.mpr hs.le), smul_sub, smul_smul,
      inv_mul_cancel₀ hs.ne', one_smul]
  show c / Real.sqrt (1 / m i * (massNucleusTerm m hm i R c).weight y) = _
  rw [hw, Real.sqrt_mul (one_div_pos.mpr (hm i)).le, sqrt_weight_nucleusTerm,
    hnorm, one_div, Real.sqrt_inv]

theorem massPairTerm_toFun (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) {i j : Fin N} (hij : i ≠ j)
    (c : ℝ) (y : Space (N * 3)) :
    (massPairTerm m hm hij c).toFun y = c / ‖massPos m i y - massPos m j y‖ := by
  have hs := pairScale_pos m hm i j
  have hsq : Real.sqrt (pairScale m i j) ^ 2 = pairScale m i j := Real.sq_sqrt hs.le
  have hsne : Real.sqrt (pairScale m i j) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  simp only [CoulombTerm.toFun, CoulombTerm.weight, SchwartzMap.partialSqOf, massPairTerm,
    sub_zero]
  rw [(exists_weighted_pair_basis hij _ _ (pair_coeffs m hm i j)).choose_spec.choose_spec.2 y,
    norm_sub_eq_sqrt]
  congr 2
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [massPos, pos, PiLp.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, div_pow, hsq, mul_div_cancel₀ _ hs.ne']

/-- **The mass-weighted molecular potential is a finite sum of Coulomb-type terms.** -/
theorem massWeightedPotential_eq_coulombSum (m : Fin N → ℝ) (hm : ∀ i, 0 < m i)
    (R : Fin K → EuclideanSpace ℝ (Fin 3)) (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ) :
    massWeightedPotential m R cN cE = coulombSum (massWeightedTerms m hm R cN cE) := by
  funext y
  simp only [coulombSum, Fintype.sum_sum_type, massWeightedTerms, Sum.elim_inl, Sum.elim_inr,
    massNucleusTerm_toFun, massPairTerm_toFun, Fintype.sum_prod_type, massWeightedPotential]

/-! ### Kato's theorem in mass-weighted coordinates -/

/-- **Kato, unequal masses, mass-weighted coordinates:** the Hamiltonian
`-(ℏ²/(2 Q.m)) Δ_y + V_m` is essentially self-adjoint on Schwartz functions. -/
theorem massWeightedHamiltonian_isEssentiallySelfAdjoint (Q : SpaceDQuantumSystem (N * 3))
    (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ)
    (hQ : Q.potential = massWeightedPotential m R cN cE) :
    Q.hamiltonianOperator.IsEssentiallySelfAdjoint :=
  Q.coulombSumHamiltonian_isEssentiallySelfAdjoint _
    (hQ.trans (massWeightedPotential_eq_coulombSum m hm R cN cE))

/-- Its closure has domain `H²(ℝ^{3N})`. -/
theorem massWeightedHamiltonian_closure_domain (Q : SpaceDQuantumSystem (N * 3))
    (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ)
    (hQ : Q.potential = massWeightedPotential m R cN cE) :
    Q.hamiltonianOperator.closure.domain = SobolevSubmodule (N * 3) 2 :=
  Q.coulombSumHamiltonian_closure_domain _
    (hQ.trans (massWeightedPotential_eq_coulombSum m hm R cN cE))

/-- It is bounded below. -/
theorem massWeightedHamiltonian_bddBelow (Q : SpaceDQuantumSystem (N * 3))
    (m : Fin N → ℝ) (hm : ∀ i, 0 < m i) (R : Fin K → EuclideanSpace ℝ (Fin 3))
    (cN : Fin N → Fin K → ℝ) (cE : Fin N → Fin N → ℝ)
    (hQ : Q.potential = massWeightedPotential m R cN cE) :
    ∃ C : ℝ, ∀ ψ : Q.hamiltonianOperator.closure.domain,
      -C * ‖(ψ : Q.HS)‖ ^ 2 ≤ (inner ℂ (ψ : Q.HS) (Q.hamiltonianOperator.closure ψ)).re :=
  ⟨_, Q.coulombSumHamiltonian_bddBelow _
    (hQ.trans (massWeightedPotential_eq_coulombSum m hm R cN cE))⟩

end Coelestis.QuantumFoundations

end
