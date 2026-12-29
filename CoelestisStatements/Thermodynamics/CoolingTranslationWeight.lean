import CoelestisStatements.Thermodynamics.CoolingAncillaWeightRegister

/-!
# TH-35 · Translation-invariant weight: mixture of work-capped unitaries and the floor

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4.
Locators use the continuous arXiv v4 numbering: energy conservation `[U, H_S + H_B + H_W] = 0`
(arXiv v4 eq. (4)), the worst-case work cap (arXiv v4 eq. (5)) and the translation invariance of
the weight `[U, Π] = 0`, with `e^{ixΠ}|y⟩_W = |y + x⟩_W` (arXiv v4 eq. (6)); the weight state is
arbitrary and may be coherent (assumption (iv)); Supplementary Result 1 states that the reduced
map on system and bath is then a mixture of unitaries.

Round 9 (`CoolingAncillaWeightRegister`) needed a full-rank weight state, and its
`mo_pure_weight_reset` showed that a pure weight defeats every floor without translation
invariance. This module models translation invariance and allows every weight state.

**Model (finite cyclic weight).** The weight's position register is a finite abelian group `A`
(for example `ZMod n`, a cyclic ladder of `n` positions). Its translations are the permutation
unitaries `Δ_a : |y, b⟩ ↦ |y, b + a⟩` (`moWeightShift`). The finite form of arXiv v4 eq. (6) is
`U Δ_a = Δ_a U` for every `a ∈ A` (`hTI`). The work cap is stated as in round 8 on the
system–bath energies of the matrix elements of `U` (`hWork`): on the paper's real-line weight,
eqs. (4) and (5) give exactly this. Exact conservation with a real weight Hamiltonian is not
imposed on the cyclic weight: `mo_cyclic_weight_conservation` proves that on a finite cyclic
weight, translation invariance and `[U, H_SB + H_W] = 0` together force every transition to
conserve the system–bath energy, so no work could be drawn at all. The cyclic model therefore
keeps eq. (6) exactly and eqs. (4)–(5) in their system–bath form. The infinite ladder `ℤ` or `ℝ`
is not covered.

**Results.**
* `mo_translation_intertwine`: with the Fourier matrix `Φ_{bψ} = ψ(b)` over the characters
  `ψ` of `A`, `U (1 ⊗ Φ) = (1 ⊗ Φ) · blockDiag(u_ψ)`, `u_ψ = Σ_d U_{(·,d),(·,0)} ψ(-d)`.
* `mo_translation_mixture`: for every weight state `ρ_W ⪰ 0` (pure allowed) and every `M`,
  `Tr_W(U (M ⊗ ρ_W) U†) = Σ_ψ p_ψ u_ψ M u_ψ†`, `p_ψ = ⟨ψ|ρ_W|ψ⟩ / |A|`. The `u_ψ` do not depend
  on `ρ_W`; `p_ψ ≥ 0`, `Σ p_ψ = Tr ρ_W` (`mo_weight_prob_nonneg`, `mo_weight_prob_sum`); each
  `u_ψ` is unitary (`mo_weight_block_unitary`) and obeys the work cap of `U`
  (`mo_weight_block_support`).
* `mo_translation_reduction`: the mixture `P = Σ_ψ p_ψ |u_ψ|²` is doubly stochastic, work-capped,
  and `moFinalExcited(λ_min, P)` is below the final excited population.
* `mo_translation_excited_population_floor`, `mo_translation_final_temperature_lower_bound`,
  `mo_translation_radiation_eventual_time_bound`: the round-8 floor, temperature bound and
  arXiv v4 eq. (14) time law for translation-invariant weights in arbitrary states.

Proof sketch. Translation invariance gives `U_{(y,a),(y',a')} = U_{(y,a-a'),(y',0)}`, so `U` is
block diagonal in the character basis of the weight. Expanding `ρ_W` in that basis
(`Φ Φ† = |A| 1`) and tracing out the weight (`Φ† Φ = |A| 1`) kills the off-diagonal blocks. The
floor is linear in the final state and in the transition matrix. Catalogue id: TH-35.
-/

set_option autoImplicit false
open Finset
open scoped Kronecker MatrixOrder ComplexOrder Matrix
namespace Coelestis.Thermodynamics

section TranslationWeight

theorem mo_mul_perm_apply {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α)
    (M : Matrix α α ℂ) (i j : α) : (M * moPermUnitary e) i j = M i (e j) := by
  sorry

theorem mo_perm_mul_apply {α : Type*} [Fintype α] [DecidableEq α] (e : α ≃ α)
    (M : Matrix α α ℂ) (i j : α) : (moPermUnitary e * M) i j = M (e.symm i) j := by
  sorry

variable {Y A : Type*} [Fintype Y] [DecidableEq Y] [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- Translation `Δ_a : |y, b⟩ ↦ |y, b + a⟩` of the weight register. -/
def moWeightShift (Y : Type*) [DecidableEq Y] (a : A) : Matrix (Y × A) (Y × A) ℂ :=
  moPermUnitary (Equiv.prodCongr (Equiv.refl Y) (Equiv.addRight a))

/-- Fourier matrix `Φ_{bψ} = ψ(b)` over the characters of `A`. -/
noncomputable def moFourier (A : Type*) [AddCommGroup A] : Matrix A (AddChar A ℂ) ℂ :=
  Matrix.of fun b ψ => ψ b

/-- Block of `U` at the character `ψ`: `u_ψ(y, y') = Σ_d U_{(y,d),(y',0)} ψ(-d)`. -/
noncomputable def moWeightBlock (U : Matrix (Y × A) (Y × A) ℂ) (ψ : AddChar A ℂ) :
    Matrix Y Y ℂ :=
  Matrix.of fun y y' => ∑ d, U (y, d) (y', 0) * ψ (-d)

/-- Weight of the character `ψ` in the weight state: `p_ψ = ⟨ψ|ρ_W|ψ⟩ / |A|`. -/
noncomputable def moWeightProb (ρW : Matrix A A ℂ) (ψ : AddChar A ℂ) : ℝ :=
  (((moFourier A)ᴴ * ρW * moFourier A) ψ ψ).re / Fintype.card A

/-- Partial trace over the second factor. -/
def moPartialTrace {Y K : Type*} [Fintype K] (X : Matrix (Y × K) (Y × K) ℂ) : Matrix Y Y ℂ :=
  Matrix.of fun y y' => ∑ k, X (y, k) (y', k)

omit [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A] in
theorem mo_char_star [Finite A] (ψ : AddChar A ℂ) (b : A) : star (ψ b) = ψ (-b) := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
theorem mo_char_orth (ψ χ : AddChar A ℂ) :
    ∑ b, star (ψ b) * χ b = if ψ = χ then (Fintype.card A : ℂ) else 0 := by
  sorry

omit [Fintype Y] [DecidableEq Y] in
theorem mo_char_orth' (a b : A) :
    ∑ ψ : AddChar A ℂ, ψ a * star (ψ b) = if a = b then (Fintype.card A : ℂ) else 0 := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
theorem mo_fourier_conj_mul :
    (moFourier A)ᴴ * moFourier A = (Fintype.card A : ℂ) • (1 : Matrix _ _ ℂ) := by
  sorry

omit [Fintype Y] [DecidableEq Y] in
theorem mo_fourier_mul_conj :
    moFourier A * (moFourier A)ᴴ = (Fintype.card A : ℂ) • (1 : Matrix A A ℂ) := by
  sorry

/-- Translation invariance in matrix elements: `U_{(y,a),(y',a')} = U_{(y,a-a'),(y',0)}`. -/
theorem mo_translation_apply {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U) (y y' : Y) (a a' : A) :
    U (y, a) (y', a') = U (y, a - a') (y', 0) := by
  sorry

omit [DecidableEq A] in
theorem mo_kron_fourier_mul_apply {N : Type*} (X : Matrix (Y × AddChar A ℂ) N ℂ) (y : Y) (a : A)
    (n : N) : (((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A) * X) (y, a) n = ∑ ψ, ψ a * X (y, ψ) n := by
  sorry

omit [DecidableEq A] in
theorem mo_mul_kron_fourier_conj_apply {N : Type*} (W : Matrix N (Y × AddChar A ℂ) ℂ) (n : N)
    (y : Y) (a : A) :
    (W * ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A)ᴴ) n (y, a) = ∑ ψ, W n (y, ψ) * star (ψ a) := by
  sorry

/-- `U` is block diagonal in the character basis of a translation-invariant weight. -/
theorem mo_translation_intertwine {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U) :
    U * ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A) =
      ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A) * Matrix.blockDiagonal (moWeightBlock U) := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
theorem mo_partial_trace_smul {K : Type*} [Fintype K] (c : ℂ) (X : Matrix (Y × K) (Y × K) ℂ) :
    moPartialTrace (c • X) = c • moPartialTrace X := by
  sorry

omit [DecidableEq A] in
/-- Tracing out the weight after the Fourier change of basis: `Tr_A(Φ₁ X Φ₁†) = |A| Tr_K X`. -/
theorem mo_partial_trace_fourier (X : Matrix (Y × AddChar A ℂ) (Y × AddChar A ℂ) ℂ) :
    moPartialTrace (((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A) * X *
        ((1 : Matrix Y Y ℂ) ⊗ₖ moFourier A)ᴴ) =
      (Fintype.card A : ℂ) • moPartialTrace X := by
  sorry

omit [DecidableEq Y] in
/-- Tracing out the character index of a block-diagonal conjugation. -/
theorem mo_block_partial_trace {K : Type*} [Fintype K] [DecidableEq K] (u : K → Matrix Y Y ℂ)
    (M : Matrix Y Y ℂ) (R : Matrix K K ℂ) :
    moPartialTrace (Matrix.blockDiagonal u * (M ⊗ₖ R) * (Matrix.blockDiagonal u)ᴴ) =
      ∑ k, R k k • (u k * M * (u k)ᴴ) := by
  sorry

omit [DecidableEq A] in
theorem mo_weight_prob_diag {ρW : Matrix A A ℂ} (hρ : ρW.PosSemidef) (ψ : AddChar A ℂ) :
    0 ≤ (((moFourier A)ᴴ * ρW * moFourier A) ψ ψ).re ∧
      ((((moFourier A)ᴴ * ρW * moFourier A) ψ ψ).re : ℂ) =
        ((moFourier A)ᴴ * ρW * moFourier A) ψ ψ := by
  sorry

omit [DecidableEq A] in
theorem mo_weight_prob_nonneg {ρW : Matrix A A ℂ} (hρ : ρW.PosSemidef) (ψ : AddChar A ℂ) :
    0 ≤ moWeightProb ρW ψ := by
  sorry

/-- The character weights sum to the trace of the weight state. -/
theorem mo_weight_prob_sum (ρW : Matrix A A ℂ) :
    ∑ ψ, moWeightProb ρW ψ = (Matrix.trace ρW).re := by
  sorry

/-- **Mixture of unitaries.** For a translation-invariant `U` and every weight state `ρ_W ⪰ 0`
(pure allowed), the reduced map is `M ↦ Σ_ψ p_ψ u_ψ M u_ψ†`. -/
theorem mo_translation_mixture {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U)
    {ρW : Matrix A A ℂ} (hρ : ρW.PosSemidef) (M : Matrix Y Y ℂ) :
    moPartialTrace (U * (M ⊗ₖ ρW) * Uᴴ) =
      ∑ ψ, ((moWeightProb ρW ψ : ℝ) : ℂ) • (moWeightBlock U ψ * M * (moWeightBlock U ψ)ᴴ) := by
  sorry

/-- Each block `u_ψ` of a translation-invariant unitary is unitary. -/
theorem mo_weight_block_unitary {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U)
    (hU : U ∈ Matrix.unitaryGroup (Y × A) ℂ) (ψ : AddChar A ℂ) :
    moWeightBlock U ψ ∈ Matrix.unitaryGroup Y ℂ := by
  sorry

omit [Fintype Y] [DecidableEq Y] [DecidableEq A] in
/-- A nonzero block entry comes from a nonzero matrix element of `U`. -/
theorem mo_weight_block_support (U : Matrix (Y × A) (Y × A) ℂ) (ψ : AddChar A ℂ) {y x : Y}
    (h : moWeightBlock U ψ y x ≠ 0) : ∃ d, U (y, d) (x, 0) ≠ 0 := by
  sorry

/-- Scope of the cyclic model. On a finite weight, translation invariance and exact conservation
`[U, H_Y + H_W] = 0` with a real weight Hamiltonian `h` force every transition of `U` to conserve
`H_Y`; such a weight supplies no work. -/
theorem mo_cyclic_weight_conservation (H : Y → ℝ) (h : A → ℝ) {U : Matrix (Y × A) (Y × A) ℂ}
    (hTI : ∀ a : A, U * moWeightShift Y a = moWeightShift Y a * U)
    (hComm : U * Matrix.diagonal (fun x : Y × A => ((H x.1 + h x.2 : ℝ) : ℂ)) =
      Matrix.diagonal (fun x : Y × A => ((H x.1 + h x.2 : ℝ) : ℂ)) * U) :
    ∀ y y' a a', U (y, a) (y', a') ≠ 0 → H y = H y' := by
  sorry

end TranslationWeight

section TranslationFloor

variable {σ ι A : Type*} [Fintype σ] [Fintype ι] [DecidableEq σ] [DecidableEq ι]
  [AddCommGroup A] [Fintype A] [DecidableEq A]

/-- Mixed transition matrix `P = Σ_ψ p_ψ |u_ψ|²` of a translation-invariant protocol. -/
noncomputable def moWeightTransition (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ)
    (ρW : Matrix A A ℂ) : Matrix (σ × ι) (σ × ι) ℝ :=
  ∑ ψ, moWeightProb ρW ψ • moUnitaryTransition (moWeightBlock U ψ)

theorem mo_quantum_excited_sum {K : Type*} [Fintype K] (G : Finset σ) (c : K → ℝ)
    (T : K → Matrix (σ × ι) (σ × ι) ℂ) :
    moQuantumExcited G (∑ k, (c k : ℂ) • T k) = ∑ k, c k * moQuantumExcited G (T k) := by
  sorry

omit [DecidableEq ι] in
theorem mo_final_excited_sum {K : Type*} [Fintype K] (β : ℝ) (lam : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (p : K → ℝ) (P : K → Matrix (σ × ι) (σ × ι) ℝ) :
    moFinalExcited β lam E G (∑ k, p k • P k) = ∑ k, p k * moFinalExcited β lam E G (P k) := by
  sorry

/-- **Reduction for a translation-invariant weight.** For every weight state `ρ_W ⪰ 0` with
`Tr ρ_W = 1` (pure allowed), the mixed transition matrix `P = Σ_ψ p_ψ |u_ψ|²` is doubly
stochastic, obeys the work cap, and the diagonal problem `(λ_min, P)` lies below the final
excited population. -/
theorem mo_translation_reduction [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ) (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ)
    {β w lamMin : ℝ} (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w) :
    (∀ y x, 0 ≤ moWeightTransition U ρW y x) ∧ (∀ y, ∑ x, moWeightTransition U ρW y x = 1) ∧
      (∀ x, ∑ y, moWeightTransition U ρW y x = 1) ∧
      (∀ y x, moWeightTransition U ρW y x ≠ 0 →
        moJointEnergy ε E y - moJointEnergy ε E x ≤ w) ∧
      moFinalExcited β (fun _ => lamMin) E G (moWeightTransition U ρW) ≤
        moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) := by
  sorry

/-- Round-8 counting floor for a translation-invariant weight in an arbitrary (possibly pure)
state. -/
theorem mo_translation_excited_population_floor [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ)
    (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ) {β J w X lamMin : ℝ} (hβ : 0 ≤ β)
    (hlamMin : 0 ≤ lamMin) (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hGround : ∀ s ∈ G, ε s = 0) (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w) :
    moExcitedFloor β E G lamMin J w X ≤
      moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) := by
  sorry

/-- Final-temperature bound for a translation-invariant weight in an arbitrary state. -/
theorem mo_translation_final_temperature_lower_bound [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ)
    (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ) {β Δ J w X lamMin T' : ℝ} (hβ : 0 ≤ β)
    (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 ≤ lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w)
    (hFinal : moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) =
      moGibbsExcited ε G T')
    (hL : 0 < moExcitedFloor β E G lamMin J w X) :
    Δ / Real.log ((Fintype.card σ : ℝ) / (G.card * moExcitedFloor β E G lamMin J w X)) ≤ T' := by
  sorry

/-- A final Gibbs population at `T'` gives a `T'' ∈ (0, T']` at which the mixed diagonal problem
`(λ_min, P)` ends exactly Gibbs. -/
theorem mo_translation_gibbs_reduction [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ) (G : Finset σ)
    (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ) (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ)
    {β Δ w lamMin T' : ℝ} (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w)
    (hFinal : moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) =
      moGibbsExcited ε G T') :
    ∃ T'', 0 < T'' ∧ T'' ≤ T' ∧
      moFinalExcited β (fun _ => lamMin) E G (moWeightTransition U ρW) =
        moGibbsExcited ε G T'' := by
  sorry

/-- Eventual radiation time law (arXiv v4 eq. (14) form) for a translation-invariant weight in
an arbitrary (possibly pure) state. -/
theorem mo_translation_radiation_eventual_time_bound [Nonempty ι] (ε : σ → ℝ) (E : ι → ℝ)
    (G : Finset σ) (ρS : Matrix σ σ ℂ) (ρW : Matrix A A ℂ)
    (U : Matrix ((σ × ι) × A) ((σ × ι) × A) ℂ)
    {β Δ J w lamMin T' α V ν κ E₀ t v u c V₀ u₀ : ℝ} (D : ℕ) (hD : 1 ≤ D)
    (hνD : ν = (D : ℝ) / (D + 1))
    (hβ : 0 < β) (hΔ : 0 < Δ) (hT' : 0 < T') (hlamMin : 0 < lamMin)
    (hLoewner : (lamMin : ℂ) • (1 : Matrix σ σ ℂ) ≤ ρS)
    (hρW : ρW.PosSemidef) (hTr : Matrix.trace ρW = 1)
    (hU : U ∈ Matrix.unitaryGroup ((σ × ι) × A) ℂ)
    (hTI : ∀ a : A, U * moWeightShift (σ × ι) a = moWeightShift (σ × ι) a * U)
    (hGne : G.Nonempty) (hGround : ∀ s ∈ G, ε s = 0) (hGap : ∀ s ∉ G, Δ ≤ ε s)
    (hTop : ∀ s, ε s ≤ J)
    (hWork : ∀ y x, U y x ≠ 0 → moJointEnergy ε E y.1 - moJointEnergy ε E x.1 ≤ w)
    (hFinal : moQuantumExcited G (moPartialTrace (U * ((ρS ⊗ₖ moBathGibbs β E) ⊗ₖ ρW) * Uᴴ)) =
      moGibbsExcited ε G T')
    (hα : 0 < α) (hJw : 0 < J + w) (hκ : 0 < κ)
    (hdg : 3 * (G.card : ℝ) * κ < 2 * Fintype.card σ)
    (hE₀ : E₀ = moPowerThreshold α V ν (J + w)
      (Real.log (2 * Fintype.card σ / (3 * G.card * κ))))
    (hLow : Real.exp (moPowerEntropy α V ν E₀) ≤ moBathCount E E₀)
    (hUp : (moBathCount E (E₀ + (J + w)) : ℝ) ≤
      κ * Real.exp (moPowerEntropy α V ν (E₀ + (J + w))))
    (ht : 0 < t) (hv : 0 < v) (hu : 0 < u)
    (hVol : V ≤ (v * t) ^ D) (hWorkTime : w ≤ u * t) (hJTime : J ≤ u * t)
    (hc : 0 ≤ c) (hlogZ : Real.log (moBathPartition β E) ≤ c * V)
    (hV₀ : 0 < V₀) (hV₀V : V₀ ≤ V) (hu₀ : 0 < u₀) (hGrow : u₀ * t ≤ J + w)
    (ht₀ : moDomTime α ν u₀ (Real.log (2 * Fintype.card σ / (3 * G.card * κ))) β
      (moDomRate c G.card lamMin V₀) ≤ t) :
    Δ / (2 * β * v ^ D *
        (2 * α * u / Real.log (2 * Fintype.card σ / (3 * G.card * κ))) ^ ((D : ℝ) + 1)) *
      t ^ (-(2 * (D : ℝ) + 1)) ≤ T' := by
  sorry

end TranslationFloor

end Coelestis.Thermodynamics
