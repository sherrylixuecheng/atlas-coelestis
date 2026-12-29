import CoelestisStatements.Thermodynamics.CoolingRealLineInfiniteRank
/-!
# TH-35 · The measure protocol is unitary exactly when every `u_ξ` is unitary

Masanes–Oppenheim, Nat. Commun. 8, 14538 (2017), doi 10.1038/ncomms14538; arXiv:1412.3828v4,
Supplementary Result 1, Suppl. eqs. (68), (72)–(74): under the Fourier transform of the weight,
`U = ∫ A_t ⊗ T_t dν(t)` acts as multiplication by `u_ξ = ∫ e^{−2πitξ} A_t dν(t)`.

**Setting.** As in rounds 15–17: weight `L²(ℝ)` (`MoWeightL2`), system ⊗ bath a finite type `Y`,
`ν` an s-finite measure on `ℝ`, every entry of `A : ℝ → Matrix Y Y ℂ` `ν`-integrable, and
`U = moMeasOp ν A` acting on `ℂ^Y ⊗ L²(ℝ) ≅ (Y → L²(ℝ))` with norm `Σ_y ‖Φ_y‖²`.
Round 17 proved: `u_ξ` unitary for every `ξ` ⇒ `U` is an isometry.

**Results.**
* `mo_meas_op_adjoint`: `U† = ∫ A_{−s}† ⊗ T_s d(ν∘neg)(s)` — the protocol with reflected measure
  `moMeasRefl ν` and matrices `moMeasAdjMat A s = (A_{−s})†`; its symbol is `u_ξ†`
  (`mo_meas_adj_block`).
* `mo_meas_op_surjective`: `u_ξ` unitary for every `ξ` ⇒ `U` is onto (so `U` is unitary,
  `mo_meas_op_unitary`). Proof: `U† ` is an isometry (round 17 applied to the reflected
  protocol, whose symbol `u_ξ†` is unitary), so `‖U U†Ψ − Ψ‖² = ‖U†Ψ‖² − 2‖U†Ψ‖² + ‖Ψ‖² = 0`.
* `mo_meas_unitary_of_isometry` (converse): if `U` preserves `Σ_y ‖·‖²`, then `u_ξ` is unitary for
  every `ξ`. Proof: on `Φ = c ⊗ φ`, the isometry identity and round 17's Fourier-side Gram form
  give `∫ |𝓕φ|² q_c = 0` with `q_c(ξ) = c†(u_ξ†u_ξ − 1)c` continuous. Taking
  `φ = 𝓕⁻¹ 1_K` for compact `K` gives `∫_K q_c = 0`, so `q_c = 0` a.e. and, by continuity,
  everywhere; polarisation in `c` gives `u_ξ†u_ξ = 1`.
* `mo_meas_unitary_iff_isometry`, `mo_meas_unitary_iff`: the equivalences
  `(∀ ξ, u_ξ unitary) ⇔ U isometric ⇔ U isometric and onto`.

No continuity assumption is added: `ξ ↦ u_ξ` is continuous for every integrable `A`
(round 15's `mo_meas_symbol_continuous`), so "a.e. ξ" upgrades to "every ξ".

Catalogue: TH-35 (proposals `mo_meas_op_adjoint`, `mo_meas_op_unitary`, `mo_meas_unitary_of_isometry`, `mo_meas_unitary_iff` in `B-TH35/catalog-draft.toml`).
-/

set_option autoImplicit false
open Finset Filter Topology MeasureTheory
open scoped Kronecker MatrixOrder ComplexOrder Matrix FourierTransform ENNReal

namespace Coelestis.Thermodynamics

section MeasureUnitary

/-- Reflected displacement measure `ν∘neg` (the image of `ν` under `t ↦ −t`). -/
noncomputable def moMeasRefl (ν : Measure ℝ) : Measure ℝ := ν.map (Neg.neg : ℝ → ℝ)

/-- Matrices of the adjoint protocol: `s ↦ (A_{−s})†`. -/
noncomputable def moMeasAdjMat {Y : Type*} (A : ℝ → Matrix Y Y ℂ) (s : ℝ) : Matrix Y Y ℂ :=
  star (A (-s))

/-- Contract helper: the quadratic defect `c†(u_ξ†u_ξ − 1)c` of the symbol. -/
noncomputable def moMeasDefect {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (c : Y → ℂ) (ξ : ℝ) : ℂ :=
  ∑ x', ∑ x, star (c x') * c x *
    ((star (moMeasBlock ν A ξ) * moMeasBlock ν A ξ - 1 : Matrix Y Y ℂ) x' x)

theorem mo_shift_zero (ψ : MoWeightL2) : moShiftL2 0 ψ = ψ := by
  sorry

/-- One-sided translation kernel: `⟨T_s φ, ψ⟩ = ∫ conj(𝓕φ) 𝓕ψ e^{2πisξ} dξ`. -/
theorem mo_l2_inner_shift_left (φ ψ : MoWeightL2) (s : ℝ) :
    inner ℂ (moShiftL2 s φ) ψ = ∫ ξ, moL2Cross φ ψ ξ * moChi (s * ξ) := by
  sorry

/-- **One-sided Fourier form**: `⟨∫ b(s) T_s φ dν, ψ⟩ = ∫ conj(b̂(ξ) 𝓕φ(ξ)) 𝓕ψ(ξ) dξ`. -/
theorem mo_meas_inner_one (ν : Measure ℝ) [SFinite ν] (φ ψ : MoWeightL2) (b : ℝ → ℂ)
    (hb : Integrable b ν) :
    inner ℂ (moMeasApply ν b φ) ψ =
      ∫ ξ, moL2Cross φ ψ ξ * star (moMeasSymbol ν b ξ) := by
  sorry

theorem mo_meas_refl_integrable (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν) :
    Integrable (fun s => star (a (-s))) (moMeasRefl ν) := by
  sorry

theorem mo_meas_refl_symbol (ν : Measure ℝ) (a : ℝ → ℂ) (ξ : ℝ) :
    moMeasSymbol (moMeasRefl ν) (fun s => star (a (-s))) ξ = star (moMeasSymbol ν a ξ) := by
  sorry

theorem mo_meas_adj_integrable {Y : Type*} (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (x y : Y) :
    Integrable (fun s => moMeasAdjMat A s x y) (moMeasRefl ν) := by
  sorry

/-- The symbol of the adjoint protocol is `u_ξ†`. -/
theorem mo_meas_adj_block {Y : Type*} [Fintype Y] (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (ξ : ℝ) : moMeasBlock (moMeasRefl ν) (moMeasAdjMat A) ξ = star (moMeasBlock ν A ξ) := by
  sorry

/-- Entrywise adjoint identity:
`⟨∫ A_t(y,x) T_t φ dν, ψ⟩ = ⟨φ, ∫ conj(A_{−s}(y,x)) T_s ψ d(ν∘neg)⟩`. -/
theorem mo_meas_adj_entry {Y : Type*} (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (φ ψ : MoWeightL2) (y x : Y) :
    inner ℂ (moMeasApply ν (fun t => A t y x) φ) ψ =
      inner ℂ φ (moMeasApply (moMeasRefl ν) (fun s => moMeasAdjMat A s x y) ψ) := by
  sorry

/-- **Adjoint of the measure protocol**: `U† = ∫ A_{−s}† ⊗ T_s d(ν∘neg)(s)`, i.e.
`Σ_y ⟨(UΦ)_y, Ψ_y⟩ = Σ_x ⟨Φ_x, (U'Ψ)_x⟩` with `U' = moMeasOp (moMeasRefl ν) (moMeasAdjMat A)`. -/
theorem mo_meas_op_adjoint {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (Φ Ψ : Y → MoWeightL2) :
    ∑ y, inner ℂ (moMeasOp ν A Φ y) (Ψ y) =
      ∑ x, inner ℂ (Φ x) (moMeasOp (moMeasRefl ν) (moMeasAdjMat A) Ψ x) := by
  sorry

/-- **Surjectivity**: `u_ξ` unitary for every `ξ` ⇒ `U = ∫ A_t ⊗ T_t dν(t)` is onto
`ℂ^Y ⊗ L²(ℝ)`; the preimage of `Ψ` is `U†Ψ`. -/
theorem mo_meas_op_surjective {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) :
    Function.Surjective (moMeasOp ν A) := by
  sorry

/-- **`U` unitary**: `u_ξ` unitary for every `ξ` ⇒ `U` preserves `Σ_y ‖·‖²` and is onto. -/
theorem mo_meas_op_unitary {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) :
    (∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2) ∧
      Function.Surjective (moMeasOp ν A) := by
  sorry

/-- Fourier-side Gram form of `U` without any unitarity assumption. -/
theorem mo_meas_op_inner_integral {Y : Type*} [Fintype Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (Φ Ψ : Y → MoWeightL2) :
    ∑ y, inner ℂ (moMeasOp ν A Φ y) (moMeasOp ν A Ψ y) =
      ∫ ξ, ∑ y, ∑ x', ∑ x, moMeasGram ν A Φ Ψ y x' x ξ := by
  sorry

theorem mo_l2_cross_smul (c d : ℂ) (φ ψ : MoWeightL2) :
    moL2Cross (c • φ) (d • ψ) =ᵐ[volume] fun ξ => star c * d * moL2Cross φ ψ ξ := by
  sorry

theorem mo_meas_defect_continuous {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) (c : Y → ℂ) :
    Continuous (moMeasDefect ν A c) := by
  sorry

/-- On `Φ = c ⊗ φ`, preservation of `Σ_y ‖·‖²` gives `∫ |𝓕φ|² c†(u_ξ†u_ξ − 1)c dξ = 0`. -/
theorem mo_meas_defect_integral {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hIso : ∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2)
    (c : Y → ℂ) (φ : MoWeightL2) :
    ∫ ξ, moL2Cross φ φ ξ * moMeasDefect ν A c ξ = 0 := by
  sorry

/-- The defect vanishes everywhere: test against `φ = 𝓕⁻¹ 1_K`, `K` compact. -/
theorem mo_meas_defect_eq_zero {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hIso : ∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2)
    (c : Y → ℂ) (ξ : ℝ) : moMeasDefect ν A c ξ = 0 := by
  sorry

/-- Polarisation: a complex matrix whose quadratic form `c† H c` vanishes for every `c` is 0. -/
theorem mo_matrix_eq_zero_of_quad {Y : Type*} [Fintype Y] [DecidableEq Y]
    (H : Matrix Y Y ℂ) (hQ : ∀ c : Y → ℂ, ∑ i, ∑ j, star (c i) * c j * H i j = 0) : H = 0 := by
  sorry

/-- **Converse**: if `U = ∫ A_t ⊗ T_t dν(t)` preserves `Σ_y ‖·‖²` on `ℂ^Y ⊗ L²(ℝ)`, then
`u_ξ = ∫ e^{−2πitξ} A_t dν(t)` is unitary for every `ξ`. -/
theorem mo_meas_unitary_of_isometry {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hIso : ∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2) (ξ : ℝ) :
    moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ := by
  sorry

/-- **Equivalence**: `u_ξ` unitary for every `ξ` ⇔ `U` preserves `Σ_y ‖·‖²`. -/
theorem mo_meas_unitary_iff_isometry {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) :
    (∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) ↔
      ∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2 := by
  sorry

/-- **Equivalence**: `u_ξ` unitary for every `ξ` ⇔ `U` is unitary (isometric and onto). -/
theorem mo_meas_unitary_iff {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) :
    (∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) ↔
      (∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2) ∧
        Function.Surjective (moMeasOp ν A) := by
  sorry

end MeasureUnitary

end Coelestis.Thermodynamics
