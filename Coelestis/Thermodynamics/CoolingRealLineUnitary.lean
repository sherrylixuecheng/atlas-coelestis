import Coelestis.Thermodynamics.CoolingRealLineInfiniteRank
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
  apply Lp.ext
  have h1 := Lp.coeFn_compMeasurePreserving ψ (measurePreserving_sub_right volume (0 : ℝ))
  filter_upwards [h1] with x hx
  refine hx.trans ?_
  simp only [Function.comp_apply, sub_zero]

/-- One-sided translation kernel: `⟨T_s φ, ψ⟩ = ∫ conj(𝓕φ) 𝓕ψ e^{2πisξ} dξ`. -/
theorem mo_l2_inner_shift_left (φ ψ : MoWeightL2) (s : ℝ) :
    inner ℂ (moShiftL2 s φ) ψ = ∫ ξ, moL2Cross φ ψ ξ * moChi (s * ξ) := by
  have h := mo_l2_inner_shift φ ψ s 0
  rw [mo_shift_zero, sub_zero] at h
  exact h

/-- **One-sided Fourier form**: `⟨∫ b(s) T_s φ dν, ψ⟩ = ∫ conj(b̂(ξ) 𝓕φ(ξ)) 𝓕ψ(ξ) dξ`. -/
theorem mo_meas_inner_one (ν : Measure ℝ) [SFinite ν] (φ ψ : MoWeightL2) (b : ℝ → ℂ)
    (hb : Integrable b ν) :
    inner ℂ (moMeasApply ν b φ) ψ =
      ∫ ξ, moL2Cross φ ψ ξ * star (moMeasSymbol ν b ξ) := by
  have hbstar : Integrable (fun s => star (b s)) ν :=
    Integrable.mono' hb.norm (continuous_star.comp_aestronglyMeasurable hb.aestronglyMeasurable)
      (Eventually.of_forall fun s => le_of_eq (norm_star _))
  have hκ := (mo_l2_cross_integrable φ ψ).aestronglyMeasurable.comp_snd (μ := ν)
  rw [moMeasApply, mo_inner_integral_left ν (mo_meas_smul_integrable ν b hb φ)]
  have h1 : ∀ s, inner ℂ (b s • moShiftL2 s φ) ψ =
      star (b s) * ∫ ξ, moL2Cross φ ψ ξ * moChi (s * ξ) := fun s => by
    rw [inner_smul_left, starRingEnd_apply, mo_l2_inner_shift_left]
  simp_rw [h1]
  rw [mo_meas_swap_ae ν _ hbstar (fun s ξ => moL2Cross φ ψ ξ * moChi (s * ξ))
    (hκ.mul (by fun_prop : Continuous fun p : ℝ × ℝ =>
      Complex.exp (↑(2 * Real.pi * (p.1 * p.2)) * Complex.I)).aestronglyMeasurable)
    (fun ξ => ‖moL2Cross φ ψ ξ‖) (mo_l2_cross_integrable φ ψ).norm
    (fun s ξ => le_of_eq (by rw [norm_mul, mo_chi_norm, mul_one]))]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have h2 : ∀ s, star (b s) * (moL2Cross φ ψ ξ * moChi (s * ξ)) =
      moL2Cross φ ψ ξ * (moChi (s * ξ) * star (b s)) := fun s => by ring
  simp only [h2]
  rw [integral_const_mul, ← mo_meas_symbol_star]

theorem mo_meas_refl_integrable (ν : Measure ℝ) (a : ℝ → ℂ) (ha : Integrable a ν) :
    Integrable (fun s => star (a (-s))) (moMeasRefl ν) := by
  rw [moMeasRefl, measurableEmbedding_neg.integrable_map_iff]
  have hc : (fun s => star (a (-s))) ∘ (Neg.neg : ℝ → ℝ) = fun t => star (a t) := by
    funext t
    simp only [Function.comp_apply, neg_neg]
  rw [hc]
  exact Integrable.mono' ha.norm
    (continuous_star.comp_aestronglyMeasurable ha.aestronglyMeasurable)
    (Eventually.of_forall fun t => le_of_eq (norm_star _))

theorem mo_meas_refl_symbol (ν : Measure ℝ) (a : ℝ → ℂ) (ξ : ℝ) :
    moMeasSymbol (moMeasRefl ν) (fun s => star (a (-s))) ξ = star (moMeasSymbol ν a ξ) := by
  rw [mo_meas_symbol_star, moMeasSymbol, moMeasRefl,
    measurableEmbedding_neg.integral_map]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [neg_neg, neg_mul]

theorem mo_meas_adj_integrable {Y : Type*} (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (x y : Y) :
    Integrable (fun s => moMeasAdjMat A s x y) (moMeasRefl ν) := by
  simp only [moMeasAdjMat, Matrix.star_apply]
  exact mo_meas_refl_integrable ν _ (hA y x)

/-- The symbol of the adjoint protocol is `u_ξ†`. -/
theorem mo_meas_adj_block {Y : Type*} [Fintype Y] (ν : Measure ℝ) (A : ℝ → Matrix Y Y ℂ)
    (ξ : ℝ) : moMeasBlock (moMeasRefl ν) (moMeasAdjMat A) ξ = star (moMeasBlock ν A ξ) := by
  ext x y
  simp only [moMeasBlock, moMeasAdjMat, Matrix.star_apply, Matrix.of_apply]
  exact mo_meas_refl_symbol ν (fun t => A t y x) ξ

/-- Entrywise adjoint identity:
`⟨∫ A_t(y,x) T_t φ dν, ψ⟩ = ⟨φ, ∫ conj(A_{−s}(y,x)) T_s ψ d(ν∘neg)⟩`. -/
theorem mo_meas_adj_entry {Y : Type*} (ν : Measure ℝ) [SFinite ν] (A : ℝ → Matrix Y Y ℂ)
    (hA : ∀ y x, Integrable (fun t => A t y x) ν) (φ ψ : MoWeightL2) (y x : Y) :
    inner ℂ (moMeasApply ν (fun t => A t y x) φ) ψ =
      inner ℂ φ (moMeasApply (moMeasRefl ν) (fun s => moMeasAdjMat A s x y) ψ) := by
  have : SFinite (moMeasRefl ν) := by unfold moMeasRefl; infer_instance
  rw [← inner_conj_symm φ, mo_meas_inner_one (moMeasRefl ν) ψ φ _
    (mo_meas_adj_integrable ν A hA x y), mo_meas_inner_one ν φ ψ _ (hA y x),
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  have hs : moMeasSymbol (moMeasRefl ν) (fun s => moMeasAdjMat A s x y) ξ =
      star (moMeasSymbol ν (fun t => A t y x) ξ) := by
    simp only [moMeasAdjMat, Matrix.star_apply]
    exact mo_meas_refl_symbol ν (fun t => A t y x) ξ
  beta_reduce
  rw [hs, star_star, map_mul, moL2Cross, moL2Cross, inner_conj_symm, starRingEnd_apply]

/-- **Adjoint of the measure protocol**: `U† = ∫ A_{−s}† ⊗ T_s d(ν∘neg)(s)`, i.e.
`Σ_y ⟨(UΦ)_y, Ψ_y⟩ = Σ_x ⟨Φ_x, (U'Ψ)_x⟩` with `U' = moMeasOp (moMeasRefl ν) (moMeasAdjMat A)`. -/
theorem mo_meas_op_adjoint {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (Φ Ψ : Y → MoWeightL2) :
    ∑ y, inner ℂ (moMeasOp ν A Φ y) (Ψ y) =
      ∑ x, inner ℂ (Φ x) (moMeasOp (moMeasRefl ν) (moMeasAdjMat A) Ψ x) := by
  simp only [moMeasOp, sum_inner, inner_sum]
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    mo_meas_adj_entry ν A hA (Φ x) (Ψ y) y x

/-- **Surjectivity**: `u_ξ` unitary for every `ξ` ⇒ `U = ∫ A_t ⊗ T_t dν(t)` is onto
`ℂ^Y ⊗ L²(ℝ)`; the preimage of `Ψ` is `U†Ψ`. -/
theorem mo_meas_op_surjective {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) :
    Function.Surjective (moMeasOp ν A) := by
  intro Ψ
  have : SFinite (moMeasRefl ν) := by unfold moMeasRefl; infer_instance
  set Φ := moMeasOp (moMeasRefl ν) (moMeasAdjMat A) Ψ with hΦ
  refine ⟨Φ, ?_⟩
  have hUnit' : ∀ ξ, moMeasBlock (moMeasRefl ν) (moMeasAdjMat A) ξ ∈
      Matrix.unitaryGroup Y ℂ := fun ξ => by
    rw [mo_meas_adj_block, Matrix.mem_unitaryGroup_iff', star_star]
    exact Matrix.mem_unitaryGroup_iff.1 (hUnit ξ)
  have hiso1 := mo_meas_op_isometry ν A hA hUnit Φ
  have hiso2 := mo_meas_op_isometry (moMeasRefl ν) (moMeasAdjMat A)
    (fun x y => mo_meas_adj_integrable ν A hA x y) hUnit' Ψ
  have hadj := mo_meas_op_adjoint ν A hA Φ Ψ
  rw [← hΦ] at hiso2 hadj
  have hre : ∑ y, RCLike.re (inner ℂ (moMeasOp ν A Φ y) (Ψ y)) = ∑ x, ‖Φ x‖ ^ 2 := by
    have h := congrArg RCLike.re hadj
    rw [map_sum, map_sum] at h
    rw [h]
    exact Finset.sum_congr rfl fun x _ => inner_self_eq_norm_sq (𝕜 := ℂ) (Φ x)
  have hzero : ∑ y, ‖moMeasOp ν A Φ y - Ψ y‖ ^ 2 = 0 := by
    simp only [norm_sub_sq (𝕜 := ℂ), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum]
    rw [hre, hiso1, hiso2]
    ring
  funext y
  have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by positivity)).1 hzero y
    (Finset.mem_univ y)
  rw [pow_eq_zero_iff two_ne_zero, norm_eq_zero, sub_eq_zero] at hy
  exact hy

/-- **`U` unitary**: `u_ξ` unitary for every `ξ` ⇒ `U` preserves `Σ_y ‖·‖²` and is onto. -/
theorem mo_meas_op_unitary {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hUnit : ∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) :
    (∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2) ∧
      Function.Surjective (moMeasOp ν A) :=
  ⟨mo_meas_op_isometry ν A hA hUnit, mo_meas_op_surjective ν A hA hUnit⟩

/-- Fourier-side Gram form of `U` without any unitarity assumption. -/
theorem mo_meas_op_inner_integral {Y : Type*} [Fintype Y] (ν : Measure ℝ) [SFinite ν]
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (Φ Ψ : Y → MoWeightL2) :
    ∑ y, inner ℂ (moMeasOp ν A Φ y) (moMeasOp ν A Ψ y) =
      ∫ ξ, ∑ y, ∑ x', ∑ x, moMeasGram ν A Φ Ψ y x' x ξ := by
  have hint := mo_meas_gram_integrable ν A hA Φ Ψ
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun x' _ =>
    integrable_finsetSum _ fun x _ => hint y x' x]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mo_meas_op_inner_entry ν A hA Φ Ψ y,
    integral_finsetSum _ fun x' _ => integrable_finsetSum _ fun x _ => hint y x' x]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [integral_finsetSum _ fun x _ => hint y x' x]

theorem mo_l2_cross_smul (c d : ℂ) (φ ψ : MoWeightL2) :
    moL2Cross (c • φ) (d • ψ) =ᵐ[volume] fun ξ => star c * d * moL2Cross φ ψ ξ := by
  have h1 := Lp.coeFn_smul c (𝓕 φ : MoWeightL2)
  have h2 := Lp.coeFn_smul d (𝓕 ψ : MoWeightL2)
  unfold moL2Cross
  rw [FourierSMul.fourier_smul, FourierSMul.fourier_smul]
  filter_upwards [h1, h2] with ξ h1 h2
  rw [h1, h2, Pi.smul_apply, Pi.smul_apply, inner_smul_left, inner_smul_right,
    starRingEnd_apply]
  ring

theorem mo_meas_defect_continuous {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) (c : Y → ℂ) :
    Continuous (moMeasDefect ν A c) := by
  unfold moMeasDefect
  refine continuous_finsetSum _ fun x' _ => continuous_finsetSum _ fun x _ =>
    continuous_const.mul ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.star_apply, moMeasBlock,
    Matrix.of_apply]
  exact (continuous_finsetSum _ fun y _ =>
    (mo_meas_symbol_continuous ν _ (hA y x')).star.mul
      (mo_meas_symbol_continuous ν _ (hA y x))).sub continuous_const

/-- On `Φ = c ⊗ φ`, preservation of `Σ_y ‖·‖²` gives `∫ |𝓕φ|² c†(u_ξ†u_ξ − 1)c dξ = 0`. -/
theorem mo_meas_defect_integral {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hIso : ∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2)
    (c : Y → ℂ) (φ : MoWeightL2) :
    ∫ ξ, moL2Cross φ φ ξ * moMeasDefect ν A c ξ = 0 := by
  set Φ : Y → MoWeightL2 := fun x => c x • φ with hΦ
  have hsm : ∀ᵐ ξ ∂volume, ∀ p : Y × Y,
      moL2Cross (Φ p.1) (Φ p.2) ξ = star (c p.1) * c p.2 * moL2Cross φ φ ξ :=
    eventually_all.2 fun p => mo_l2_cross_smul (c p.1) (c p.2) φ φ
  -- the two sides of the isometry identity on the Fourier side
  have hG : (fun ξ => ∑ y, ∑ x', ∑ x, moMeasGram ν A Φ Φ y x' x ξ) =ᵐ[volume]
      fun ξ => moL2Cross φ φ ξ * ∑ x', ∑ x, star (c x') * c x *
        (star (moMeasBlock ν A ξ) * moMeasBlock ν A ξ : Matrix Y Y ℂ) x' x := by
    filter_upwards [hsm] with ξ hξ
    simp only [Matrix.mul_apply, Matrix.star_apply, moMeasBlock, Matrix.of_apply, moMeasGram]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun x' _ => ?_
    refine Finset.sum_comm.trans ?_
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hξ (x', x)]
    ring
  have hN : (fun ξ => ∑ x, moL2Cross (Φ x) (Φ x) ξ) =ᵐ[volume]
      fun ξ => moL2Cross φ φ ξ * ∑ x, star (c x) * c x := by
    filter_upwards [hsm] with ξ hξ
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hξ (x, x)]
    ring
  have hintG : Integrable fun ξ => ∑ y, ∑ x', ∑ x, moMeasGram ν A Φ Φ y x' x ξ :=
    integrable_finsetSum _ fun y _ => integrable_finsetSum _ fun x' _ =>
      integrable_finsetSum _ fun x _ => mo_meas_gram_integrable ν A hA Φ Φ y x' x
  have hintN : Integrable fun ξ => ∑ x, moL2Cross (Φ x) (Φ x) ξ :=
    integrable_finsetSum _ fun x _ => mo_l2_cross_integrable _ _
  have hS : ∫ ξ, ∑ y, ∑ x', ∑ x, moMeasGram ν A Φ Φ y x' x ξ =
      ∫ ξ, ∑ x, moL2Cross (Φ x) (Φ x) ξ := by
    rw [← mo_meas_op_inner_integral ν A hA Φ Φ,
      integral_finsetSum _ fun x _ => mo_l2_cross_integrable _ _]
    simp only [mo_l2_cross_integral, inner_self_eq_norm_sq_to_K]
    exact_mod_cast hIso Φ
  have hdef : ∀ ξ, moL2Cross φ φ ξ * moMeasDefect ν A c ξ =
      moL2Cross φ φ ξ * ∑ x', ∑ x, star (c x') * c x *
        (star (moMeasBlock ν A ξ) * moMeasBlock ν A ξ : Matrix Y Y ℂ) x' x -
      moL2Cross φ φ ξ * ∑ x, star (c x) * c x := fun ξ => by
    rw [← mul_sub]
    congr 1
    simp only [moMeasDefect, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  simp_rw [hdef]
  rw [integral_sub (hintG.congr hG) (hintN.congr hN), ← integral_congr_ae hG,
    ← integral_congr_ae hN, hS, sub_self]

/-- The defect vanishes everywhere: test against `φ = 𝓕⁻¹ 1_K`, `K` compact. -/
theorem mo_meas_defect_eq_zero {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hIso : ∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2)
    (c : Y → ℂ) (ξ : ℝ) : moMeasDefect ν A c ξ = 0 := by
  have hq := mo_meas_defect_continuous ν A hA c
  have hK : ∀ K : Set ℝ, IsCompact K → ∫ ξ in K, moMeasDefect ν A c ξ = 0 := by
    intro K hKc
    set g : MoWeightL2 := indicatorConstLp 2 hKc.measurableSet hKc.measure_lt_top.ne (1 : ℂ)
    have hcross : moL2Cross (𝓕⁻ g) (𝓕⁻ g) =ᵐ[volume] K.indicator fun _ => (1 : ℂ) := by
      unfold moL2Cross
      rw [FourierInvPair.fourier_fourierInv_eq]
      filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := volume) (s := K)
        (hs := hKc.measurableSet) (hμs := hKc.measure_lt_top.ne) (c := (1 : ℂ))] with ξ hξ
      rw [hξ]
      by_cases hm : ξ ∈ K <;> simp [hm]
    rw [← integral_indicator hKc.measurableSet,
      ← mo_meas_defect_integral ν A hA hIso c (𝓕⁻ g)]
    refine integral_congr_ae ?_
    filter_upwards [hcross] with ξ hξ
    rw [hξ]
    by_cases hm : ξ ∈ K <;> simp [hm]
  have hae := ae_eq_zero_of_forall_setIntegral_isCompact_eq_zero' hq.locallyIntegrable hK
  exact congrFun ((hq.ae_eq_iff_eq volume continuous_zero).1 hae) ξ

/-- Polarisation: a complex matrix whose quadratic form `c† H c` vanishes for every `c` is 0. -/
theorem mo_matrix_eq_zero_of_quad {Y : Type*} [Fintype Y] [DecidableEq Y]
    (H : Matrix Y Y ℂ) (hQ : ∀ c : Y → ℂ, ∑ i, ∑ j, star (c i) * c j * H i j = 0) : H = 0 := by
  have h2 : ∀ (i j : Y) (a b : ℂ), ∑ k, ∑ l,
      star ((Pi.single i a + Pi.single j b : Y → ℂ) k) *
        (Pi.single i a + Pi.single j b : Y → ℂ) l * H k l =
      star a * a * H i i + star a * b * H i j + star b * a * H j i + star b * b * H j j := by
    intro i j a b
    simp only [Pi.add_apply, Pi.single_apply, star_add, apply_ite star, star_zero, add_mul,
      mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  ext i j
  have hii : ∀ k, H k k = 0 := fun k => by
    have h := hQ (Pi.single k 1 + Pi.single k 0)
    rw [h2] at h
    simpa using h
  have hp := hQ (Pi.single i 1 + Pi.single j 1)
  have hq := hQ (Pi.single i 1 + Pi.single j Complex.I)
  rw [h2] at hp hq
  simp only [star_one, one_mul, mul_one, Complex.star_def, Complex.conj_I, hii,
    mul_zero, add_zero, zero_add] at hp hq
  rw [Matrix.zero_apply]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (1 / 2 : ℂ) * hp - (Complex.I / 2) * hq + (H i j / 2) * hI
    - (H j i / 2) * hI

/-- **Converse**: if `U = ∫ A_t ⊗ T_t dν(t)` preserves `Σ_y ‖·‖²` on `ℂ^Y ⊗ L²(ℝ)`, then
`u_ξ = ∫ e^{−2πitξ} A_t dν(t)` is unitary for every `ξ`. -/
theorem mo_meas_unitary_of_isometry {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν)
    (hIso : ∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2) (ξ : ℝ) :
    moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have h := mo_matrix_eq_zero_of_quad _ fun c => mo_meas_defect_eq_zero ν A hA hIso c ξ
  exact sub_eq_zero.1 h

/-- **Equivalence**: `u_ξ` unitary for every `ξ` ⇔ `U` preserves `Σ_y ‖·‖²`. -/
theorem mo_meas_unitary_iff_isometry {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) :
    (∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) ↔
      ∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2 :=
  ⟨mo_meas_op_isometry ν A hA, mo_meas_unitary_of_isometry ν A hA⟩

/-- **Equivalence**: `u_ξ` unitary for every `ξ` ⇔ `U` is unitary (isometric and onto). -/
theorem mo_meas_unitary_iff {Y : Type*} [Fintype Y] [DecidableEq Y] (ν : Measure ℝ)
    [SFinite ν] (A : ℝ → Matrix Y Y ℂ) (hA : ∀ y x, Integrable (fun t => A t y x) ν) :
    (∀ ξ, moMeasBlock ν A ξ ∈ Matrix.unitaryGroup Y ℂ) ↔
      (∀ Φ : Y → MoWeightL2, ∑ y, ‖moMeasOp ν A Φ y‖ ^ 2 = ∑ x, ‖Φ x‖ ^ 2) ∧
        Function.Surjective (moMeasOp ν A) :=
  ⟨mo_meas_op_unitary ν A hA, fun h => mo_meas_unitary_of_isometry ν A hA h.1⟩

end MeasureUnitary

end Coelestis.Thermodynamics
