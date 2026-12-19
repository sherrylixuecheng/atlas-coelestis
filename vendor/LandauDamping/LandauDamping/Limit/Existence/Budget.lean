import LandauDamping.Limit.Existence.MomentIdent
import LandauDamping.Gevrey.Nonlinear.Constants

/-!
# P20b Layer I3, part 1 — collapsing the multi-index budget to a budget in the total order

Blueprint items 13–15, and the one lemma they exist for: the per-order constant of
`Limit/Existence/MomentRhs.lean` is bounded by

    Top · Ŝ(|β|) + Low(|β|) · Ŝ(|β| − 1) ,

with **`Top` independent of the order**. That order-independence is the whole content of blueprint
§0.3/§0.4's "one horizon serves every order": the recursion of
`Limit/Existence/BudgetRec.lean` can absorb any `Low(n)`, however fast it grows, but a smallness
condition `r · Top(n) ≤ 1/2` holding at every `n` for one `r` requires `Top` to be constant.

## Where the triangularity comes from, in one line each

* `Limit.sepsMomentEnv_le_of_order` (item 13) — the `γ = 0` term of the Leibniz sum has coefficient
  exactly `1` (`Nonlinear.multiChoose_self_zero`, `GaussianSymbol.SigmaConst_zero`), and every other
  term has `|γ| ≥ 1`, hence budget index `|β − γ| = |β| − |γ| ≤ |β| − 1`
  (`Limit.sum_sub_add_sum_of_le` — truncated `ℕ` subtraction is honest inside `Finset.Iic β`, and
  nowhere else).
* `Limit.dtSepsMomentEnv_le_of_order` (item 14) — the streaming coefficient
  `(1+T)ε⁻¹ + ⟨T⟩` multiplies item 13, and the remainder `|β| · R` is already at one order lower
  because `Limit.envBound_dtMoment_sepsMoment_lower` reads `R` only where the index descends.
* `Limit.regQuadMomentEnv_le_of_order` — item 13 again, at the *order-indexed* budget item 14
  produces. Two nested Leibniz sums, one collapse lemma, applied twice.

## Interval and regime

Every `d`, every `0 < ε`, every `0 ≤ T`, every `0 ≤ C_W`, every monotone nonnegative budget
`Ŝ : ℕ → ℝ`. The time `T` is in its **absolute** role throughout (blueprint §2); no base time and no
elapsed radius appears in this file — those enter only with the recursion of
`Limit/Existence/BudgetRec.lean`.

## Divergence from the blueprint's item text, disclosed

Item 14's `dtLowConst` is collected here as `((1+T)ε⁻¹ + ⟨T⟩ + n)·Γ_n` rather than the blueprint's
`((1+T)ε⁻¹+⟨T⟩)·Γ_n + n·(1 + Γ_n)`. The two differ only by which crude bound is taken for the
remainder's integer coefficient; `1 ≤ Γ_n` (`Nonlinear.one_le_GammaConst`) makes the present form
the smaller of the two, and nothing downstream needs sharpness. No source label is attached.

## Source

`IntakeTex/P08_*`: `eq:P08-Gamma` for `Nonlinear.GammaConst`, `eq:P08-symbol-pays` for the streaming
coefficient. The collapse itself is a construct of the existence proof and carries no source label.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The Leibniz collapse constant `Γ_m`, and its two facts -/

/-- **`Γ_m` dominates the whole Leibniz coefficient sum at every index of degree `≤ m`.**
`Nonlinear.GammaConst`'s definition as a `Finset.fold max`, read at the witness `γ`.

Faithfulness: exact (helper). -/
theorem le_gammaConst (d : ℕ) {m : ℕ} {γ : Fin d → ℕ} (hγ : ∑ j, γ j ≤ m) :
    ∑ δ ∈ Finset.Iic γ,
        ((Nonlinear.multiChoose γ δ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, δ j)
      ≤ Nonlinear.GammaConst d m :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨γ, mem_multiIndexLeDeg.mpr hγ, le_rfl⟩)

/-- **`Γ_m` is nondecreasing in `m`**, because `MultiIndex.multiIndexLeDeg d m` grows with `m` and
`Γ` is a `max` over it. Needed because the collapse reads `Γ` at `|β|` and at `|β| − 1`.

Faithfulness: exact (helper). -/
theorem gammaConst_mono (d : ℕ) : Monotone (Nonlinear.GammaConst d) := by
  intro m m' hm
  rw [Nonlinear.GammaConst]
  refine (Finset.fold_max_le _).mpr ⟨?_, fun γ hγ => ?_⟩
  · exact le_trans zero_le_one (Nonlinear.one_le_GammaConst d m')
  · exact le_gammaConst d (le_trans (mem_multiIndexLeDeg.mp hγ) hm)

/-! ## `sepsMomentEnv` at an order-indexed budget -/

/-- The Leibniz sum is monotone in the budget: every coefficient is nonnegative.

Faithfulness: exact (helper). -/
theorem sepsMomentEnv_mono (d : ℕ) (β : Fin d → ℕ) {S S' : (Fin d → ℕ) → ℝ}
    (hle : ∀ γ, S γ ≤ S' γ) : sepsMomentEnv d β S ≤ sepsMomentEnv d β S' := by
  classical
  rw [sepsMomentEnv, sepsMomentEnv]
  refine Finset.sum_le_sum fun γ _ => ?_
  refine mul_le_mul_of_nonneg_left (hle (β - γ)) ?_
  exact mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg _ _)

/-- **Blueprint item 13 — the triangular collapse of the Leibniz sum.**

    Λ(β, γ ↦ Ŝ(|γ|)) ≤ Ŝ(|β|) + Γ_{|β|}·Ŝ(|β| − 1) .

The `γ = 0` term has coefficient exactly `1` and budget index exactly `|β|`; every other term has
`|γ| ≥ 1`, so its budget index is at most `|β| − 1`, and the remaining coefficient sum is at most
`Γ_{|β|}`. **The coefficient of the top order is `1`, not `Γ`** — that is what the recursion
needs.

Faithfulness: exact (helper). -/
theorem sepsMomentEnv_le_of_order (d : ℕ) {Sh : ℕ → ℝ} (hmono : Monotone Sh)
    (hnn : ∀ n, 0 ≤ Sh n) (β : Fin d → ℕ) :
    sepsMomentEnv d β (fun γ => Sh (∑ j, γ j))
      ≤ Sh (∑ j, β j) + Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1) := by
  classical
  have hmem : (0 : Fin d → ℕ) ∈ Finset.Iic β := mem_Iic_pi.mpr fun j => Nat.zero_le _
  have hsplit : sepsMomentEnv d β (fun γ => Sh (∑ j, γ j))
      = (((Nonlinear.multiChoose β (0 : Fin d → ℕ) : ℕ) : ℝ)
            * GaussianSymbol.SigmaConst d (∑ j, (0 : Fin d → ℕ) j)
            * Sh (∑ j, (β - (0 : Fin d → ℕ) : Fin d → ℕ) j))
        + ∑ γ ∈ (Finset.Iic β).erase (0 : Fin d → ℕ),
            ((Nonlinear.multiChoose β γ : ℕ) : ℝ)
              * GaussianSymbol.SigmaConst d (∑ j, γ j)
              * Sh (∑ j, (β - γ : Fin d → ℕ) j) := by
    rw [sepsMomentEnv]
    exact (Finset.add_sum_erase _ _ hmem).symm
  have hzeroterm : ((Nonlinear.multiChoose β (0 : Fin d → ℕ) : ℕ) : ℝ)
        * GaussianSymbol.SigmaConst d (∑ j, (0 : Fin d → ℕ) j)
        * Sh (∑ j, (β - (0 : Fin d → ℕ) : Fin d → ℕ) j)
      = Sh (∑ j, β j) := by
    have h1 : Nonlinear.multiChoose β (0 : Fin d → ℕ) = 1 := by
      simp [Nonlinear.multiChoose]
    have h2 : (∑ j, (0 : Fin d → ℕ) j) = 0 := by simp
    have h3 : (β - (0 : Fin d → ℕ) : Fin d → ℕ) = β := by
      funext j
      exact Nat.sub_zero (β j)
    rw [h1, h2, h3, GaussianSymbol.SigmaConst_zero]
    push_cast
    ring
  have htail : ∑ γ ∈ (Finset.Iic β).erase (0 : Fin d → ℕ),
        ((Nonlinear.multiChoose β γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
          * Sh (∑ j, (β - γ : Fin d → ℕ) j)
      ≤ Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1) := by
    have hbd : ∀ γ ∈ (Finset.Iic β).erase (0 : Fin d → ℕ),
        ((Nonlinear.multiChoose β γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
              * Sh (∑ j, (β - γ : Fin d → ℕ) j)
          ≤ ((Nonlinear.multiChoose β γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
              * Sh ((∑ j, β j) - 1) := by
      intro γ hγ
      have hne : γ ≠ (0 : Fin d → ℕ) := (Finset.mem_erase.mp hγ).1
      have hle : ∀ j, γ j ≤ β j := mem_Iic_pi.mp (Finset.mem_erase.mp hγ).2
      have hpos : 1 ≤ ∑ j, γ j := by
        rcases Nat.eq_zero_or_pos (∑ j, γ j) with h | h
        · exact absurd (funext fun j => Finset.sum_eq_zero_iff.mp h j (Finset.mem_univ j)) hne
        · exact h
      have hsum := sum_sub_add_sum_of_le hle
      have hord : (∑ j, (β - γ : Fin d → ℕ) j) ≤ (∑ j, β j) - 1 := by omega
      refine mul_le_mul_of_nonneg_left (hmono hord) ?_
      exact mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg _ _)
    refine le_trans (Finset.sum_le_sum hbd) ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hnn _)
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_)
      (le_gammaConst d (le_refl (∑ j, β j)))
    intro γ _ _
    exact mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg _ _)
  rw [hsplit, hzeroterm]
  linarith

/-- The **crude** collapse: everything at the top order. Used for the one-step-lower parameter `R`,
where the index has already descended, so a `Γ`-sized top-order coefficient costs nothing.

Faithfulness: exact (helper). -/
theorem sepsMomentEnv_le_gamma (d : ℕ) {Sh : ℕ → ℝ} (hmono : Monotone Sh) (hnn : ∀ n, 0 ≤ Sh n)
    (β : Fin d → ℕ) :
    sepsMomentEnv d β (fun γ => Sh (∑ j, γ j))
      ≤ Nonlinear.GammaConst d (∑ j, β j) * Sh (∑ j, β j) := by
  classical
  have hbd : ∀ γ ∈ Finset.Iic β,
      ((Nonlinear.multiChoose β γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
            * Sh (∑ j, (β - γ : Fin d → ℕ) j)
        ≤ ((Nonlinear.multiChoose β γ : ℕ) : ℝ) * GaussianSymbol.SigmaConst d (∑ j, γ j)
            * Sh (∑ j, β j) := by
    intro γ _
    refine mul_le_mul_of_nonneg_left (hmono (Finset.sum_le_sum fun j _ => Nat.sub_le _ _)) ?_
    exact mul_nonneg (Nat.cast_nonneg _) (GaussianSymbol.SigmaConst_nonneg _ _)
  rw [sepsMomentEnv]
  refine le_trans (Finset.sum_le_sum hbd) ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (le_gammaConst d (le_refl (∑ j, β j))) (hnn _)

/-- **The canonical one-step-lower parameter.** At the indices where
`Limit.envBound_dtMoment_sepsMoment_lower` reads it — those with `γ i ≠ 0` — the index genuinely
descends, so the crude collapse lands on `Ŝ(|γ| − 1)`.

Faithfulness: exact (helper). -/
theorem sepsMomentEnv_sub_single_le (d : ℕ) {Sh : ℕ → ℝ} (hmono : Monotone Sh)
    (hnn : ∀ n, 0 ≤ Sh n) (γ : Fin d → ℕ) (i : Fin d) (hi : γ i ≠ 0) :
    sepsMomentEnv d (γ - Pi.single i 1) (fun δ => Sh (∑ j, δ j))
      ≤ Nonlinear.GammaConst d (∑ j, γ j) * Sh ((∑ j, γ j) - 1) := by
  classical
  have hle : ∀ j, (Pi.single i 1 : Fin d → ℕ) j ≤ γ j := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hj]
      exact Nat.zero_le _
  have hone : (∑ j, (Pi.single i 1 : Fin d → ℕ) j) = 1 := by
    simp
  have hsum := sum_sub_add_sum_of_le hle
  rw [hone] at hsum
  have hord : (∑ j, (γ - Pi.single i 1 : Fin d → ℕ) j) = (∑ j, γ j) - 1 := by omega
  refine le_trans (sepsMomentEnv_le_gamma d hmono hnn (γ - Pi.single i 1)) ?_
  rw [hord]
  exact mul_le_mul_of_nonneg_right (gammaConst_mono d (Nat.sub_le (∑ j, γ j) 1)) (hnn _)

/-! ## Items 14 and 15 — the two order-indexed constants -/

/-- The streaming coefficient, `(1+T)·ε⁻¹ + ⟨T⟩` — **absolute** role in `T` (blueprint §2). -/
def dtTopConst (T ε : ℝ) : ℝ := (1 + T) * ε⁻¹ + jbr T

theorem dtTopConst_nonneg {T ε : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) : 0 ≤ dtTopConst T ε := by
  have hεi : (0 : ℝ) ≤ ε⁻¹ := by positivity
  exact add_nonneg (mul_nonneg (by linarith) hεi) (jbr_pos T).le

/-- Item 14's collected lower-order coefficient for `𝒟ₜ S_ε`'s moment envelope. -/
def dtLowConst (d : ℕ) (T ε : ℝ) (n : ℕ) : ℝ :=
  (dtTopConst T ε + (n : ℝ)) * Nonlinear.GammaConst d n

theorem dtLowConst_nonneg (d : ℕ) {T ε : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (n : ℕ) :
    0 ≤ dtLowConst d T ε n := by
  have h1 : (0 : ℝ) ≤ dtTopConst T ε + (n : ℝ) :=
    add_nonneg (dtTopConst_nonneg hε hT) (Nat.cast_nonneg _)
  exact mul_nonneg h1 (le_trans zero_le_one (Nonlinear.one_le_GammaConst d n))

theorem dtLowConst_mono (d : ℕ) {T ε : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) :
    Monotone (dtLowConst d T ε) := by
  intro n m hnm
  have hc : ((n : ℕ) : ℝ) ≤ ((m : ℕ) : ℝ) := Nat.cast_le.mpr hnm
  refine mul_le_mul (by linarith) (gammaConst_mono d hnm)
    (le_trans zero_le_one (Nonlinear.one_le_GammaConst d n)) ?_
  exact add_nonneg (dtTopConst_nonneg hε hT) (Nat.cast_nonneg _)

/-- **Blueprint item 14 — the `𝒟ₜ S_ε` moment envelope, collapsed to the total order**, at the
canonical one-step-lower parameter. Triangular: the top-order coefficient is
`Limit.dtTopConst`, which does not depend on the order.

Faithfulness: exact (helper). -/
theorem dtSepsMomentEnv_le_of_order (d : ℕ) {T ε : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) {Sh : ℕ → ℝ}
    (hmono : Monotone Sh) (hnn : ∀ n, 0 ≤ Sh n) (β : Fin d → ℕ) :
    dtSepsMomentEnv d T ε β (fun γ => Sh (∑ j, γ j))
        (Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1))
      ≤ dtTopConst T ε * Sh (∑ j, β j)
        + dtLowConst d T ε (∑ j, β j) * Sh ((∑ j, β j) - 1) := by
  have hK : (0 : ℝ) ≤ dtTopConst T ε := dtTopConst_nonneg hε hT
  have hstep := sepsMomentEnv_le_of_order d hmono hnn β
  have hmul : dtTopConst T ε * sepsMomentEnv d β (fun γ => Sh (∑ j, γ j))
      ≤ dtTopConst T ε
          * (Sh (∑ j, β j) + Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1)) :=
    mul_le_mul_of_nonneg_left hstep hK
  -- **Keep `dtTopConst` folded on both sides.** `dtSepsMomentEnv`'s definition spells the streaming
  -- coefficient out, so unfolding it here would leave `linarith` with two unrelated atoms.
  have hunfold : dtSepsMomentEnv d T ε β (fun γ => Sh (∑ j, γ j))
        (Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1))
      = dtTopConst T ε * sepsMomentEnv d β (fun γ => Sh (∑ j, γ j))
        + ((∑ i, β i : ℕ) : ℝ)
            * (Nonlinear.GammaConst d (∑ j, β j) * Sh ((∑ j, β j) - 1)) := rfl
  rw [hunfold, dtLowConst]
  nlinarith [hmul, hnn ((∑ j, β j) - 1),
    le_trans zero_le_one (Nonlinear.one_le_GammaConst d (∑ j, β j))]

/-- The collected lower-order coefficient of the **quadratic term** at order `n`: item 14's
`dtLowConst` from the outer Leibniz sum's `γ = 0` term, plus `Γ_n` times item 14 read one order
lower. -/
def quadLowConst (d : ℕ) (T ε : ℝ) (n : ℕ) : ℝ :=
  dtLowConst d T ε n
    + Nonlinear.GammaConst d n * (dtTopConst T ε + dtLowConst d T ε (n - 1))

theorem quadLowConst_nonneg (d : ℕ) {T ε : ℝ} (hε : 0 < ε) (hT : 0 ≤ T) (n : ℕ) :
    0 ≤ quadLowConst d T ε n := by
  refine add_nonneg (dtLowConst_nonneg d hε hT n) (mul_nonneg ?_ ?_)
  · exact le_trans zero_le_one (Nonlinear.one_le_GammaConst d n)
  · exact add_nonneg (dtTopConst_nonneg hε hT) (dtLowConst_nonneg d hε hT (n - 1))

/-! ## The master collapse: the quadratic term's per-order constant -/

/-- **The quadratic term's envelope constant, collapsed to the total order.**

    Q(β; M, γ ↦ B(|γ|)) ≤ Σ_ε(q0,T)·C_W·M·[ ((1+T)ε⁻¹+⟨T⟩)·B(|β|) + quadLow(|β|)·B(|β|−1) ] .

Two nested Leibniz sums, collapsed by item 13 twice: once inside `dtSepsMomentEnv` (item 14) and
once on the outer `sepsMomentEnv`, whose budget is then the order-indexed function item 14 produces.
**The top-order coefficient is `Σ_ε·C_W·M·((1+T)ε⁻¹+⟨T⟩)`, independent of the order** — blueprint
§0.4.

Faithfulness: exact (helper). -/
theorem regQuadMomentEnv_le_of_order (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W M : ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hM : 0 ≤ M) {B : ℕ → ℝ} (hmono : Monotone B)
    (hnn : ∀ n, 0 ≤ B n) (β : Fin d → ℕ) :
    regQuadMomentEnv d hε q0 T C_W M (fun γ => B (∑ j, γ j))
        (fun γ => Nonlinear.GammaConst d (∑ j, γ j) * B ((∑ j, γ j) - 1)) β
      ≤ shearEnvConst d hε q0 T * (C_W * M * dtTopConst T ε) * B (∑ j, β j)
        + shearEnvConst d hε q0 T * (C_W * M * quadLowConst d T ε (∑ j, β j))
            * B ((∑ j, β j) - 1) := by
  classical
  have hE : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hEM : (0 : ℝ) ≤ shearEnvConst d hε q0 T * (C_W * M) := mul_nonneg hE (mul_nonneg hCW hM)
  have hK : (0 : ℝ) ≤ dtTopConst T ε := dtTopConst_nonneg hε hT
  -- the order-indexed budget item 14 produces for the outer Leibniz sum
  set V : ℕ → ℝ := fun n =>
    shearEnvConst d hε q0 T * (C_W * M) * (dtTopConst T ε * B n + dtLowConst d T ε n * B (n - 1))
    with hV
  -- **Use this, never `rw [hV]`.** `rw [hV]` leaves a beta-redex `(fun n => …) m`, which
  -- `linarith`/`nlinarith` treat as an opaque atom; the pointwise form is already reduced.
  have hVapp : ∀ n : ℕ, V n = shearEnvConst d hε q0 T * (C_W * M)
      * (dtTopConst T ε * B n + dtLowConst d T ε n * B (n - 1)) := fun n => by rw [hV]
  have hVnn : ∀ n, 0 ≤ V n := by
    intro n
    rw [hVapp]
    refine mul_nonneg hEM (add_nonneg (mul_nonneg hK (hnn n)) ?_)
    exact mul_nonneg (dtLowConst_nonneg d hε hT n) (hnn _)
  have hVmono : Monotone V := by
    intro n m hnm
    rw [hVapp, hVapp]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hEM
    · exact mul_le_mul_of_nonneg_left (hmono hnm) hK
    · exact mul_le_mul (dtLowConst_mono d hε hT hnm) (hmono (Nat.sub_le_sub_right hnm 1))
        (hnn _) (dtLowConst_nonneg d hε hT m)
  -- each summand of the outer sum is bounded by the order-indexed budget
  have hbudget : ∀ γ : Fin d → ℕ,
      shearEnvConst d hε q0 T
          * (C_W * M * dtSepsMomentEnv d T ε γ (fun δ => B (∑ j, δ j))
              (Nonlinear.GammaConst d (∑ j, γ j) * B ((∑ j, γ j) - 1)))
        ≤ V (∑ j, γ j) := by
    intro γ
    have h := dtSepsMomentEnv_le_of_order d hε hT hmono hnn γ
    rw [hVapp]
    nlinarith [mul_le_mul_of_nonneg_left h hEM]
  -- the outer collapse, at that budget
  have houter : sepsMomentEnv d β (fun γ => V (∑ j, γ j))
      ≤ V (∑ j, β j) + Nonlinear.GammaConst d (∑ j, β j) * V ((∑ j, β j) - 1) :=
    sepsMomentEnv_le_of_order d hVmono hVnn β
  have hmid : regQuadMomentEnv d hε q0 T C_W M (fun γ => B (∑ j, γ j))
        (fun γ => Nonlinear.GammaConst d (∑ j, γ j) * B ((∑ j, γ j) - 1)) β
      ≤ sepsMomentEnv d β (fun γ => V (∑ j, γ j)) := by
    rw [regQuadMomentEnv]
    exact sepsMomentEnv_mono d β hbudget
  -- **The single product that closes it.** The two sides differ by exactly
  -- `Σ_ε·C_W·M · Γ_n · Low(n−1) · (B(n−1) − B(n−2))`, a degree-four product of nonneg factors —
  -- past what `nlinarith` pairs on its own, so it is supplied as one hint and the rest is linear.
  refine le_trans hmid (le_trans houter ?_)
  have hG : (0 : ℝ) ≤ Nonlinear.GammaConst d (∑ j, β j) :=
    le_trans zero_le_one (Nonlinear.one_le_GammaConst d _)
  have hstep : B ((∑ j, β j) - 1 - 1) ≤ B ((∑ j, β j) - 1) := hmono (Nat.sub_le _ _)
  have hL : (0 : ℝ) ≤ dtLowConst d T ε ((∑ j, β j) - 1) := dtLowConst_nonneg d hε hT _
  have hprod : (0 : ℝ) ≤ shearEnvConst d hε q0 T * (C_W * M)
      * Nonlinear.GammaConst d (∑ j, β j)
      * (dtLowConst d T ε ((∑ j, β j) - 1)
          * (B ((∑ j, β j) - 1) - B ((∑ j, β j) - 1 - 1))) :=
    mul_nonneg (mul_nonneg hEM hG) (mul_nonneg hL (by linarith))
  simp only [hVapp, quadLowConst]
  linarith [hprod]

/-! ## Item 15 — the two coefficients of the whole right-hand side -/

/-- **Blueprint item 15 — the coefficient of `Ŝ(n)`, and it does not depend on `n`.**

    Top = Σ_ε(q0,T)·C_W·S_0·((1+T)·ε⁻¹ + ⟨T⟩) .

§0.4: the extra `⟨T⟩` against the landed order-`0` constant `Limit.rhsEnvConst` is the price of
`Limit.abs_dtSymbol_mul_abs_sepsDerivSymbol_le`'s `γ ≠ 0` branch (`eq:P08-symbol-pays`), invisible
at order zero. It is what makes `htop` a genuinely new smallness condition — **one** condition,
uniform in the order.

Faithfulness: exact (a definition). -/
def rhsMomentTop (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W S0 : ℝ) : ℝ :=
  shearEnvConst d hε q0 T * (C_W * S0 * dtTopConst T ε)

theorem rhsMomentTop_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ} (hT : 0 ≤ T)
    (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) : 0 ≤ rhsMomentTop d hε q0 T C_W S0 :=
  mul_nonneg (shearEnvConst_nonneg d hε q0 T)
    (mul_nonneg (mul_nonneg hCW hS0) (dtTopConst_nonneg hε hT))

/-- The streaming coefficient grows with the **absolute** horizon. Both summands do:
`(1 + t)·ε⁻¹` visibly, and `⟨t⟩` by `Limit.jbr_le_jbr_of_abs_le`.

Faithfulness: exact (helper). -/
theorem dtTopConst_le_of_le {ε t T : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (htT : t ≤ T) :
    dtTopConst t ε ≤ dtTopConst T ε := by
  have hεi : (0 : ℝ) ≤ ε⁻¹ := by positivity
  have h1 : (1 + t) * ε⁻¹ ≤ (1 + T) * ε⁻¹ := mul_le_mul_of_nonneg_right (by linarith) hεi
  have h2 : jbr t ≤ jbr T := jbr_le_jbr_of_abs_le (by rwa [abs_of_nonneg ht])
  rw [dtTopConst, dtTopConst]
  linarith

/-- **`Limit.rhsMomentTop` grows with the absolute horizon.**

Needed only by the base-time-`0` inhabitation corollary (`Limit.exists_picardSetupHi_zero`), which
pins the absolute horizon *equal to* the window radius and therefore has to coarsen the constants
from `T = 1`; the base-point-uniform statement `Limit.exists_picardSetupHi` evaluates them at the
ambient `T` and needs no monotonicity at all (blueprint item 25, re-issue note).

Faithfulness: exact (helper). -/
theorem rhsMomentTop_le_of_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 t T C_W S0 : ℝ} (hq0 : 0 ≤ q0)
    (ht : 0 ≤ t) (htT : t ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) :
    rhsMomentTop d hε q0 t C_W S0 ≤ rhsMomentTop d hε q0 T C_W S0 := by
  have hSig : shearEnvConst d hε q0 t ≤ shearEnvConst d hε q0 T :=
    shearEnvConst_le_of_abs_le d hε hq0 (by rwa [abs_of_nonneg ht])
  have hSig0 : (0 : ℝ) ≤ shearEnvConst d hε q0 t := shearEnvConst_nonneg d hε q0 t
  have hK : dtTopConst t ε ≤ dtTopConst T ε := dtTopConst_le_of_le hε ht htT
  have hK0 : (0 : ℝ) ≤ dtTopConst t ε := dtTopConst_nonneg hε ht
  have hKT0 : (0 : ℝ) ≤ dtTopConst T ε := dtTopConst_nonneg hε (le_trans ht htT)
  have hCS : (0 : ℝ) ≤ C_W * S0 := mul_nonneg hCW hS0
  rw [rhsMomentTop, rhsMomentTop]
  refine mul_le_mul hSig (mul_le_mul_of_nonneg_left hK hCS) (mul_nonneg hCS hK0) ?_
  exact shearEnvConst_nonneg d hε q0 T

/-- **Blueprint item 15 — the collected coefficient of `Ŝ(n − 1)`.** The background term (a constant
in the budget, absorbed against `1 ≤ Ŝ(n − 1)`) plus the quadratic term's lower-order coefficient.
Grows with `n`; the recursion of `Limit/Existence/BudgetRec.lean` absorbs that growth.

Faithfulness: exact (a definition). -/
def rhsMomentLow (d : ℕ) {ε : ℝ} (hε : 0 < ε) (q0 T C_W S0 : ℝ) (Sf0 : ℕ → ℝ) (n : ℕ) : ℝ :=
  shearEnvConst d hε q0 T * (C_W * S0 * ((1 + (n : ℝ)) * Sf0 n))
    + shearEnvConst d hε q0 T * (C_W * S0 * quadLowConst d T ε n)

/-- The quadratic term's lower-order coefficient grows with the **absolute** horizon: both of its
summands are built from `Limit.dtTopConst`, which does (`Limit.dtTopConst_le_of_le`), and from
`Nonlinear.GammaConst`, which does not depend on the horizon at all.

Faithfulness: exact (helper). -/
theorem quadLowConst_le_of_le (d : ℕ) {ε t T : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (htT : t ≤ T)
    (n : ℕ) : quadLowConst d t ε n ≤ quadLowConst d T ε n := by
  have hK : dtTopConst t ε ≤ dtTopConst T ε := dtTopConst_le_of_le hε ht htT
  have hG : (1 : ℝ) ≤ Nonlinear.GammaConst d n := Nonlinear.one_le_GammaConst d n
  have hGn : (1 : ℝ) ≤ Nonlinear.GammaConst d (n - 1) := Nonlinear.one_le_GammaConst d (n - 1)
  have hlow : dtLowConst d t ε n ≤ dtLowConst d T ε n := by
    rw [dtLowConst, dtLowConst]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hlow' : dtLowConst d t ε (n - 1) ≤ dtLowConst d T ε (n - 1) := by
    rw [dtLowConst, dtLowConst]
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [quadLowConst, quadLowConst]
  have hinner : dtTopConst t ε + dtLowConst d t ε (n - 1)
      ≤ dtTopConst T ε + dtLowConst d T ε (n - 1) := by linarith
  have hmul : Nonlinear.GammaConst d n * (dtTopConst t ε + dtLowConst d t ε (n - 1))
      ≤ Nonlinear.GammaConst d n * (dtTopConst T ε + dtLowConst d T ε (n - 1)) :=
    mul_le_mul_of_nonneg_left hinner (by linarith)
  linarith

/-- **`Limit.rhsMomentLow` grows with the absolute horizon.** Same role as
`Limit.rhsMomentTop_le_of_le`, and needed by the same single caller: the base-time-`0` inhabitation
corollary, which pins the horizon equal to the window radius and coarsens from `T = 1`.

Faithfulness: exact (helper). -/
theorem rhsMomentLow_le_of_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 t T C_W S0 : ℝ} {Sf0 : ℕ → ℝ}
    (hq0 : 0 ≤ q0) (ht : 0 ≤ t) (htT : t ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0)
    (hSf0 : ∀ n, 0 ≤ Sf0 n) (n : ℕ) :
    rhsMomentLow d hε q0 t C_W S0 Sf0 n ≤ rhsMomentLow d hε q0 T C_W S0 Sf0 n := by
  have hSig : shearEnvConst d hε q0 t ≤ shearEnvConst d hε q0 T :=
    shearEnvConst_le_of_abs_le d hε hq0 (by rwa [abs_of_nonneg ht])
  have hSig0 : (0 : ℝ) ≤ shearEnvConst d hε q0 t := shearEnvConst_nonneg d hε q0 t
  have hSigT0 : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hCS : (0 : ℝ) ≤ C_W * S0 := mul_nonneg hCW hS0
  have hbg : (0 : ℝ) ≤ C_W * S0 * ((1 + (n : ℝ)) * Sf0 n) := by
    have h1 : (0 : ℝ) ≤ 1 + (n : ℝ) := by positivity
    exact mul_nonneg hCS (mul_nonneg h1 (hSf0 n))
  have hq : quadLowConst d t ε n ≤ quadLowConst d T ε n := quadLowConst_le_of_le d hε ht htT n
  have hq0' : (0 : ℝ) ≤ quadLowConst d t ε n := quadLowConst_nonneg d hε ht n
  have h1 : shearEnvConst d hε q0 t * (C_W * S0 * ((1 + (n : ℝ)) * Sf0 n))
      ≤ shearEnvConst d hε q0 T * (C_W * S0 * ((1 + (n : ℝ)) * Sf0 n)) :=
    mul_le_mul_of_nonneg_right hSig hbg
  have h2 : shearEnvConst d hε q0 t * (C_W * S0 * quadLowConst d t ε n)
      ≤ shearEnvConst d hε q0 T * (C_W * S0 * quadLowConst d T ε n) :=
    mul_le_mul hSig (mul_le_mul_of_nonneg_left hq hCS) (mul_nonneg hCS hq0') hSigT0
  rw [rhsMomentLow, rhsMomentLow]
  linarith

theorem rhsMomentLow_nonneg (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ} {Sf0 : ℕ → ℝ}
    (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hSf0 : ∀ n, 0 ≤ Sf0 n) (n : ℕ) :
    0 ≤ rhsMomentLow d hε q0 T C_W S0 Sf0 n := by
  have hE : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have h1 : (0 : ℝ) ≤ 1 + (n : ℝ) := by positivity
  refine add_nonneg (mul_nonneg hE (mul_nonneg (mul_nonneg hCW hS0) (mul_nonneg h1 (hSf0 n)))) ?_
  exact mul_nonneg hE (mul_nonneg (mul_nonneg hCW hS0) (quadLowConst_nonneg d hε hT n))

/-- **The collapse of the whole per-order constant** — what the graded ball estimate consumes:

    C_rhs(β) ≤ Top · Ŝ(|β|) + Low(|β|) · Ŝ(|β| − 1) .

The background term carries no budget at all, so it is absorbed against `1 ≤ Ŝ(|β| − 1)`; that is
the only place the hypothesis `1 ≤ Ŝ 0` is spent, and it is what item 25 supplies by taking the ball
radius `S_in(0) + 1`.

Faithfulness: exact (helper). -/
theorem rhsMomentEnvConst_le_of_order (d : ℕ) {ε : ℝ} (hε : 0 < ε) {q0 T C_W S0 : ℝ}
    {Sf0 Sh : ℕ → ℝ} (hT : 0 ≤ T) (hCW : 0 ≤ C_W) (hS0 : 0 ≤ S0) (hSf0 : ∀ n, 0 ≤ Sf0 n)
    (hmono : Monotone Sh) (hnn : ∀ n, 0 ≤ Sh n) (hone : 1 ≤ Sh 0) (β : Fin d → ℕ) :
    rhsMomentEnvConst d hε q0 T C_W S0 Sf0 (fun γ => Sh (∑ j, γ j))
        (fun γ => Nonlinear.GammaConst d (∑ j, γ j) * Sh ((∑ j, γ j) - 1)) β
      ≤ rhsMomentTop d hε q0 T C_W S0 * Sh (∑ j, β j)
        + rhsMomentLow d hε q0 T C_W S0 Sf0 (∑ j, β j) * Sh ((∑ j, β j) - 1) := by
  have hE : (0 : ℝ) ≤ shearEnvConst d hε q0 T := shearEnvConst_nonneg d hε q0 T
  have hquad := regQuadMomentEnv_le_of_order d hε (q0 := q0) hT hCW hS0 hmono hnn β
  have hSone : 1 ≤ Sh ((∑ j, β j) - 1) := le_trans hone (hmono (Nat.zero_le _))
  have hbgnn : (0 : ℝ) ≤ shearEnvConst d hε q0 T
      * (C_W * S0 * ((1 + ((∑ j, β j : ℕ) : ℝ)) * Sf0 (∑ j, β j))) := by
    have h1 : (0 : ℝ) ≤ 1 + ((∑ j, β j : ℕ) : ℝ) := by positivity
    exact mul_nonneg hE (mul_nonneg (mul_nonneg hCW hS0) (mul_nonneg h1 (hSf0 _)))
  rw [rhsMomentEnvConst, rhsMomentTop, rhsMomentLow]
  nlinarith [hquad, hbgnn, hSone]

end

end Limit

end LandauDamping
