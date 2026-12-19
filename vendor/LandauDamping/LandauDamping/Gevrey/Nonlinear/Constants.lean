import Mathlib
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.LatticeSum
import LandauDamping.Base.MultiIndex
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SymbolConstants
import LandauDamping.Gevrey.Nonlinear.Regions

/-!
# P08 slice 2 — every constant of `eq:P08-Csharp` and `eq:P08-M`, in closed form

`thm:P08-main`'s two constants `C_♯` and `C_♭` are **explicit**: no existential, no absorbed
factor, and — the point of `rem:P08-quantifiers` — no dependence on `ε`, `T`, `t`, `α`, `λ`, `f_ε`
or `ρ_ε`. This module realizes that mechanically: the signature of `Csharp`/`Cflat` is literally
`(d m : ℕ) (s σ C_W : ℝ)`, so every forbidden dependency is **type-level absent**.

Each constant is a named `def` with its own positivity or lower-bound lemma, per the repo's
constants discipline.

## The multi-index index sets

`N_m` counts `{α : |α| ≤ m}`, and `Γ_m`, `Ω_m` are maxima over the same set. The blueprint spells
these with `Finset.univ.filter`, which does not typecheck (`Fin d → ℕ` is not a `Fintype`); the
repo's own `MultiIndex.multiIndexLeDeg d m` is the same finite set and is used instead, with
`Finset.Nat.antidiagonalTuple d n` for the exact-degree slices. The maxima are
`Finset.fold max 0`, which is total: it needs no nonemptiness side condition, and since every
summand is nonnegative it agrees with the source's `max` wherever the source's `max` is defined.

## `eq:P08-Sigma` is **not** here

`Σ^{(n)}` and `μ_n` used to be defined in this module and are no longer: they are statements about
`FieldTrace.sepsSymbol`'s derivatives rather than about the commutator, so they left with
`lem:P08-sigma-deriv` for the P04 field-trace layer (`PROM-P08-sigmaderiv`, the source's own flag
F4). They are `GaussianSymbol.muConst` and `GaussianSymbol.SigmaConst` in
`Base/FieldTrace/FiberSobolev/SymbolDeriv/SymbolConstants.lean`, and `κ_β` is
`Hermite.hermiteSupConst` beside them; `Γ_m` and `Ω_m` below consume `SigmaConst` from there. What
this module still owns is every constant of `eq:P08-Csharp` and `eq:P08-M`, which are the packet's.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-q` (`q`, `S_q`), `eq:P08-Nm`,
`eq:P08-Gamma`, `eq:P08-Omega`, `eq:P08-M`, `eq:P08-Csharp`.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier MultiIndex GaussianSymbol

/-! ## `eq:P08-q` — the summability order `q` and the lattice constant `S_q` -/

/-- **`eq:P08-q`, the order `q`.** The source takes any `q` with `2q > d`; the canonical choice is
`q = ⌊d/2⌋ + 1`, which is the least integer strictly above `d/2`. -/
def qOrder (d : ℕ) : ℕ := d / 2 + 1

/-- **`2q > d`**, in the spelling `(d:ℝ)/2 < q` that every `AnalysisBase` trilinear hypothesis
uses. This is the bridge from `qOrder` to `latticeBracketConst`'s summability threshold. -/
theorem qOrder_gt_half (d : ℕ) : (d : ℝ) / 2 < (qOrder d : ℝ) := by
  have h : d < 2 * (d / 2) + 2 := by omega
  have h' : (d : ℝ) < 2 * ((d / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h
  rw [qOrder]
  push_cast
  linarith

/-- **`eq:P08-q`, the constant `S_q`.** `S_q = (∑_{ℓ ∈ ℤ^d} ⟨ℓ⟩^{−2q})^{1/2}`, the sum over **all**
of `ℤ^d` exactly as `eq:P08-q` writes it — this is `AnalysisBase`'s `latticeBracketConst d q` on the
nose, at `q = qOrder d`. -/
noncomputable def Sq (d : ℕ) : ℝ := latticeBracketConst d (qOrder d : ℝ)

theorem Sq_pos (d : ℕ) : 0 < Sq d := latticeBracketConst_pos (qOrder_gt_half d)

/-! ## `eq:P08-Nm` — the number of multi-indices -/

/-- **`eq:P08-Nm`.** `N_m = #{α ∈ ℕ^d : |α| ≤ m}`.

The closed form `binom(m+d, d)` is **not** proved (blueprint item 15's fallback, risk 7):
`thm:P08-main` uses only that `N_m` counts the index set, which is what `Nm_pos` and
`Dfun1_sq_le`-style Cauchy–Schwarz consume. -/
noncomputable def Nm (d m : ℕ) : ℕ := (multiIndexLeDeg d m).card

theorem Nm_pos (d m : ℕ) : 0 < Nm d m := by
  refine Finset.card_pos.mpr ⟨fun _ => 0, ?_⟩
  exact mem_multiIndexLeDeg.mpr (by simp)

/-! ## `eq:P08-Gamma` and `eq:P08-Omega` — the velocity-moment bookkeeping constants -/

/-- The multi-index binomial coefficient `C(γ, β) = ∏_j C(γ_j, β_j)`. -/
def multiChoose {d : ℕ} (γ β : Fin d → ℕ) : ℕ := ∏ j, Nat.choose (γ j) (β j)

@[simp]
theorem multiChoose_self_zero {d : ℕ} (γ : Fin d → ℕ) : multiChoose γ (fun _ => 0) = 1 := by
  simp [multiChoose]

/-- **`eq:P08-Gamma`.** `Γ_m = max_{|γ| ≤ m} ∑_{β ≤ γ} C(γ,β)·Σ^{(|β|)}`, the constant that absorbs
the whole velocity-moment expansion of `lem:P08-vSeps-norm`. -/
noncomputable def GammaConst (d m : ℕ) : ℝ :=
  (multiIndexLeDeg d m).fold max 0 fun γ =>
    ∑ β ∈ Finset.Iic γ, (multiChoose γ β : ℝ) * SigmaConst d (∑ j, β j)

/-- **`1 ≤ Γ_m`.** From the `β = 0` term of the `γ = 0` bracket: `C(0,0) = 1` and `Σ^{(0)} = 1`. -/
theorem one_le_GammaConst (d m : ℕ) : 1 ≤ GammaConst d m := by
  refine (Finset.le_fold_max _).mpr (Or.inr ⟨fun _ => 0, mem_multiIndexLeDeg.mpr (by simp), ?_⟩)
  have hIic : Finset.Iic (fun _ => 0 : Fin d → ℕ) = {fun _ => 0} := by
    ext β
    simp only [Finset.mem_Iic, Finset.mem_singleton, Pi.le_def]
    constructor
    · intro h
      funext j
      exact Nat.le_zero.mp (h j)
    · intro h j
      simp [h]
  rw [hIic, Finset.sum_singleton, multiChoose_self_zero]
  have hsum : ∑ _j : Fin d, (0 : ℕ) = 0 := by simp
  rw [hsum, SigmaConst_zero]
  norm_num

theorem GammaConst_pos (d m : ℕ) : 0 < GammaConst d m :=
  lt_of_lt_of_le zero_lt_one (one_le_GammaConst d m)

/-- **`eq:P08-Omega`.**
`Ω_m = max_{|α| ≤ m} [ |α| + ∑_{0 ≠ β ≤ α} C(α,β)·Σ^{(|β|)}·(2+|α|+|α−β|) ]`.

The factor `(2 + |α| + |α−β|)` is `(1 + |α−β|) + (1 + |α|)`, i.e. the `S^out` and `S^in` weights of
`lem:P08-S` added. `Ω_0 = 0` because the `β`-sum is empty and `|α| = 0`, which is what makes
`C_♯ = M₁` at `m = 0`. -/
noncomputable def OmegaConst (d m : ℕ) : ℝ :=
  (multiIndexLeDeg d m).fold max 0 fun α =>
    (∑ j, α j : ℝ)
      + ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
          (multiChoose α β : ℝ) * SigmaConst d (∑ j, β j)
            * (2 + (∑ j, α j : ℝ) + (∑ j, (α j - β j) : ℝ))

theorem OmegaConst_nonneg (d m : ℕ) : 0 ≤ OmegaConst d m :=
  (Finset.le_fold_max _).mpr (Or.inl le_rfl)

/-- **`Ω_0 = 0`.** The only multi-index of degree `≤ 0` is `α = 0`, where `|α| = 0` and the
punctured `β`-sum is empty. -/
theorem OmegaConst_zero (d : ℕ) : OmegaConst d 0 = 0 := by
  have hset : multiIndexLeDeg d 0 = {fun _ => 0} := by
    ext α
    simp only [mem_multiIndexLeDeg, Finset.mem_singleton, Nat.le_zero]
    constructor
    · intro h
      funext j
      have := (Finset.sum_eq_zero_iff (f := α) (s := Finset.univ)).mp h j (Finset.mem_univ j)
      simpa using this
    · intro h
      subst h
      simp
  have hIic : Finset.Iic (fun _ => 0 : Fin d → ℕ) = {fun _ => 0} := by
    ext β
    simp only [Finset.mem_Iic, Finset.mem_singleton, Pi.le_def]
    constructor
    · intro h
      funext j
      exact Nat.le_zero.mp (h j)
    · intro h j
      simp [h]
  rw [OmegaConst, hset, Finset.fold_singleton, hIic, Finset.erase_singleton]
  simp

/-! ## `eq:P08-M` and `eq:P08-Csharp` — the constants of the main theorem -/

/-- **`eq:P08-M`, the constant `M₁`.** `M₁ = √2·S_q·C_W·(9^{σ+1} + 8 + C_{s,σ})`: exactly the
three summands `T2 + T3 + T4` of `cor:P08-maincomm` contribute. -/
noncomputable def M1 (d : ℕ) (s σ C_W : ℝ) : ℝ :=
  Real.sqrt 2 * Sq d * C_W * (9 ^ (σ + 1) + 8 + profileDerivConst s σ)

/-- **`eq:P08-M`, the constant `M₂`.** `M₂ = (8√2/7)·S_q·C_W·C_{s,σ}`, the `λ`-carrying piece of
`T4`; the `8/7` is `lem:P08-split-s`'s constant and nothing else. -/
noncomputable def M2 (d : ℕ) (s σ C_W : ℝ) : ℝ :=
  (8 * Real.sqrt 2 / 7) * Sq d * C_W * profileDerivConst s σ

set_option linter.unusedVariables false in
/-- **`eq:P08-M`, the constant `P`.** `P = √2·S_q·C_W·(9^{σ+1} + (9/8)^{σ+1})`, the constant of
`lem:P08-T0` — one summand per frequency region.

The `s` slot is carried because `eq:P08-M` writes `P` beside `M₁` and `M₂` in the same parameter
list and every consumer supplies the same triple; the closed form does **not** contain `s`, hence
the local `linter.unusedVariables` suppression. -/
noncomputable def Pconst (d : ℕ) (s σ C_W : ℝ) : ℝ :=
  Real.sqrt 2 * Sq d * C_W * (9 ^ (σ + 1) + (9 / 8) ^ (σ + 1))

theorem M1_pos {d : ℕ} {s σ C_W : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) (hC_W : 0 < C_W) :
    0 < M1 d s σ C_W := by
  have hSq := Sq_pos d
  have hC := profileDerivConst_pos hs hσ
  have h9 : (0 : ℝ) < 9 ^ (σ + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [M1]
  have hlast : (0 : ℝ) < 9 ^ (σ + 1) + 8 + profileDerivConst s σ := by linarith
  positivity

theorem M2_pos {d : ℕ} {s σ C_W : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) (hC_W : 0 < C_W) :
    0 < M2 d s σ C_W := by
  have hSq := Sq_pos d
  have hC := profileDerivConst_pos hs hσ
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [M2]
  positivity

theorem Pconst_pos {d : ℕ} {s σ C_W : ℝ} (hC_W : 0 < C_W) : 0 < Pconst d s σ C_W := by
  have hSq := Sq_pos d
  have h9 : (0 : ℝ) < 9 ^ (σ + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h98 : (0 : ℝ) < (9 / 8 : ℝ) ^ (σ + 1) := Real.rpow_pos_of_pos (by norm_num) _
  have h2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [Pconst]
  have hlast : (0 : ℝ) < 9 ^ (σ + 1) + (9 / 8 : ℝ) ^ (σ + 1) := by linarith
  positivity

theorem Pconst_nonneg {d : ℕ} {s σ C_W : ℝ} (hC_W : 0 ≤ C_W) : 0 ≤ Pconst d s σ C_W := by
  have hSq := (Sq_pos d).le
  have h9 : (0 : ℝ) ≤ 9 ^ (σ + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
  have h98 : (0 : ℝ) ≤ (9 / 8 : ℝ) ^ (σ + 1) := (Real.rpow_pos_of_pos (by norm_num) _).le
  rw [Pconst]
  have hlast : (0 : ℝ) ≤ 9 ^ (σ + 1) + (9 / 8 : ℝ) ^ (σ + 1) := by linarith
  positivity

/-- **`eq:P08-Csharp`, the constant `C_♯`.** `C_♯ = N_m²·Γ_m²·(M₁ + P·Ω_m)`.

**Dependence audit (`eq:P08-Csharp`, A2, Step 6).** The signature is literally
`(d m : ℕ) (s σ C_W : ℝ)`: `ε`, `T`, `t`, `α`, `λ`, `f_ε` and `ρ_ε` are **type-level absent**. That
is the mechanical realization of `rem:P08-quantifiers`, and it is why no P08 declaration takes an
`LDParameters` (which would smuggle in `m > d/2`). -/
noncomputable def Csharp (d m : ℕ) (s σ C_W : ℝ) : ℝ :=
  (Nm d m : ℝ) ^ 2 * GammaConst d m ^ 2 * (M1 d s σ C_W + Pconst d s σ C_W * OmegaConst d m)

/-- **`eq:P08-Csharp`, the constant `C_♭`.** `C_♭ = N_m²·Γ_m²·M₂`, the coefficient of the
`𝖣(t)`-carrying second term of `eq:P08-main`. -/
noncomputable def Cflat (d m : ℕ) (s σ C_W : ℝ) : ℝ :=
  (Nm d m : ℝ) ^ 2 * GammaConst d m ^ 2 * M2 d s σ C_W

theorem Csharp_pos {d m : ℕ} {s σ C_W : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) (hC_W : 0 < C_W) :
    0 < Csharp d m s σ C_W := by
  have hN : (0 : ℝ) < (Nm d m : ℝ) := by exact_mod_cast Nm_pos d m
  have hΓ := GammaConst_pos d m
  have hM1 := M1_pos (d := d) hs hσ hC_W
  have hP := Pconst_nonneg (d := d) (s := s) (σ := σ) hC_W.le
  have hΩ := OmegaConst_nonneg d m
  have hlast : 0 < M1 d s σ C_W + Pconst d s σ C_W * OmegaConst d m := by
    have : 0 ≤ Pconst d s σ C_W * OmegaConst d m := mul_nonneg hP hΩ
    linarith
  rw [Csharp]
  positivity

theorem Cflat_pos {d m : ℕ} {s σ C_W : ℝ} (hs : 0 < s) (hσ : 0 ≤ σ) (hC_W : 0 < C_W) :
    0 < Cflat d m s σ C_W := by
  have hN : (0 : ℝ) < (Nm d m : ℝ) := by exact_mod_cast Nm_pos d m
  have hΓ := GammaConst_pos d m
  have hM2 := M2_pos (d := d) hs hσ hC_W
  rw [Cflat]
  positivity

end LandauDamping.Nonlinear
