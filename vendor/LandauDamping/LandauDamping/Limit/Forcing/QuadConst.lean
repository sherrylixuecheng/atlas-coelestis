import LandauDamping.Limit.Forcing.QuadDecomp
import LandauDamping.Limit.Forcing.MomentNorm
import LandauDamping.Limit.Forcing.Assembly

/-!
# P22 moment-cancellation Layer D, part 1 — `eq:P08-Csharp`'s constants, `eq:P09-pairings`'
forcing, and the multiplier algebra the error bounds run on

(Blueprint `_formalization/p22_moment_cancellation.blueprint.md` §6, items D1 and D5, plus the
three helpers items D2–D3 consume.)

## What is here

* `CsharpQ`, `CflatQ` — `eq:P08-Csharp`'s own shape `N_m²Γ_m²(M₁ + PΩ_m)` and `N_m²Γ_m²M₂`, at
  `M₁ ↦ Limit.Csharp'`, `M₂ ↦ Limit.Cflat'` and `P` spelled as its three carrier-side factors.
  **Both are `ε`-free** — that is `lem:P08-sigma-deriv`'s point and it is visible in the signature.
* `forcingGQ` — `eq:P09-pairings`' `G = |Λ| + |𝒩|` with `𝒩` at the **actual** quadratic term of
  `eq:reg-profile` rather than at the commutator spelling. `Limit.forcingG`'s sibling.
* `weightMulCoeff_shearMulCoeff` — a real outer multiplier slides into a `Limit.shearMulCoeff`'s
  own multiplier slot. This is the whole reason item B1 evaluates `μ` at the **outer** frequency:
  the mismatch symbol `π_γ = ∂_η^γ σ_ε` sits there in `eq:P08-Sindef`/`eq:P08-Soutdef`, and after
  items C1–C2 have moved it across the pairing it must land inside `μ` for `lem:P08-T0` to apply.
* `le_omegaConst` — `eq:P08-Omega` at its defining maximum, restated in this namespace. The landed
  `Nonlinear.le_OmegaConst` is carrier-free and identical, but it lives under
  `Gevrey/Nonlinear/Main/`, which GATE P21-A branch (β) keeps out of the `Limit/Forcing/` tree; the
  proof is one line, so it is re-derived rather than imported.

## Why `Csharp`/`Cflat` may be re-pinned at all

`GlobalData09`'s `Csharp` and `Cflat` are **parameters** of the structure, not pinned expressions
(`Gevrey/GlobalClosure/Data.lean`). Everything downstream is `∀`-quantified over them, and the only
constraint anywhere is a smallness hypothesis of the form `eps0 ≤ 1/(16·N_m·Csharp·Cb2·KR)`
(`Improvement.lean`), which a **larger** `Csharp` only makes stricter — i.e. it is a hypothesis of
the eventual construction, never a weakening of a landed conclusion. Nothing landed is weakened by
this file: `Limit.Csharp'`, `Limit.Cflat'` and `Limit.forcingG` stay exactly as they are and simply
stop being the instantiation the endgame uses (`DEC-P22-quadratic-forcing-constants`).

## Interval and regime

Every `d`, `P`, `C_W`, `γ_W`; every real `t`; every field family. The constants depend on
`(d, s, σ, C_W, γ_W, ⌊m⌋₊)` alone — **not** on `ε`, `t`, `λ` or the datum.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-Csharp`, `eq:P08-Omega`, and
`eq:P09-pairings` of the P09 packet.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## `eq:P08-Omega` at its defining maximum -/

/-- **`eq:P08-Omega`'s domination, in this namespace.** `Nonlinear.OmegaConst` is a
`Finset.fold max` over `multiIndexLeDeg d m`, so the bracket at any admissible `α` is below it.

Identical to the landed `Nonlinear.le_OmegaConst`, which is carrier-free; it is restated here
rather than imported because it lives under `Gevrey/Nonlinear/Main/`, which GATE P21-A branch (β)
keeps out of this tree, and the proof is one line. -/
theorem le_omegaConst {m : ℕ} (α : Fin d → ℕ) (hα : ∑ j, α j ≤ m) :
    (∑ j, α j : ℝ)
        + ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (Nonlinear.multiChoose α β : ℝ) * GaussianSymbol.SigmaConst d (∑ j, β j)
              * (2 + (∑ j, α j : ℝ) + (∑ j, (α j - β j) : ℝ))
      ≤ Nonlinear.OmegaConst d m :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨α, mem_multiIndexLeDeg.mpr hα, le_rfl⟩)

/-! ## Item D1 — `eq:P08-Csharp` on this carrier -/

/-- **`C_♯` at the true nonlinearity** — `eq:P08-Csharp`'s own shape `N_m²Γ_m²(M₁ + PΩ_m)`:

    C_♯^Q = N_m²·Γ_m²·(C_♯' + P_reg·L_W·S_q·Ω_m) .

`M₁ ↦ Limit.Csharp'` (the commutator half, P21's) and `P ↦ P_reg·L_W·S_q` (`eq:P08-M`'s constant,
spelled as the three factors this carrier actually produces: `Limit.shearPieceConst`,
`Limit.latticeFieldConst` and `Nonlinear.Sq`).

**This narrows the divergence recorded on `Limit/Forcing/Assembly.lean`'s `eq:P08-main` row rather
than adding a new one**: the `N_m²Γ_m²` and `PΩ_m` factors that row says "have no counterpart on
this carrier" acquire one here.

⚠ **`ε`-free, and that must stay visible in the signature.** `Γ_m`, `Ω_m`, `Σ^{(n)}` and `N_m` all
depend on `(d, m)` alone (`lem:P08-sigma-deriv`), so no `ε` argument is taken. -/
def CsharpQ (P : LDParameters d) (C_W gamma : ℝ) : ℝ :=
  (Nonlinear.Nm d (Nat.floor P.m) : ℝ) ^ 2 * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
    * (Csharp' P C_W gamma
        + shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
          * Nonlinear.OmegaConst d (Nat.floor P.m))

/-- **`C_♭` at the true nonlinearity** — `eq:P08-Csharp`'s `N_m²Γ_m²M₂` at `M₂ ↦ Limit.Cflat'`.
The mismatch families produce **no** dissipation term (they carry no `λ(t)⟨Y⟩^s` factor, so
`lem:P08-split-s` never fires on them), which is why only the commutator constant appears. -/
def CflatQ (P : LDParameters d) (C_W gamma : ℝ) : ℝ :=
  (Nonlinear.Nm d (Nat.floor P.m) : ℝ) ^ 2 * Nonlinear.GammaConst d (Nat.floor P.m) ^ 2
    * Cflat' P C_W gamma

theorem CsharpQ_nonneg (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W) :
    0 ≤ CsharpQ P C_W gamma := by
  have h1 := Csharp'_nonneg P (gamma := gamma) hCW
  have h2 := shearPieceConst_nonneg P
  have h3 := latticeFieldConst_nonneg d (gamma := gamma) hCW
  have h4 := (Nonlinear.Sq_pos d).le
  have h5 := Nonlinear.OmegaConst_nonneg d (Nat.floor P.m)
  rw [CsharpQ]
  positivity

theorem CflatQ_nonneg (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 ≤ C_W) :
    0 ≤ CflatQ P C_W gamma := by
  have h1 := Cflat'_nonneg P (gamma := gamma) hCW
  rw [CflatQ]
  positivity

/-! ## Strict positivity, and why the headline needs it rather than nonnegativity

`LandauDamping.epsStarAt_pos` -- the lemma that makes `thm:P14-main`'s smallness threshold
`ε_*` **positive**, and hence its `∀ eps0, 0 < eps0 → eps0 ≤ ε_* → …` block nonvacuous -- asks for
`0 < Csharp` and `0 < Cflat`, not `0 ≤`. Only the `_nonneg` forms above existed, so the headline
could not carry `0 < ε_*`: at `CsharpQ = 0` the definition gives `ε_* = 0` (Lean's `1/0 = 0`) and
the block would be empty. Found by the P23 audit; these four lemmas and
`Limit.latticeFieldConst_pos` are what close it. Every factor is strictly positive for a reason
already in the tree -- `1 ≤ N_m`, `1 ≤ Γ_m`, `0 < S_q`, `0 < commPieceConst`, `1 ≤ d`, `0 < C_W` --
so the only genuinely new hypothesis anywhere in the chain is `0 < C_W` in place of `0 ≤ C_W`,
which `ass:P00-potential` supplies and which `thm:P14-main`'s own statement already assumes. -/

/-- **The lattice-field constant is strictly positive**, given a nondegenerate potential.
`latticeFieldConst d C_W gamma = d·C_W·2^{γ/2}`, and `1 ≤ d` is `LDParameters.hd`. -/
theorem latticeFieldConst_pos (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 < C_W) :
    0 < latticeFieldConst d C_W gamma := by
  have hd : (0 : ℝ) < (d : ℝ) := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast P.hd
    linarith
  have h2 : (0 : ℝ) < 2 ^ (gamma / 2) := Real.rpow_pos_of_pos (by norm_num) _
  rw [latticeFieldConst]
  positivity

/-- **`C_♯'` is strictly positive.** Every factor of `2·√2·commPieceConst·L_W·S_q` is. -/
theorem Csharp'_pos (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 < C_W) :
    0 < Csharp' P C_W gamma := by
  have h1 := commPieceConst_pos P
  have h2 := latticeFieldConst_pos P (gamma := gamma) hCW
  have h3 := Nonlinear.Sq_pos d
  have h4 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [Csharp']
  positivity

/-- **`C_♭'` is strictly positive**, by the same product without the doubling. -/
theorem Cflat'_pos (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 < C_W) :
    0 < Cflat' P C_W gamma := by
  have h1 := commPieceConst_pos P
  have h2 := latticeFieldConst_pos P (gamma := gamma) hCW
  have h3 := Nonlinear.Sq_pos d
  have h4 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [Cflat']
  positivity

/-- **`C_♯^Q` is strictly positive** — what `LandauDamping.epsStarAt_pos` needs. `N_m ≥ 1` and
`Γ_m ≥ 1` are landed; the bracket is `C_♯' > 0` plus a nonnegative mismatch term (`Ω_m` may be `0`
at `⌊m⌋ = 0`, which is exactly why the first summand must be strictly positive). -/
theorem CsharpQ_pos (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 < C_W) :
    0 < CsharpQ P C_W gamma := by
  have hNm : (1 : ℝ) ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ) :=
    EnergyBootstrap.one_le_Nm_cast d (Nat.floor P.m)
  have hNm0 : (0 : ℝ) < (Nonlinear.Nm d (Nat.floor P.m) : ℝ) := by linarith
  have hG := Nonlinear.GammaConst_pos d (Nat.floor P.m)
  have h1 := Csharp'_pos P (gamma := gamma) hCW
  have h2 := shearPieceConst_nonneg P
  have h3 := (latticeFieldConst_pos P (gamma := gamma) hCW).le
  have h4 := (Nonlinear.Sq_pos d).le
  have h5 := Nonlinear.OmegaConst_nonneg d (Nat.floor P.m)
  rw [CsharpQ]
  have hbracket : (0 : ℝ) < Csharp' P C_W gamma
      + shearPieceConst P * latticeFieldConst d C_W gamma * Nonlinear.Sq d
        * Nonlinear.OmegaConst d (Nat.floor P.m) := by positivity
  positivity

/-- **`C_♭^Q` is strictly positive** — the companion `LandauDamping.epsStarAt_pos` needs. -/
theorem CflatQ_pos (P : LDParameters d) {C_W gamma : ℝ} (hCW : 0 < C_W) :
    0 < CflatQ P C_W gamma := by
  have hNm : (1 : ℝ) ≤ (Nonlinear.Nm d (Nat.floor P.m) : ℝ) :=
    EnergyBootstrap.one_le_Nm_cast d (Nat.floor P.m)
  have hNm0 : (0 : ℝ) < (Nonlinear.Nm d (Nat.floor P.m) : ℝ) := by linarith
  have hG := Nonlinear.GammaConst_pos d (Nat.floor P.m)
  have h1 := Cflat'_pos P (gamma := gamma) hCW
  rw [CflatQ]
  positivity

/-! ## Item D5 — `eq:P09-pairings` at the actual nonlinearity -/

/-- **`eq:P09-pairings`' forcing, read at `eq:reg-profile`'s own quadratic term:**

    G^Q(t) = |Re Σ_α ⟪𝖡 A_α , 𝖡 (Bg)_α⟫| + |Re Σ_α ⟪𝖡 A_α , 𝖡 (regQuadMoment ε W t A)_α⟫| .

`Limit.forcingG`'s sibling. The two differ in the second summand only: `forcingG` uses the
**commutator** spelling `Limit.commCoeffW`, which is what P21's `Limit.forcingPre_of_solution`
bounds, while this uses `Limit.regQuadMoment`, which is what `eq:reg-profile` actually contains.

⚠ **The two agree at `α`-range `{0}` and at a vanishing field, and nowhere else in general.** They
are not interchangeable, and `DEC-P22-quadratic-forcing-constants` records that `GlobalData09` is
pinned here rather than at `forcingG`. Nothing about `forcingG` is deleted or weakened; it simply
stops being the instantiation the endgame uses.

Faithfulness: exact (definition; `eq:P09-pairings`' `𝒩` read at `eq:reg-profile`'s own
nonlinearity). -/
def forcingGQ (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ)
    (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) : ℝ :=
  |(∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
        (gevreyMul P t (P.sigma + 1) (Bg t α))).re|
    + |(∑ α ∈ multiIndexLeDeg d (Nat.floor P.m),
        coeffPairing (gevreyMul P t (P.sigma + 1) (A t α))
          (gevreyMul P t (P.sigma + 1) (regQuadMoment ε W t (A t) α))).re|

theorem forcingGQ_nonneg (P : LDParameters d) (ε : ℝ) (W : LatticeVec d → ℂ)
    (Bg A : ℝ → (Fin d → ℕ) → MixedCoeffField d d) (t : ℝ) :
    0 ≤ forcingGQ P ε W Bg A t :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-! ## The multiplier algebra items D2–D3 run on -/

/-- **A real outer multiplier slides into `Limit.shearMulCoeff`'s own multiplier slot.**

    Ψ·(Ê ⋆_t μ·y) = Ê ⋆_t (Ψ·μ)·y .

This is the whole reason item B1 evaluates `μ` at the **outer** frequency. `eq:P08-Sindef` and
`eq:P08-Soutdef` put the mismatch symbol `π_γ = ∂_η^γσ_ε` there; after items C1 and C2 have moved
it across the pairing it arrives as an outer factor on the shear, and it has to end up *inside*
`μ` for `Limit.abs_re_shearMul_pairing_le` to see it — because it is exactly `π_γ` that pays for
the streaming symbol's growth (`eq:P08-symbol-pays`, and only at `γ ≠ 0`).

No licence: `tsum_mul_left` is unconditional, junk value included.

Faithfulness: exact (helper). -/
theorem weightMulCoeff_shearMulCoeff (Ψ : LatticeVec d → EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ)
    (E : LatticeVec d → Fin d → ℂ)
    (μ : LatticeVec d → EuclideanSpace ℝ (Fin d) → Fin d → ℂ) (y : MixedCoeffField d d) :
    weightMulCoeff Ψ (shearMulCoeff t E μ y)
      = shearMulCoeff t E (fun k η j => ((Ψ k η : ℝ) : ℂ) * μ k η j) y := by
  funext k η
  rw [weightMulCoeff_apply, shearMulCoeff_apply, shearMulCoeff_apply, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **`Limit.momentDropTerm` is a `Limit.shearMulCoeff` at a constant multiplier of size `β j`.**
Stated so that item D2's `𝒱` row can quote `Limit.abs_re_shearMul_pairing_le` directly. -/
theorem momentDropTerm_eq_shearMulCoeff (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (c : (Fin d → ℕ) → MixedCoeffField d d) (β : Fin d → ℕ) (j : Fin d) :
    momentDropTerm t E c β j
      = shearMulCoeff t E (fun _ _ j' => if j' = j then (β j : ℂ) else 0)
          (c (β - Pi.single j 1)) := rfl

/-- The constant multiplier of `Limit.momentDropTerm` is bounded by `β j`. -/
theorem norm_momentDropMul_le (β : Fin d → ℕ) (j : Fin d)
    (_k : LatticeVec d) (_η : EuclideanSpace ℝ (Fin d)) (j' : Fin d) :
    ‖(if j' = j then (β j : ℂ) else 0)‖ ≤ (β j : ℝ) := by
  by_cases h : j' = j
  · simp [h]
  · simp [h]

end

end Limit

end LandauDamping
