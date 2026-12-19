import Mathlib
import LandauDamping.Gevrey.Nonlinear.Algebraic.Steps

/-!
# P08 slice 10, item 69 — `prop:P08-decomp`, the exact algebraic decomposition

`prop:P08-decomp` (`eq:P08-decomp`) of
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex` (tex 1717–1810), together with the four
quantities `eq:P08-Talpha`, `eq:P08-Cdef`, `eq:P08-Vdef`, `eq:P08-Sindef`, `eq:P08-Soutdef` it is
stated in.

    𝒯_α = 𝒞_α − 𝒱_α − 𝒮ⁱⁿ_α + 𝒮ᵒᵘᵗ_α .

The five steps the source's proof takes are `Gevrey/Nonlinear/Algebraic/Steps.lean`; this module
holds the definitions and the assembly, and the assembly is **algebra only** — `inner_add_right`,
`inner_sub_left`, `inner_sum`, `sum_inner`, `inner_smul_left`, `inner_smul_right` and `ring`.  No
estimate, no norm, no `ℝ≥0∞`, no `toReal`.

## The conjugation asymmetry is real, and it is proved rather than asserted

`𝒮ⁱⁿ` carries `conj(i^{|β|})` and `𝒮ᵒᵘᵗ` carries the bare `i^{|β|}`.  That is **not** a sign fix-up:
the first is produced by `inner_smul_left` out of Step 3's substitution in slot **one**, the second
by `inner_smul_right` out of Step 1's substitution in slot **two**, and Mathlib's `inner` is
conjugate-linear in slot one — the same convention the source states at tex line 1794.

`calSin_coeff` records `conj(i^n) = (−i)^n` beside the definition so a reader can check the display
against `eq:P08-Sindef` without unfolding `starRingEnd`.

⚠️ **Do not "simplify" `conj (I^{|β|})` to `I^{|β|}`.**  They differ, and `lem:P08-S` (item 73)
reads the *modulus*, where they agree — which is exactly the route by which a wrong sign here would
survive undetected to `thm:P08-main`.

## The sums are the tex's sums, and that is a theorem

`eq:P08-Vdef` is written `∑_{j : α_j ≥ 1}` and `eq:P08-Sindef`/`eq:P08-Soutdef` are written
`∑_{0 ≠ β ≤ α}`.  Here they run over `Finset.univ` and over `(Finset.Iic α).erase 0`.
`calV_eq_filter` re-indexes onto a genuinely different `Finset` and does real work.
`mem_erase_Iic_iff` carries the `𝒮`-side claim that the index sets **are** equal: it is an `Iff`,
so both containments are proved.  `calSin_eq_sum_ne_zero` and `calSout_eq_sum_ne_zero` then move
the sums onto the tex's spelling — but note that each is a filter by a predicate holding everywhere
on the base set, so on their own they give only the forward containment.  The `Iff` is what makes
"the sum is the tex's sum" a theorem rather than an assertion.

## What item 69 is, honestly

It is a **conditional identity**: it holds for any objects satisfying the stated coefficient and
representative relations, not for `f_ε(t)` specifically.  That is the same class as items 65, 66
and 68, and this is the point at which all of them come due together.

⚠️ **Correction, 2026-08-09.**  The sentence above continued "*because no datum in either
repository jointly exhibits the five relations at one and the same profile*", and the register
entry `MATH-P08-decomp-nonvacuity` was described as naming the datum a witness must be exhibited
at.  That is no longer the state: the witness exists.
`Nonlinear.Witness.witnessMainData` (`Gevrey/Nonlinear/Witness.lean`) exhibits the relations at one
profile — a finite-mode Gaussian packet, at arbitrary `lam`, `σ`, `ε`, `m`, `t` and field mode
`ℓ₀`, on `0 < d` and `0 ≤ s < 2` — `Nonlinear.Witness.witness_nondegenerate` shows the exhibited
objects are not the trivial ones, and `Nonlinear.Witness.witness_decomposition` is this identity
read there.  The entry is **closed**.  What remains conditional is only what the word
"conditional" meant in the first place: the identity is about a datum meeting the relations, and
the datum that meets them is not a solution of the regularized system.  The second disclosed
weakening is `hureal`, carried into `inner_Bw_BLw_eq_commutator` — see that theorem's docstring and
`MATH-P08-conjsym-open`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `eq:P08-abbrev`, `eq:P08-Talpha`,
`prop:P08-decomp` (`eq:P08-decomp`, `eq:P08-Cdef`, `eq:P08-Vdef`, `eq:P08-Sindef`,
`eq:P08-Soutdef`), and its proof's Steps 1–5.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace MultiIndex
open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## The four quantities of `prop:P08-decomp`, and the pairing they decompose -/

/-- **`eq:P08-Talpha`.**  `𝒯_α = ⟪B u_α, B v^α S_ε(L g)⟫`, the quantity `thm:P08-main` estimates.

Both arguments are free: `Buα` is `B u_α = B v^α f_ε(t)` and `BvaSepsLg` is
`B v^α S_ε(𝓕_ε·𝒟ₜ S_ε f_ε)`, each tied to the data by the hypotheses of `decomposition`.

The pairing is the repository's mass-one-torus inner product; `cor:P08-maincomm` (item 66) carries
the `(2π)^d` explicitly on the estimate side, and item 69 is an **identity**, so no normalization
constant appears anywhere in this module. -/
def calT (Buα BvaSepsLg : CylinderL2 d d) : ℂ :=
  inner ℂ Buα BvaSepsLg

/-- **`eq:P08-Cdef`.**  `𝒞_α = ⟪B w_α, [B, L] w_α⟫` with `[B, L] = B L − L B`, so the commutator is
spelled as the difference `BLwα − LBwα` of its two named halves.

This is the term `cor:P08-maincomm` bounds; the spelling is chosen to match
`abs_inner_commutator_le`'s `(inner ℂ Bw BLw) - (inner ℂ Bw LBw)` by `inner_sub_right`, so item 74
composes items 69 and 66 by unification.

⚠️ **`calC` is the paper's commutator exactly when the two transport fields coincide.**  `BLwα` and
`LBwα` are independent arguments here, and in `decomposition_composed` they are reached through
*two independent free variables*: `BLwα` through the coefficient field
`E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)` that defines `L` in Step 4 (`hLg`/`hLwα`/`hFw`), and
`LBwα` through the drift field `F : X d → X d → (Fin d → ℝ)` of Step 5
(`hLBw : descend (skewIntegrand t F ulift) = LBwα`).  Nothing in the signature ties `F` to `E`.
`prop:P08-Cdef` uses **one** field `𝓕_ε(t)` for both, so `𝒞_α = ⟪B w_α, [B, L] w_α⟫` is a
commutator of one operator; the Lean statement is strictly more general and reads
`⟪B w_α, B L_E w_α − L_F B w_α⟫`, which *is* the source's `[B, L]` precisely when `E` and `F` are
the same field.  Item 74 instantiates them together.  Recorded on the `eq:P08-Cdef` alignment row
of `Docs/formalization_map/modules/landaudamping_gevrey_nonlinear_algebraic.md`. -/
def calC (Bwα BLwα LBwα : CylinderL2 d d) : ℂ :=
  inner ℂ Bwα (BLwα - LBwα)

/-- **`eq:P08-Vdef`.**  `𝒱_α = ∑_j α_j ⟪B w_α, B(𝓕_{ε,j} w_{α−e_j})⟫`, the moment-drop term.

`BFw j` is `B(𝓕_{ε,j} w_{α−e_j})`.  The sum runs over all of `Fin d`; the tex writes
`∑_{j : α_j ≥ 1}`, and `calV_eq_filter` proves the two are the same number — at `α_j = 0` the
coefficient `(α j : ℂ)` is `0` and multiplies away the junk value truncated `ℕ` subtraction gives
`w_{α−e_j}`.  **Exactly `d` terms, all at `|α| − 1`** (`rem:P08-moment-drop`, correction C8). -/
def calV (α : Fin d → ℕ) (Bwα : CylinderL2 d d) (BFw : Fin d → CylinderL2 d d) : ℂ :=
  ∑ j : Fin d, (α j : ℂ) * inner ℂ Bwα (BFw j)

/-- **`eq:P08-Sindef`.**  `𝒮ⁱⁿ_α = ∑_{0 ≠ β ≤ α} C(α,β) conj(i^{|β|}) ⟪T_{∂^β_ησ_ε} B u_{α−β},
B(v^α L g)⟫`, with `TinB β = T_{∂^β_ησ_ε} B u_{α−β}` in **slot one**.

The conjugate is where it is because the substitution happens in slot one and Mathlib's `inner` is
conjugate-linear there; `𝒮ᵒᵘᵗ` has none for the mirror-image reason.  See `calSin_coeff` and the
module docstring. -/
def calSin (α : Fin d → ℕ) (TinB : (Fin d → ℕ) → CylinderL2 d d) (BvaLg : CylinderL2 d d) : ℂ :=
  ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
    (multiChoose α β : ℂ) * (starRingEnd ℂ) (Complex.I ^ (∑ j, β j))
      * inner ℂ (TinB β) BvaLg

/-- **`eq:P08-Soutdef`.**  `𝒮ᵒᵘᵗ_α = ∑_{0 ≠ β ≤ α} C(α,β) i^{|β|} ⟪B u_α, T_{∂^β_ησ_ε}
B(v^{α−β} L g)⟫`, with `ToutB β = T_{∂^β_ησ_ε} B(v^{α−β} L g)` in **slot two**, whence the bare
`i^{|β|}`. -/
def calSout (α : Fin d → ℕ) (Buα : CylinderL2 d d)
    (ToutB : (Fin d → ℕ) → CylinderL2 d d) : ℂ :=
  ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
    (multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j) * inner ℂ Buα (ToutB β)

/-- The conjugate that `eq:P08-Sindef` carries, in closed form: `conj(i^n) = (−i)^n`.

Stated so that the definition above can be read against the source's display without unfolding
`starRingEnd`, and so that the asymmetry with `calSout` is visibly a *different number* rather than
a notational variant.  Regime: every `n : ℕ`. -/
theorem calSin_coeff (n : ℕ) :
    (starRingEnd ℂ) (Complex.I ^ n) = (-Complex.I) ^ n := by
  rw [map_pow, Complex.conj_I]

/-! ## The fidelity twins — the sums are the source's sums -/

/-- `eq:P08-Vdef` in the tex's own spelling `∑_{j : α_j ≥ 1}`.

The same number: on the complement `α_j = 0`, so the coefficient `(α j : ℂ)` is `0`.  Recorded so
that "the sum is the tex's sum" is proved rather than asserted. -/
theorem calV_eq_filter (α : Fin d → ℕ) (Bwα : CylinderL2 d d) (BFw : Fin d → CylinderL2 d d) :
    calV α Bwα BFw
      = ∑ j ∈ Finset.univ.filter (fun j : Fin d => 1 ≤ α j),
          (α j : ℂ) * inner ℂ Bwα (BFw j) := by
  classical
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj => ?_).symm
  have hα : α j = 0 := by
    by_contra hne
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.one_le_iff_ne_zero.mpr hne⟩)
  rw [hα]
  simp

/-- `(Finset.Iic α).erase 0` **is** the tex's index set `{β : 0 ≠ β ≤ α}` — *both* containments.

This is the fidelity twin that carries the "is": it is an `Iff`, so it proves the reverse
containment (every `β` with `0 ≠ β ≤ α` is in the punctured `Iic`) as well as the forward one.
`calSin_eq_sum_ne_zero` and `calSout_eq_sum_ne_zero` below restate the sums over the filtered set,
but a filter by a predicate that holds everywhere on the base set proves only the forward
direction; without this lemma the set equality would stay a docstring assertion, which is exactly
what a fidelity twin exists to prevent. -/
theorem mem_erase_Iic_iff (α β : Fin d → ℕ) :
    β ∈ (Finset.Iic α).erase (fun _ => 0)
      ↔ ((fun _ => 0) ≠ β ∧ ∀ j, β j ≤ α j) := by
  classical
  rw [Finset.mem_erase]
  exact ⟨fun h => ⟨fun hz => h.1 hz.symm, mem_Iic_pi.mp h.2⟩,
    fun h => ⟨fun hz => h.1 hz.symm, mem_Iic_pi.mpr h.2⟩⟩

/-- `eq:P08-Sindef`'s sum, restated over the tex's own `∑_{0 ≠ β ≤ α}` spelling.

The index set equality itself is `mem_erase_Iic_iff`; this lemma only moves the sum onto the
filtered set. -/
theorem calSin_eq_sum_ne_zero (α : Fin d → ℕ) (TinB : (Fin d → ℕ) → CylinderL2 d d)
    (BvaLg : CylinderL2 d d) :
    calSin α TinB BvaLg
      = ∑ β ∈ (Finset.Iic α).erase (fun _ => 0) with (fun _ => 0) ≠ β ∧ ∀ j, β j ≤ α j,
          (multiChoose α β : ℂ) * (starRingEnd ℂ) (Complex.I ^ (∑ j, β j))
            * inner ℂ (TinB β) BvaLg := by
  classical
  refine (Finset.sum_filter_of_ne fun β hβ _ => ?_).symm
  rw [Finset.mem_erase] at hβ
  exact ⟨fun h => hβ.1 h.symm, mem_Iic_pi.mp hβ.2⟩

/-- `eq:P08-Soutdef`'s sum, restated over the tex's own `∑_{0 ≠ β ≤ α}` spelling.  The index set
equality itself is `mem_erase_Iic_iff`. -/
theorem calSout_eq_sum_ne_zero (α : Fin d → ℕ) (Buα : CylinderL2 d d)
    (ToutB : (Fin d → ℕ) → CylinderL2 d d) :
    calSout α Buα ToutB
      = ∑ β ∈ (Finset.Iic α).erase (fun _ => 0) with (fun _ => 0) ≠ β ∧ ∀ j, β j ≤ α j,
          (multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j) * inner ℂ Buα (ToutB β) := by
  classical
  refine (Finset.sum_filter_of_ne fun β hβ _ => ?_).symm
  rw [Finset.mem_erase] at hβ
  exact ⟨fun h => hβ.1 h.symm, mem_Iic_pi.mp hβ.2⟩

/-! ## `prop:P08-decomp` -/

set_option linter.unusedVariables false in
/-- **Item 69 — `prop:P08-decomp` (`eq:P08-decomp`).**

    𝒯_α = 𝒞_α − 𝒱_α − 𝒮ⁱⁿ_α + 𝒮ᵒᵘᵗ_α .

The five steps of the source's proof enter as `hstep1`–`hstep5`, each landed as its own theorem in
`Gevrey/Nonlinear/Algebraic/Steps.lean`:

* `hstep1` is `velocityMul_Seps_expand_elt` (`lem:P08-vSeps` at `γ = α`, `h = L g`);
* `hstep2` is `inner_Seps_symm` (`def:P08-Seps`'s self-adjointness clause);
* `hstep3` is `Seps_velocityMul_expand_elt` (`eq:P08-vSeps-comm` at `γ = α`, `h = f`);
* `hstep4` is `B_velocityMul_Lg_eq` at `γ = α` (`eq:P08-vaLg`);
* `hstep5` is `inner_Bw_BLw_eq_commutator` (`eq:P08-topgone`).

Steps 1 and 3 are stated *before* the weight `B` is applied, exactly as the source states them;
`IsMultCoeff.finset_sum_smul` and `IsMultCoeff.sub_finset_sum_smul` apply `B` here, which is where
the `IsWeightCoeff` and `ass:P08-S` hypotheses are spent.  The `β = 0` term of Step 1 is identified
with `S_ε B(v^α L g)` by `isMultCoeff_comm` and `IsMultCoeff.unique` — that is the source's "`B` is
a Fourier multiplier, hence commuting with `S_ε`", **proved** rather than absorbed.

After that the proof is `inner_add_right`, `inner_sub_left`, `inner_sub_right`, `inner_sum`,
`sum_inner`, `inner_smul_left`, `inner_smul_right` and `ring`.  **No estimate, no norm, no `ℝ≥0∞`,
no `toReal`, no summability and no Fubini** — see `Decomposition/Extensionality.lean` for why.

⚠️ **`hα : ∑ j, α j ≤ m` is formally unused and is kept anyway.**  It is `prop:P08-decomp`'s stated
regime (`|α| ≤ m`), and item 74 supplies it; dropping it would make the theorem *look* stronger
while asserting exactly as much.  This is the `l2_skew_cancellation` precedent, where three
hypotheses are kept for the same reason.  `m` and `ε` likewise appear only inside hypotheses, which
is `rem:P08-quantifiers` made type-level: no `LDParameters`, no `s > 1/3`, no `m > d/2`.

⚠️ **`calC` here is a commutator only if the two transport fields agree.**  `BLwα` and `LBwα` are
independent arguments of this theorem, and in `decomposition_composed` they are produced by two
independent free variables — the coefficient field `E` of Step 4 and the drift field `F` of Step 5.
The source uses one field `𝓕_ε(t)` for both.  So the identity below is *more general* than
`eq:P08-decomp` (safe direction), and `calC Bwα BLwα LBwα` is the paper's `⟪B w_α, [B, L] w_α⟫`
exactly when the two coincide; item 74 will instantiate `E := F`.  See `calC`'s docstring and the
`eq:P08-Cdef` / `eq:P08-decomp` alignment rows.

Regime: every `d`, every `m` with `|α| ≤ m`, every `ε` (no sign condition), every `(σ, lam, s)`, and
every multi-index `α`.  **The identity is conditional**: it holds for any objects satisfying the
stated coefficient and representative relations rather than for `f_ε(t)` specifically.

*(Correction, 2026-08-09.  That sentence continued "because nothing in either repository jointly
exhibits them at one datum — `MATH-P08-decomp-nonvacuity`".  It is now false:
`Nonlinear.Witness.witnessMainData` exhibits them at one datum and
`Nonlinear.Witness.witness_decomposition` is this identity read there, so the entry is closed.
What the entry also recorded stays true and stays the reason the witness is stated the way it is:
the bundle is satisfiable *by junk* (the all-zero datum), so a witness without an explicit
nondegeneracy conclusion would close nothing — which is why `Witness.witness_nondegenerate`
exists.)* -/
theorem decomposition {m : ℕ} {ε σ lam s : ℝ} (α : Fin d → ℕ) (hα : ∑ j, α j ≤ m)
    (Buα BSepsuα Bwα BLwα LBwα BvaLg SepsBvaLg BvaSepsLg : CylinderL2 d d)
    (vaSepsLg Sepsuα wα vaLgα : CylinderL2 d d)
    (Tout Tin ToutB TinB : (Fin d → ℕ) → CylinderL2 d d)
    (BFw : Fin d → CylinderL2 d d)
    -- ▸ Step 1 (`eq:P08-step1`), and the weight applied to it
    (hstep1 : vaSepsLg = ∑ β ∈ Finset.Iic α,
      ((multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)) • Tout β)
    (hBvaSepsLg : IsWeightCoeff σ lam s vaSepsLg BvaSepsLg)
    (hToutB : ∀ β ∈ Finset.Iic α, IsWeightCoeff σ lam s (Tout β) (ToutB β))
    (hregvaSepsLg : ProfileSliceRegular d vaSepsLg)
    (hregTout : ∀ β ∈ Finset.Iic α, ProfileSliceRegular d (Tout β))
    (hregBvaSepsLg : ProfileSliceRegular d BvaSepsLg)
    (hregToutB : ∀ β ∈ Finset.Iic α, ProfileSliceRegular d (ToutB β))
    -- ▸ `B S_ε (v^α L g) = S_ε B (v^α L g)`: the tex's "`B` commutes with `S_ε`"
    (hTout0 : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) vaLgα (Tout (fun _ => 0)))
    (hBvaLg : IsWeightCoeff σ lam s vaLgα BvaLg)
    (hSepsBvaLg : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) BvaLg SepsBvaLg)
    (hregSepsBvaLg : ProfileSliceRegular d SepsBvaLg)
    -- ▸ Step 2
    (hstep2 : (inner ℂ Buα SepsBvaLg : ℂ) = (inner ℂ BSepsuα BvaLg : ℂ))
    -- ▸ Step 3 (`eq:P08-step3`), and the weight applied to it
    (hstep3 : Sepsuα = wα - ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
      ((multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)) • Tin β)
    (hBSepsuα : IsWeightCoeff σ lam s Sepsuα BSepsuα) (hBwα : IsWeightCoeff σ lam s wα Bwα)
    (hTinB : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), IsWeightCoeff σ lam s (Tin β) (TinB β))
    (hregSepsuα : ProfileSliceRegular d Sepsuα) (hregwα : ProfileSliceRegular d wα)
    (hregTin : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (Tin β))
    (hregBSepsuα : ProfileSliceRegular d BSepsuα) (hregBwα : ProfileSliceRegular d Bwα)
    (hregTinB : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (TinB β))
    -- ▸ Step 4 (`eq:P08-vaLg` at `γ = α`)
    (hstep4 : BvaLg = BLwα - ∑ j : Fin d, (α j : ℂ) • BFw j)
    -- ▸ Step 5 (`eq:P08-topgone`)
    (hstep5 : (inner ℂ Bwα BLwα : ℂ) = (inner ℂ Bwα (BLwα - LBwα) : ℂ)) :
    calT Buα BvaSepsLg
      = calC Bwα BLwα LBwα - calV α Bwα BFw - calSin α TinB BvaLg
        + calSout α Buα ToutB := by
  classical
  have hzero : (fun _ => 0 : Fin d → ℕ) ∈ Finset.Iic α := mem_Iic_pi.mpr fun _ => Nat.zero_le _
  -- ▸ Step 1, weighted.
  have hstep1B : BvaSepsLg = ∑ β ∈ Finset.Iic α,
      ((multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)) • ToutB β :=
    IsMultCoeff.finset_sum_smul hstep1 hBvaSepsLg hToutB hregvaSepsLg hregTout
      hregBvaSepsLg hregToutB
  -- ▸ the `β = 0` term of Step 1 is `S_ε B(v^α L g)`: `B` commutes with `S_ε`.
  have hTout0B : ToutB (fun _ => 0) = SepsBvaLg :=
    IsMultCoeff.unique (isMultCoeff_comm hTout0 hBvaLg (hToutB _ hzero)) hSepsBvaLg
      (hregToutB _ hzero) hregSepsBvaLg
  have hc0 : ((multiChoose α (fun _ => 0 : Fin d → ℕ) : ℂ)
      * Complex.I ^ (∑ _j : Fin d, (0 : ℕ))) = 1 := by
    rw [multiChoose_self_zero]
    simp
  -- ▸ Step 1's pairing: `𝒯 = ⟪B u_α, S_ε B(v^α L g)⟫ + 𝒮ᵒᵘᵗ`.
  have hA : (inner ℂ Buα BvaSepsLg : ℂ)
      = (inner ℂ Buα SepsBvaLg : ℂ)
        + ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)
              * (inner ℂ Buα (ToutB β) : ℂ) := by
    rw [hstep1B, ← Finset.add_sum_erase _ _ hzero, inner_add_right, inner_sum]
    refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun β _ => inner_smul_right _ _ _)
    rw [inner_smul_right, hc0, one_mul, hTout0B]
  -- ▸ Step 3's pairing: `⟪B S_ε u_α, B(v^α L g)⟫ = ⟪B w_α, B(v^α L g)⟫ − 𝒮ⁱⁿ`.
  have hstep3B : BSepsuα = Bwα - ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
      ((multiChoose α β : ℂ) * Complex.I ^ (∑ j, β j)) • TinB β :=
    IsMultCoeff.sub_finset_sum_smul hstep3 hBSepsuα hBwα hTinB hregSepsuα hregwα hregTin
      hregBSepsuα hregBwα hregTinB
  have hB : (inner ℂ BSepsuα BvaLg : ℂ)
      = (inner ℂ Bwα BvaLg : ℂ)
        - ∑ β ∈ (Finset.Iic α).erase (fun _ => 0),
            (multiChoose α β : ℂ) * (starRingEnd ℂ) (Complex.I ^ (∑ j, β j))
              * (inner ℂ (TinB β) BvaLg : ℂ) := by
    rw [hstep3B, inner_sub_left, sum_inner]
    refine congrArg₂ _ rfl (Finset.sum_congr rfl fun β _ => ?_)
    rw [inner_smul_left, map_mul, Complex.conj_natCast]
  -- ▸ Step 4's pairing: `⟪B w_α, B(v^α L g)⟫ = ⟪B w_α, B L w_α⟫ − 𝒱`.
  have hC : (inner ℂ Bwα BvaLg : ℂ)
      = (inner ℂ Bwα BLwα : ℂ) - ∑ j : Fin d, (α j : ℂ) * (inner ℂ Bwα (BFw j) : ℂ) := by
    rw [hstep4, inner_sub_right, inner_sum]
    exact congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => inner_smul_right _ _ _)
  -- ▸ assembly.
  simp only [calT, calC, calV, calSin, calSout]
  rw [hA, hstep2, hB, hC, hstep5]

/-! ## The composition — item 69 from primitive data only

`decomposition` above takes the five steps as hypotheses `hstep1`–`hstep5`, and
`Gevrey/Nonlinear/Algebraic/Steps.lean` proves each of them separately.  That those two halves
actually meet — same free variables, same hypotheses, no gap — was for one revision a claim made
only in prose (this module's docstring, the module page, and the `AxiomsAudit` note) and checked by
**nothing in the repository**.  A later signature edit to any of the five steps could have broken
the composition while both the step and `decomposition` still compiled, with no gate firing.

`decomposition_composed` makes it a theorem. -/

open Geometry CoordSobolev RegularizedVP LandauDamping.Background in
open scoped ContDiff in
set_option linter.unusedVariables false in
/-- **`prop:P08-decomp` from primitive data** — `decomposition` with all five steps discharged.

Takes only the a.e. naming equations, the `IsMultCoeff`/`IsWeightCoeff` coefficient relations, the
`𝒟ₜ` regularity bundle, the four `lem:P08-drift` gates, `hureal`, and the descent identifications
`hBw`/`hLBw`; supplies `hstep1`–`hstep5` from `velocityMul_Seps_expand_elt` (Step 1),
`inner_Seps_symm` (Step 2), `Seps_velocityMul_expand_elt` (Step 3), `B_velocityMul_Lg_eq` (Step 4,
item 71) and `inner_Bw_BLw_eq_commutator` (Step 5, item 70).

The whole glue is three lines: `hsub0` (Step 1's `hTout` is stated at `vaLg (α − β)` while the
`β = 0` term is needed at `vaLg α`), a `sepsDerivSymbol_zero` β-reduction, and the one extra
primitive `hregvaLgα` that item 71 needs and `decomposition` does not bind.

⚠️ **This is still a conditional statement**, and for the same reason `decomposition` is: nothing
in either repository exhibits its hypotheses at `f_ε(t)`.  What it adds is that the *composition*
is checked by the compiler.  See `MATH-P08-decomp-nonvacuity` — which also records that the bundle
is satisfiable by the all-zero datum, so a witness must carry an explicit nondegeneracy conclusion
to close anything.

⚠️ **`E` and `F` are independent binders (finding F-A).**  `L` in Step 4 is defined by the
coefficient field `E` (`hLg`, `hLwα`, `hFw`), while Step 5's drift is the separate field `F`
(`hLBw : descend (skewIntegrand t F ulift) = LBwα`).  `prop:P08-decomp` uses one field `𝓕_ε(t)`
for both, so the statement here is *more general* than the source and `calC Bwα BLwα LBwα` is the
paper's commutator `⟪B w_α, [B, L] w_α⟫` exactly when `E` and `F` are the same field.  Item 74
instantiates `E := F`; the `eq:P08-Cdef` and `eq:P08-decomp` alignment rows carry the sentence.

⚠️ **The drift gates are instantiated at the `2π` cover (finding F-B), and that is forced.**
`hDt`/`hDtw` read position through `dtLift`, i.e. through `Internal.TorusBox.boxToTorus`
(`x ↦ x / (2π)`), so the lift is `2π`-periodic; `hper`, `hIBP`, `htransport` and `htransportI` are
therefore taken at `P = 2 * Real.pi` rather than at the `RegularizedVP` layer's historical unit
cell.  At `P = 1` the bundle demanded a lift periodic in two incommensurable periods and so, being
continuous, constant in `z` — i.e. it was nonvacuous only on `z`-trivial data.  The period is a
parameter of `ZPeriodicLift`, `fundamentalDomain`, `ShiftedDivIBP` and `LiftL2Transport`; **no
rescaling enters `shiftedVelocityDeriv`**, only the periodicity requirement and the integration
domain.  `MATH-P08-drift-period-cover`.

Regime: every `d`, `α`, `t`, `ε`, `σ`, `lam`, `s`.  `m`, `hα` and `t ≥ 0` are not needed — the
identity is pure algebra and holds at every multi-index; `hα` is kept to match the source's
`|α| ≤ m` and `def:P08-Seps`'s parameters. -/
theorem decomposition_composed {m : ℕ} {ε σ lam s t : ℝ} (α : Fin d → ℕ) (hα : ∑ j, α j ≤ m)
    (f g Lg SepsLg : CylinderL2 d d)
    (vaSepsLg BvaSepsLg : CylinderL2 d d)
    (vaLg Tout ToutB : (Fin d → ℕ) → CylinderL2 d d)
    (Sepsuα Buα BSepsuα : CylinderL2 d d)
    (uu ww Tin TinB : (Fin d → ℕ) → CylinderL2 d d)
    (Lwα BvaLg BLwα SepsBvaLg : CylinderL2 d d)
    (wj Fw Dtg Dtwα BFw : Fin d → CylinderL2 d d)
    (G : UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (Dt Dtw : Fin d → UnitAddTorus (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ)
    (Bwα LBwα : CylinderL2 d d)
    (descend : (X d → X d → ℂ) → CylinderL2 d d)
    (ulift : X d → X d → ℂ) (F : X d → X d → (Fin d → ℝ))
    (hvaSepsLg : (vaSepsLg : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (SepsLg : Cylinder d d → ℂ) p)
    (hvaLg : ∀ γ ∈ Finset.Iic α, (vaLg γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (Lg : Cylinder d d → ℂ) p)
    (hTout : ∀ β ∈ Finset.Iic α,
      IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (vaLg (α - β)) (Tout β))
    (hregvaSepsLg : ProfileSliceRegular d vaSepsLg)
    (hregTout : ∀ β ∈ Finset.Iic α, ProfileSliceRegular d (Tout β))
    (hmomLg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ ∑ j, α j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff Lg k v‖))
    (hmeasLg : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fiberCoeff Lg k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmomSepsLg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ ∑ j, α j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff SepsLg k v‖))
    (hmeasSepsLg : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fiberCoeff SepsLg k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSepsLg : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) Lg SepsLg)
    (hSepsuα : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) (uu α) Sepsuα)
    (hu : ∀ γ ∈ Finset.Iic α, (uu γ : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial γ p.2 * (f : Cylinder d d → ℂ) p)
    (hwα : (ww α : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial α p.2 * (g : Cylinder d d → ℂ) p)
    (hTin : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsMultCoeff (fun k η => ((sepsDerivSymbol ε β k η : ℝ) : ℂ)) (uu (α - β)) (Tin β))
    (hregSepsuα : ProfileSliceRegular d Sepsuα) (hregwα : ProfileSliceRegular d (ww α))
    (hregTin : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (Tin β))
    (hmomf : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ ∑ j, α j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff f k v‖))
    (hmeasf : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fiberCoeff f k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hmomg : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ ∑ j, α j →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖fiberCoeff g k v‖))
    (hmeasg : ∀ k : Fin d → ℤ,
      AEStronglyMeasurable (fiberCoeff g k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSepsfg : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) f g)
    (hregBuα : ProfileSliceRegular d Buα) (hregBSepsuα : ProfileSliceRegular d BSepsuα)
    (hregSepsBvaLg : ProfileSliceRegular d SepsBvaLg) (hregBvaLg : ProfileSliceRegular d BvaLg)
    (hSepsBvaLg : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) BvaLg SepsBvaLg)
    (hSepsLeft : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) Buα BSepsuα)
    (hGsmooth : ContDiff ℝ 1 (fun p : X d × X d => dtLift G p.1 p.2))
    (hg : (g : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => G p.1 p.2)
    (hDt : ∀ (j : Fin d) (y : X d) (v : EuclideanSpace ℝ (Fin d)),
      Dt j (Internal.TorusBox.boxToTorus y) v
        = shiftedVelocityDeriv t (dtLift G) y ((toEuclid d).symm v) j)
    (hDtw : ∀ (j : Fin d) (y : X d) (v : EuclideanSpace ℝ (Fin d)),
      Dtw j (Internal.TorusBox.boxToTorus y) v
        = shiftedVelocityDeriv t
            (fun z v' => velocityMonomial α (toEuclid d v') * dtLift G z v')
            y ((toEuclid d).symm v) j)
    (hDtg : ∀ j, (Dtg j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => Dt j p.1 p.2)
    (hDtwα : ∀ j, (Dtwα j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p => Dtw j p.1 p.2)
    (hLg : (Lg : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dtg j : Cylinder d d → ℂ) p)
    (hLwα : (Lwα : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dtwα j : Cylinder d d → ℂ) p)
    (hFw : ∀ j, (Fw j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (wj j : Cylinder d d → ℂ) p)
    (hwj : ∀ j, (wj j : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d]
      fun p => velocityMonomial (α - Pi.single j 1) p.2 * (g : Cylinder d d → ℂ) p)
    (hBLwα : IsWeightCoeff σ lam s Lwα BLwα)
    (hBFw : ∀ j, IsWeightCoeff σ lam s (Fw j) (BFw j))
    (hregLwα : ProfileSliceRegular d Lwα) (hregFw : ∀ j, ProfileSliceRegular d (Fw j))
    (hregBLwα : ProfileSliceRegular d BLwα) (hregBFw : ∀ j, ProfileSliceRegular d (BFw j))
    (hregvaLgα : ProfileSliceRegular d (vaLg α))
    (hBw : descend ulift = Bwα)
    (hLBw : descend (skewIntegrand t F ulift) = LBwα)
    (hulift : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry ulift))
    (hF : ContDiff ℝ (⊤ : ℕ∞) (fun p : X d × X d => F p.1 p.2))
    (hper : ZPeriodicLift (2 * Real.pi) ulift)
    (hdivfree : ∀ z v : X d,
      shiftedDivergence t (fun z' v' j => ((F z' v' j : ℝ) : ℂ)) z v = 0)
    (hdecay : VDecayFlux t F ulift) (hIBP : ShiftedDivIBP (2 * Real.pi) t F ulift)
    (htransport : LiftL2Transport (2 * Real.pi) descend ulift (skewIntegrand t F ulift))
    (hureal : ∀ᵐ p ∂(volume : Measure (X d × X d)), (Function.uncurry ulift p).im = 0)
    (hdescendI : descend (fun z v => Complex.I * skewIntegrand t F ulift z v)
      = Complex.I • descend (skewIntegrand t F ulift))
    (htransportI : LiftL2Transport (2 * Real.pi) descend ulift
      (fun z v => Complex.I * skewIntegrand t F ulift z v))
    (hBvaSepsLg : IsWeightCoeff σ lam s vaSepsLg BvaSepsLg)
    (hToutB : ∀ β ∈ Finset.Iic α, IsWeightCoeff σ lam s (Tout β) (ToutB β))
    (hregBvaSepsLg : ProfileSliceRegular d BvaSepsLg)
    (hregToutB : ∀ β ∈ Finset.Iic α, ProfileSliceRegular d (ToutB β))
    (hBvaLg : IsWeightCoeff σ lam s (vaLg α) BvaLg)
    (hBSepsuα : IsWeightCoeff σ lam s Sepsuα BSepsuα)
    (hBwα : IsWeightCoeff σ lam s (ww α) Bwα)
    (hTinB : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0),
      IsWeightCoeff σ lam s (Tin β) (TinB β))
    (hregBwα : ProfileSliceRegular d Bwα)
    (hregTinB : ∀ β ∈ (Finset.Iic α).erase (fun _ => 0), ProfileSliceRegular d (TinB β)) :
    calT Buα BvaSepsLg
      = calC Bwα BLwα LBwα - calV α Bwα BFw - calSin α TinB BvaLg
        + calSout α Buα ToutB := by
  classical
  have hsub0 : (α - (fun _ => 0) : Fin d → ℕ) = α := by
    funext j; simp
  have hzero : (fun _ => 0 : Fin d → ℕ) ∈ Finset.Iic α := mem_Iic_pi.mpr fun _ => Nat.zero_le _
  have hTout0 : IsMultCoeff (fun k η => ((sepsSymbol ε k η : ℝ) : ℂ)) (vaLg α)
      (Tout (fun _ => 0)) := by
    have h1 := hTout (fun _ => 0) hzero
    rw [hsub0] at h1
    intro k η
    have h2 := h1 k η
    simpa only [sepsDerivSymbol_zero] using h2
  exact decomposition α hα Buα BSepsuα Bwα BLwα LBwα BvaLg SepsBvaLg BvaSepsLg
    vaSepsLg Sepsuα (ww α) (vaLg α) Tout Tin ToutB TinB BFw
    (velocityMul_Seps_expand_elt α Lg SepsLg vaSepsLg vaLg Tout hvaSepsLg hvaLg hTout
      hregvaSepsLg hregTout hmomLg hmeasLg hmomSepsLg hmeasSepsLg hSepsLg)
    hBvaSepsLg hToutB hregvaSepsLg hregTout hregBvaSepsLg hregToutB
    hTout0 hBvaLg hSepsBvaLg hregSepsBvaLg
    (inner_Seps_symm Buα BSepsuα SepsBvaLg BvaLg hregBuα hregBSepsuα hregSepsBvaLg hregBvaLg
      hSepsBvaLg hSepsLeft)
    (Seps_velocityMul_expand_elt α f g Sepsuα uu ww Tin hSepsuα hu hwα hTin hregSepsuα hregwα
      hregTin hmomf hmeasf hmomg hmeasg hSepsfg)
    hBSepsuα hBwα hTinB hregSepsuα hregwα hregTin hregBSepsuα hregBwα hregTinB
    (B_velocityMul_Lg_eq α t g Lg (vaLg α) Lwα BvaLg BLwα wj Fw Dtg Dtwα BFw G E Dt Dtw
      hGsmooth hg hDt hDtw hDtg hDtwα hLg hLwα
      (hvaLg α (mem_Iic_pi.mpr fun _ => le_rfl)) hFw hwj
      hBvaLg hBLwα hBFw hregvaLgα hregLwα hregFw hregBvaLg hregBLwα hregBFw)
    (inner_Bw_BLw_eq_commutator (2 * Real.pi) Bwα BLwα LBwα descend ulift F hBw hLBw hulift hF
      hper hdivfree hdecay hIBP htransport hureal hdescendI htransportI)

end

end LandauDamping.Nonlinear
