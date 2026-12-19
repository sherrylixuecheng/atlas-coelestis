import Mathlib
import LandauDamping.Base.FieldTrace.PullbackField.ChainRule

/-!
# The Leibniz rule for `∂^α` against a single coordinate factor

P07 `eq:P07-leibniz`. For `C^∞` `f : X d → F` and a coordinate index `j`,

    ∂_ξ^α (ξ_j • f) = ξ_j • ∂_ξ^α f + α_j • ∂_ξ^{α - e_j} f,

with `e_j = Pi.single j 1` and pointwise truncated `ℕ` subtraction on the multi-index. Only two
terms survive the full Leibniz expansion because `∂^γ ξ_j = 0` as soon as `|γ| ≥ 2`, and the
second term is absent exactly when `α_j = 0` -- automatically, since its coefficient `(α j : ℝ)`
is then `0` and the junk value of `∂^{α - e_j}` is multiplied away.

## Why this file is here

This is `coordDerivX` calculus with no field, mode, Fourier or Landau-damping content, so it
belongs beside `Base/CoordSobolev.lean` rather than in the P07 packet; register entry `M-4-pile`
covers exactly this kind of accumulation, and this module travels to `AnalysisBase` with the
`M-batch` promotion of `Base/CoordSobolev.lean`.

It sits in a subdirectory rather than inside `Base/CoordSobolev.lean` because the proof needs
Clairaut and multi-index peeling -- `FieldTrace.iteratedCoordDerivX_add_single` and
`FieldTrace.contDiff_iteratedCoordDerivX` from `PullbackField/ChainRule.lean` -- and
`Base/CoordSobolev.lean` is definitions-only by design. That import is *up* the current file
tree, but not up the promotion tree: `M-4-pile` already records that the whole of
`PullbackField/ChainRule.lean` is general `coordDerivX` calculus queued to travel with `M4`, so
after the promotion this dependency is internal to one layer.

## Regularity: `ContDiff ℝ ∞` is a hypothesis, not a weakening

`iteratedCoordDerivX` is **total and junk-tolerant** -- `fderiv` is `0` off the differentiability
set -- so the identity is simply false without smoothness. Concretely at `α = e_j` and `f`
nowhere differentiable: at any `x` with `x_j ≠ 0` the map `y ↦ y_j • f y` is not differentiable
either, so the left side is `0`, while the right side is `x_j • 0 + 1 • f x = f x`. The source
applies `eq:P07-leibniz` to `∂^α_ξ\hat{f^0}` with `\hat{f^0}` supplied by `ass:P07-f0`(F0a),
which is what licenses it there.

The order is `∞` rather than a finite `C^m` only because the ambient machinery
(`iteratedCoordDerivX_add_single`, `coordDerivX_comm`, `contDiff_iteratedCoordDerivX`) is stated
at `∞`; nothing in the argument needs more than `|α| + 1` derivatives.
-/

open Geometry
open CoordSobolev
open FieldTrace
open scoped BigOperators ContDiff

namespace CoordSobolev

noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Smoothness of the coordinate-weighted field -/

/-- Multiplying by the degree-one factor `x ↦ x j` preserves `C^∞`: the coordinate projection is
a continuous linear map, hence smooth, and `ContDiff.smul` does the rest.

Regime: every `d`, `j` and `C^∞` `f`. -/
theorem contDiff_coord_smul {d : ℕ} (j : Fin d) {f : X d → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x : X d => x j • f x) :=
  (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).contDiff.smul hf

/-! ## The one-step product rule -/

/-- One coordinate derivative of `x ↦ x j • A x + c • B x`, the exact shape the Leibniz
induction meets after applying its induction hypothesis:

    ∂_i (x_j • A + c • B) = x_j • ∂_i A + δ_{ij} • A + c • ∂_i B.

The middle term is the only place the degree-one factor contributes, and it contributes `∂_i x_j
= δ_{ij}`. Regime: every `d`, `i`, `j`, real `c` and `ℝ`-differentiable `A`, `B`. -/
theorem coordDerivX_coord_smul_add_const_smul {d : ℕ} (i j : Fin d) (c : ℝ)
    {A B : X d → F} (hA : Differentiable ℝ A) (hB : Differentiable ℝ B) :
    coordDerivX i (fun x => x j • A x + c • B x)
      = fun x => x j • coordDerivX i A x + (if i = j then (1 : ℝ) else 0) • A x
          + c • coordDerivX i B x := by
  funext x
  have hL : HasFDerivAt (fun y : X d => y j) (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun y : X d => y j • A y)
      (x j • fderiv ℝ A x + (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).smulRight (A x)) x :=
    hL.smul (hA x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : X d => c • B y) (c • fderiv ℝ B x) x :=
    ((hB x).hasFDerivAt).const_smul c
  have h : HasFDerivAt (fun y : X d => y j • A y + c • B y)
      (x j • fderiv ℝ A x + (ContinuousLinearMap.proj j : X d →L[ℝ] ℝ).smulRight (A x)
        + c • fderiv ℝ B x) x := h1.add h2
  have hAx : coordDerivX i A x = fderiv ℝ A x (Pi.single i (1 : ℝ)) := rfl
  have hBx : coordDerivX i B x = fderiv ℝ B x (Pi.single i (1 : ℝ)) := rfl
  change fderiv ℝ (fun y : X d => y j • A y + c • B y) x (Pi.single i (1 : ℝ)) = _
  rw [h.fderiv, hAx, hBx]
  by_cases hij : i = j
  · rw [hij]
    simp
  · simp [hij]

/-! ## `eq:P07-leibniz` -/

/-- **`eq:P07-leibniz`.** The Leibniz rule for the multi-index coordinate derivative applied to
the product of the degree-one factor `ξ_j` with a `C^∞` field `f`:

    ∂_ξ^α (ξ_j • f) = ξ_j • ∂_ξ^α f + α_j • ∂_ξ^{α - e_j} f,

`e_j = Pi.single j 1` and `α - e_j` pointwise truncated `ℕ` subtraction. Exactly two terms
survive, because `∂^γ_ξ ξ_j = 0` whenever `|γ| ≥ 2`; the second is absent when `α_j = 0`, which
here happens by its coefficient `(α j : ℝ)` being `0` rather than by a case split.

Regime: every `d`, every multi-index `α : Fin d → ℕ`, every `j : Fin d`, every real normed space
`F`, and every `f : X d → F` with `ContDiff ℝ ∞ f`. **The smoothness hypothesis is essential, not
a weakening**: `iteratedCoordDerivX` is total, returning junk (`0`) where `f` fails to be
differentiable, so the identity is false for general `f`. The source uses it for
`∂^α_ξ\hat{f^0}`, whose smoothness comes from `ass:P07-f0`(F0a). -/
theorem leibniz_iteratedCoordDerivX_coord_smul {d : ℕ} (α : Fin d → ℕ) (j : Fin d)
    {f : X d → F} (hf : ContDiff ℝ ∞ f) :
    iteratedCoordDerivX α (fun x => x j • f x)
      = fun x => x j • iteratedCoordDerivX α f x
          + (α j : ℝ) • iteratedCoordDerivX (α - Pi.single j 1) f x := by
  have hsm : ContDiff ℝ ∞ (fun x : X d => x j • f x) := contDiff_coord_smul j hf
  suffices H : ∀ n (γ : Fin d → ℕ), (∑ i, γ i) = n →
      iteratedCoordDerivX γ (fun x => x j • f x)
        = fun x => x j • iteratedCoordDerivX γ f x
            + (γ j : ℝ) • iteratedCoordDerivX (γ - Pi.single j 1) f x by
    exact H _ α rfl
  intro n
  induction n with
  | zero =>
    intro γ hγ
    have hγ0 : γ = fun _ => 0 := by
      funext k
      have hle : γ k ≤ ∑ l, γ l :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    subst hγ0
    funext x
    rw [iteratedCoordDerivX_zero (fun y : X d => y j • f y), iteratedCoordDerivX_zero f]
    simp
  | succ n ih =>
    intro γ hγ
    obtain ⟨i, hi⟩ : ∃ i, 0 < γ i := by
      by_contra hcon
      simp only [not_exists, not_lt, Nat.le_zero] at hcon
      have : ∑ k, γ k = 0 := Finset.sum_eq_zero fun k _ => hcon k
      omega
    set γ' : Fin d → ℕ := Function.update γ i (γ i - 1) with hγ'
    have hsplit : γ = γ' + Pi.single i (1 : ℕ) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [hγ', Pi.add_apply, Function.update_self, Pi.single_eq_same]
        omega
      · simp [hγ', Pi.add_apply, Function.update_of_ne hk, Pi.single_eq_of_ne hk]
    have hsum' : (∑ k, γ' k) = n := by
      have hupd : (∑ k, γ' k) = (γ i - 1) + ∑ k ∈ Finset.univ \ {i}, γ k := by
        rw [hγ']; exact Finset.sum_update_of_mem (Finset.mem_univ i) γ (γ i - 1)
      have hγsum : (∑ k, γ k) = γ i + ∑ k ∈ Finset.univ \ {i}, γ k := by
        rw [← Finset.sum_update_of_mem (Finset.mem_univ i) γ (γ i)]
        congr 1
        funext k
        by_cases hk : k = i
        · subst hk; simp [Function.update_self]
        · simp [Function.update_of_ne hk]
      omega
    have hγk : ∀ k, γ k = γ' k + (Pi.single i 1 : Fin d → ℕ) k := by
      intro k; rw [hsplit]; rfl
    have hA : ContDiff ℝ ∞ (iteratedCoordDerivX γ' f) := contDiff_iteratedCoordDerivX γ' hf
    have hB : ContDiff ℝ ∞ (iteratedCoordDerivX (γ' - Pi.single j 1) f) :=
      contDiff_iteratedCoordDerivX (γ' - Pi.single j 1) hf
    -- Peel one derivative off `x_j • f`, apply the induction hypothesis, and use the
    -- one-step product rule.
    have hpeel : iteratedCoordDerivX γ (fun x => x j • f x)
        = coordDerivX i (iteratedCoordDerivX γ' (fun x => x j • f x)) := by
      rw [hsplit]; exact iteratedCoordDerivX_add_single γ' i hsm
    have hAd : coordDerivX i (iteratedCoordDerivX γ' f) = iteratedCoordDerivX γ f := by
      rw [hsplit]; exact (iteratedCoordDerivX_add_single γ' i hf).symm
    have hBd : coordDerivX i (iteratedCoordDerivX (γ' - Pi.single j 1) f)
        = iteratedCoordDerivX ((γ' - Pi.single j 1) + Pi.single i 1) f :=
      (iteratedCoordDerivX_add_single (γ' - Pi.single j 1) i hf).symm
    rw [hpeel, ih γ' hsum',
      coordDerivX_coord_smul_add_const_smul i j (γ' j : ℝ)
        (hA.differentiable (by simp)) (hB.differentiable (by simp)), hAd, hBd]
    funext x
    by_cases hij : i = j
    · -- The degree-one factor is differentiated: the `δ_{ij}` term is present and
      -- `γ - e_j = γ'`, so the two `∂^{γ'}` contributions combine into `α_j = γ' j + 1`.
      have hone : (Pi.single i 1 : Fin d → ℕ) j = 1 := by
        rw [hij]; exact Pi.single_eq_same j 1
      have hc : γ j = γ' j + 1 := by rw [hγk j, hone]
      have hs : γ - Pi.single j (1 : ℕ) = γ' := by
        funext k
        simp only [Pi.sub_apply, hγk k]
        by_cases hk : k = j
        · have e1 : (Pi.single i 1 : Fin d → ℕ) k = 1 := by
            rw [hk, hij]; exact Pi.single_eq_same j 1
          have e2 : (Pi.single j 1 : Fin d → ℕ) k = 1 := by
            rw [hk]; exact Pi.single_eq_same j 1
          omega
        · have e1 : (Pi.single i 1 : Fin d → ℕ) k = 0 := by
            refine Pi.single_eq_of_ne ?_ 1
            rw [hij]; exact hk
          have e2 : (Pi.single j 1 : Fin d → ℕ) k = 0 := Pi.single_eq_of_ne hk 1
          omega
      have ht : (γ' j : ℝ) • iteratedCoordDerivX ((γ' - Pi.single j 1) + Pi.single i 1) f x
          = (γ' j : ℝ) • iteratedCoordDerivX γ' f x := by
        rcases Nat.eq_zero_or_pos (γ' j) with h0 | hpos
        · rw [h0]; simp
        · have heq : (γ' - Pi.single j (1 : ℕ)) + Pi.single i (1 : ℕ) = γ' := by
            funext k
            simp only [Pi.add_apply, Pi.sub_apply]
            by_cases hk : k = j
            · have e1 : (Pi.single i 1 : Fin d → ℕ) k = 1 := by
                rw [hk, hij]; exact Pi.single_eq_same j 1
              have e2 : (Pi.single j 1 : Fin d → ℕ) k = 1 := by
                rw [hk]; exact Pi.single_eq_same j 1
              have e3 : 0 < γ' k := by rw [hk]; exact hpos
              omega
            · have e1 : (Pi.single i 1 : Fin d → ℕ) k = 0 := by
                refine Pi.single_eq_of_ne ?_ 1
                rw [hij]; exact hk
              have e2 : (Pi.single j 1 : Fin d → ℕ) k = 0 := Pi.single_eq_of_ne hk 1
              omega
          rw [heq]
      rw [if_pos hij, ht, hs, hc, Nat.cast_add, Nat.cast_one, add_smul]
      simp only [one_smul]
      abel
    · -- A different axis is differentiated: the `δ_{ij}` term vanishes, `α_j = γ' j`, and
      -- the truncated subtraction commutes with adding `e_i`.
      have hzero : (Pi.single i 1 : Fin d → ℕ) j = 0 := Pi.single_eq_of_ne (Ne.symm hij) 1
      have hcoef : γ j = γ' j := by rw [hγk j, hzero, Nat.add_zero]
      have hsub : γ - Pi.single j (1 : ℕ) = (γ' - Pi.single j (1 : ℕ)) + Pi.single i (1 : ℕ) := by
        funext k
        simp only [Pi.sub_apply, Pi.add_apply, hγk k]
        by_cases hk : k = i
        · have e1 : (Pi.single i 1 : Fin d → ℕ) k = 1 := by rw [hk]; exact Pi.single_eq_same i 1
          have e2 : (Pi.single j 1 : Fin d → ℕ) k = 0 := by
            refine Pi.single_eq_of_ne ?_ 1
            rw [hk]; exact hij
          omega
        · have e1 : (Pi.single i 1 : Fin d → ℕ) k = 0 := Pi.single_eq_of_ne hk 1
          omega
      rw [if_neg hij, hsub, hcoef]
      simp

end

end CoordSobolev
