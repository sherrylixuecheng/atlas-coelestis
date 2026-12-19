import LandauDamping.Limit.EpsilonLimit.HkmClass.Shift

/-!
# R9 Stage 1d, prerequisite — the naming identity from **first** derivatives alone

`Limit.iteratedCoordDerivX_moment` (`HkmClass/Shift.lean`) derives `∂^γ a_β = i^{|γ|} a_{β+γ}` from
the naming equations, and it uses `FieldTrace.iteratedCoordDerivX_add_single`, whose hypothesis is
`ContDiff ℝ ∞` of the base fibre.  That is fine for a *regularized* profile, which is smooth.

It is not available for the `ε` limit.  The limiting fibres of `HkmClass/MomentRep.lean` are
obtained by passing a Fréchet derivative through a uniform limit, one order at a time, so they are
known to be differentiable only through the finitely many orders the retained moment budget pays
for — never `C^∞`.  Any route through a Clairaut-style commutation is therefore closed.

This module gives the replacement, and it needs no smoothness at all beyond first
differentiability at each order used:

> if a multi-index-indexed family `A` satisfies `∂_i A_β = i·A_{β+e_i}` and each `A_β` is
> differentiable, then `∂^γ A_0 = i^{|γ|}·A_γ`.

**Why this is not a commutation.**  `CoordSobolev.iteratedCoordDerivX γ` is by definition a
`List.foldr` over `List.finRange d` of the iterates `(∂_j)^{γ j}`, in a fixed order.  The proof
below simply *executes* that fold: the inner iterate lemma steps one `∂_i` at a time through
`Function.iterate_succ_apply'`, and the outer list induction consumes one coordinate of the fold at
a time.  At no point are two different `∂_i`, `∂_j` exchanged, so Clairaut never appears and the
hypothesis `ContDiff ℝ ∞` is never needed.

## The degree budget

Everything is capped at one order `m`: the step equation is required where `|β| < m` and
differentiability where `|β| ≤ m`, and the conclusion holds for `|γ| ≤ m`.  This is what makes the
statement usable at a limit object with only finitely many derivatives.

## Interval and regime

No time, no scale, no measure: this is calculus on `Geometry.X d` at one frozen family of
functions.  Every point of `X d`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

noncomputable section

variable {d : ℕ}

/-! ## The multi-index accumulated by a prefix of the fold -/

/-- The multi-index a sublist `l` of coordinates contributes to `γ`. For `l = List.finRange d` this
is `γ` itself (`Limit.listMultiIndex_finRange`). -/
def listMultiIndex (l : List (Fin d)) (γ : Fin d → ℕ) : Fin d → ℕ :=
  (l.map (fun j => Pi.single j (γ j))).sum

@[simp] theorem listMultiIndex_nil (γ : Fin d → ℕ) :
    listMultiIndex ([] : List (Fin d)) γ = 0 := rfl

theorem listMultiIndex_cons (j : Fin d) (l : List (Fin d)) (γ : Fin d → ℕ) :
    listMultiIndex (j :: l) γ = Pi.single j (γ j) + listMultiIndex l γ := rfl

/-- The total degree accumulated by a sublist is the list sum of the coordinates. -/
theorem sum_listMultiIndex (l : List (Fin d)) (γ : Fin d → ℕ) :
    ∑ i, listMultiIndex l γ i = (l.map γ).sum := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [listMultiIndex_cons, List.map_cons, List.sum_cons, sum_add_multiIndex, ih]
    simp

/-- The whole fold accumulates exactly `γ`. -/
theorem listMultiIndex_finRange (γ : Fin d → ℕ) :
    listMultiIndex (List.finRange d) γ = γ := by
  rw [listMultiIndex, ← Fin.sum_univ_def]
  exact Finset.univ_sum_single γ

/-- The whole fold accumulates exactly the total degree `|γ|`. -/
theorem sum_multiIndex_map_finRange (γ : Fin d → ℕ) : ((List.finRange d).map γ).sum = ∑ i, γ i := by
  rw [← Fin.sum_univ_def]

/-! ## One coordinate, iterated -/

/-- **Iterating one coordinate derivative `n` times moves the index by `n·e_i`**, and carries any
constant along.  Induction on `n` through `Function.iterate_succ_apply'`, which peels the
*outermost* derivative — no two coordinates are ever exchanged. -/
theorem iterate_coordDerivX_of_step {m : ℕ} (A : (Fin d → ℕ) → X d → ℂ)
    (hdiff : ∀ β : Fin d → ℕ, (∑ i, β i) ≤ m → Differentiable ℝ (A β))
    (hstep : ∀ β : Fin d → ℕ, (∑ i, β i) < m → ∀ i : Fin d,
      coordDerivX i (A β) = fun ζ : X d => Complex.I * A (β + Pi.single i (1 : ℕ)) ζ)
    (i : Fin d) :
    ∀ (n : ℕ) (β : Fin d → ℕ) (c : ℂ), (∑ j, β j) + n ≤ m →
      (coordDerivX i)^[n] (fun ζ : X d => c * A β ζ)
        = fun ζ : X d => c * Complex.I ^ n * A (β + Pi.single i n) ζ := by
  intro n
  induction n with
  | zero =>
    intro β c _
    funext ζ
    have hz : (Pi.single i (0 : ℕ) : Fin d → ℕ) = 0 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj]
    simp [hz]
  | succ n ih =>
    intro β c hbud
    have hbud' : (∑ j, β j) + n ≤ m := by omega
    have hmemn : (∑ j, ((β + Pi.single i n : Fin d → ℕ)) j) ≤ m := by
      rw [sum_add_multiIndex]
      have : ∑ j, (Pi.single i n : Fin d → ℕ) j = n := by simp
      omega
    have hmemlt : (∑ j, ((β + Pi.single i n : Fin d → ℕ)) j) < m := by
      rw [sum_add_multiIndex]
      have : ∑ j, (Pi.single i n : Fin d → ℕ) j = n := by simp
      omega
    rw [Function.iterate_succ_apply', ih β c hbud']
    have hassoc : (fun ζ : X d => c * Complex.I ^ n * A (β + Pi.single i n) ζ)
        = fun ζ : X d => (c * Complex.I ^ n) * A (β + Pi.single i n) ζ := rfl
    rw [hassoc, coordDerivX_const_mul i (c * Complex.I ^ n) (hdiff _ hmemn),
      hstep _ hmemlt i]
    funext ζ
    have hidx : β + Pi.single i n + Pi.single i (1 : ℕ) = β + Pi.single i (n + 1) := by
      rw [add_assoc, ← Pi.single_add]
    rw [hidx, pow_succ]
    ring

/-! ## The fold -/

/-- **The fold of `CoordSobolev.iteratedCoordDerivX`, executed.** -/
theorem foldr_coordDerivX_of_step {m : ℕ} (A : (Fin d → ℕ) → X d → ℂ)
    (hdiff : ∀ β : Fin d → ℕ, (∑ i, β i) ≤ m → Differentiable ℝ (A β))
    (hstep : ∀ β : Fin d → ℕ, (∑ i, β i) < m → ∀ i : Fin d,
      coordDerivX i (A β) = fun ζ : X d => Complex.I * A (β + Pi.single i (1 : ℕ)) ζ) :
    ∀ (l : List (Fin d)) (γ β : Fin d → ℕ) (c : ℂ),
      (∑ i, β i) + (l.map γ).sum ≤ m →
      List.foldr (fun j g => (coordDerivX j)^[γ j] g) (fun ζ : X d => c * A β ζ) l
        = fun ζ : X d => c * Complex.I ^ ((l.map γ).sum) * A (β + listMultiIndex l γ) ζ := by
  intro l
  induction l with
  | nil =>
    intro γ β c _
    funext ζ
    simp
  | cons j l ih =>
    intro γ β c hbud
    have hsplit : ((j :: l).map γ).sum = γ j + (l.map γ).sum := by simp
    rw [hsplit] at hbud
    have hbudTail : (∑ i, β i) + (l.map γ).sum ≤ m := by omega
    have hbudHead : (∑ i, (β + listMultiIndex l γ) i) + γ j ≤ m := by
      rw [sum_add_multiIndex, sum_listMultiIndex]
      omega
    rw [List.foldr_cons, ih γ β c hbudTail]
    have hstep2 := iterate_coordDerivX_of_step A hdiff hstep j (γ j)
      (β + listMultiIndex l γ) (c * Complex.I ^ ((l.map γ).sum)) hbudHead
    have hassoc : (fun ζ : X d => c * Complex.I ^ ((l.map γ).sum) * A (β + listMultiIndex l γ) ζ)
        = fun ζ : X d =>
            (c * Complex.I ^ ((l.map γ).sum)) * A (β + listMultiIndex l γ) ζ := rfl
    rw [hassoc, hstep2]
    funext ζ
    have hidx : β + listMultiIndex l γ + Pi.single j (γ j)
        = β + listMultiIndex (j :: l) γ := by
      rw [listMultiIndex_cons, add_assoc, add_comm (Pi.single j (γ j)) (listMultiIndex l γ)]
    rw [hidx, hsplit, pow_add]
    ring

/-- **The naming identity from first derivatives alone.**

    ∂^γ A_0  =  i^{|γ|} · A_γ ,       |γ| ≤ m ,

from the one-step equations `∂_i A_β = i·A_{β+e_i}` (`|β| < m`) and differentiability of each
member (`|β| ≤ m`).  No `ContDiff ℝ ∞`, no Clairaut.

This is the form the `ε`-limit family satisfies: it is differentiable exactly as far as the
retained moment budget reaches, and no further. -/
theorem iteratedCoordDerivX_of_step {m : ℕ} (A : (Fin d → ℕ) → X d → ℂ)
    (hdiff : ∀ β : Fin d → ℕ, (∑ i, β i) ≤ m → Differentiable ℝ (A β))
    (hstep : ∀ β : Fin d → ℕ, (∑ i, β i) < m → ∀ i : Fin d,
      coordDerivX i (A β) = fun ζ : X d => Complex.I * A (β + Pi.single i (1 : ℕ)) ζ)
    {γ : Fin d → ℕ} (hγ : (∑ i, γ i) ≤ m) :
    iteratedCoordDerivX γ (A 0) = fun ζ : X d => Complex.I ^ (∑ i, γ i) * A γ ζ := by
  have hbase : (A 0) = fun ζ : X d => (1 : ℂ) * A 0 ζ := by funext ζ; rw [one_mul]
  have hbud : (∑ i, (0 : Fin d → ℕ) i) + ((List.finRange d).map γ).sum ≤ m := by
    rw [sum_multiIndex_map_finRange]
    simpa using hγ
  have h := foldr_coordDerivX_of_step A hdiff hstep (List.finRange d) γ 0 1 hbud
  rw [iteratedCoordDerivX_def, hbase, h]
  funext ζ
  rw [listMultiIndex_finRange, sum_multiIndex_map_finRange, zero_add, one_mul]

end

end Limit

end LandauDamping
