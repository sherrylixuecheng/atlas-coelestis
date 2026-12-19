import LandauDamping.Limit.EpsilonLimit.HkmClass.MomentTrace

/-!
# R9 item (b3) — the Sobolev sup trace at a **finite** regularity budget

`HkmClass/MomentTrace.lean` derives a `(k, η)`-uniform pointwise bound on every retained moment,

    ‖H_β(k, η)‖  ≤  C_sup(d, q, 0, 0, q₀)·‖H‖_{X_low} ,     |β| + q ≤ Q ,  d < 2q ,

from `L²` data alone — but it asks for `ContDiff ℝ ∞` of the zeroth fibre.  **No member of
`Limit.UnregClass` satisfies that**: `UnregClass.hareg` reads `ContDiff ℝ (⌊P.m⌋ + 2)` since
`MATH-R9-limit-class-membership` item (b1), and that finitization is not a weakening one can undo —
the `ε` limit's zeroth fibre is differentiable exactly as far as the retained moment range reaches,
so no `C^∞` witness exists anywhere in the system.

This module is the finite-order twin of that chain, end to end.  Nothing about the mathematics
changes; the whole content is the derivative budget, and it is exact:

| step | needs |
|---|---|
| `coordDerivX_moment_of_le` | `|β| + 2 ≤ N` |
| `iteratedCoordDerivX_moment_of_le` | `|β| + |γ| + 1 ≤ N` |
| `isVelocityMomentFamilyOn_shift_of_le` | `|β| + q + 1 ≤ N` |
| `s3RegX_moment_of_le`, `norm_moment_le_xlowNorm_of_le` | `|β| + q + 2 ≤ N` |

At `N = Q + 2` — which is `UnregClass.hareg`'s own budget, and `FieldTrace.S3RegX Q`'s Clairaut
budget — the last row reads `|β| + q ≤ Q`, i.e. **exactly the trace budget the statement already
carries**.  So the finitization costs nothing at all: the `+2` that `S3RegX` was already paying for
its fold identity is the same `+2` this chain needs.

## Why this is the keystone of the pair-level licences

`Limit.ShearSummable t E u` is, at each `(k, η, j)`, a comparison of `∑_l E(l)_j·u_j(k−l, η−tl)`
against `∑_l ‖E(l)_j‖`.  The lattice factor is `Limit.bareField_modeSums`, already available from
class data.  The *other* factor is a bound on `u` at the shifted arguments, uniform in `l` — and
since the streaming symbol is `l`-independent after the shift (`Nonlinear.dtSymbol_shift`), a
uniform sup bound on the moments is all that is missing.  That is what this module supplies, and
`HkmClass/PairLicense.lean` spends it.

## Interval and regime

Every naming range `Q`, every regularity budget `N` meeting the row above, every trace order `q`
with `d < 2q`, every base index `β` with `|β| + q ≤ Q`, every lattice mode and every velocity
frequency; the Sobolev order `q₀ ≥ 0` is arbitrary and the intermediate order `p_mid` enters only
as the order of the `L²` datum the `L¹` half is bought from.  No time, no horizon, no
regularization parameter.

## Source

No source label: these are the finite-regularity twins of `HkmClass/Shift.lean` and
`HkmClass/MomentTrace.lean`, whose own docstrings carry the provenance (`lem:P11-sup` read at a
shifted base index).  Register entries `MATH-R9-limit-class-membership` (item (b1)),
`MATH-P15a-uniqueness-assembly` (residual (a)).
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox

open scoped ContDiff ENNReal

noncomputable section

variable {d : ℕ}

/-! ## One derivative, at a finite budget -/

/-- **One coordinate derivative of a named moment is the next moment**, at a finite regularity
budget.

The finite-order twin of `Limit.coordDerivX_moment`: `C^∞` is used there in exactly two places, the
peeling identity `FieldTrace.iteratedCoordDerivX_add_single` (which costs `|β| + 2`) and the
differentiability of the `β`-th fibre (which costs `|β| + 1`), so `|β| + 2 ≤ N` covers both.

Faithfulness: exact (helper; no source label). -/
theorem coordDerivX_moment_of_le {Q N : ℕ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hareg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    {β : Fin d → ℕ} (i : Fin d)
    (hβi : β + Pi.single i (1 : ℕ) ∈ multiIndexLeDeg d Q) (hN : (∑ j, β j) + 2 ≤ N)
    (k : LatticeVec d) :
    coordDerivX i (fun ζ : X d => a β k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I * a (β + Pi.single i (1 : ℕ)) k (xToEuclidean ζ) := by
  have hβ : β ∈ multiIndexLeDeg d Q := by
    rw [mem_multiIndexLeDeg] at hβi ⊢
    rw [sum_multiIndex_add_single] at hβi
    omega
  have hI : (Complex.I ^ (∑ j, β j)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hone : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞) (fun ζ : X d => a β k (xToEuclidean ζ)) :=
    contDiff_moment_fibre_of_le hvel hareg hβ (by omega) k
  have hdiff : Differentiable ℝ (fun ζ : X d => a β k (xToEuclidean ζ)) :=
    hone.differentiable (by simp)
  have hpeel := iteratedCoordDerivX_add_single_of_le β i (hareg k) hN
  have hlow := hvel β hβ k
  have htop := hvel (β + Pi.single i (1 : ℕ)) hβi k
  rw [hlow] at hpeel
  rw [coordDerivX_const_mul i (Complex.I ^ (∑ j, β j)) hdiff] at hpeel
  rw [htop, sum_multiIndex_add_single] at hpeel
  funext ζ
  have hζ := congrFun hpeel ζ
  have hcancel : Complex.I ^ (∑ j, β j) * (Complex.I *
      a (β + Pi.single i (1 : ℕ)) k (xToEuclidean ζ))
      = Complex.I ^ (∑ j, β j) * coordDerivX i (fun z : X d => a β k (xToEuclidean z)) ζ := by
    rw [← hζ, pow_succ]
    ring
  exact (mul_left_cancel₀ hI hcancel).symm

/-! ## Every derivative, at a finite budget -/

/-- **The naming equation read from a shifted base index**, at a finite regularity budget.

    ∂^γ a_β  =  i^{|γ|}·a_{β + γ} ,      whenever `β + γ` is retained and `|β| + |γ| + 1 ≤ N` .

The finite-order twin of `Limit.iteratedCoordDerivX_moment`.  The induction is unchanged — it peels
one *outermost* derivative at a time and so never needs Clairaut — and the budget is exact at every
step: peeling `γ = γ' + e_i` off the `β`-th fibre spends `|γ'| + 2 = |γ| + 1` of that fibre's
regularity, which `contDiff_moment_fibre_of_le` supplies from `|β| + (|γ| + 1) ≤ N`.

Faithfulness: exact (helper; no source label). -/
theorem iteratedCoordDerivX_moment_of_le {Q N : ℕ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hareg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    (k : LatticeVec d) :
    ∀ (n : ℕ) (β γ : Fin d → ℕ), (∑ i, γ i) = n → β + γ ∈ multiIndexLeDeg d Q →
      (∑ i, β i) + (∑ i, γ i) + 1 ≤ N →
      iteratedCoordDerivX γ (fun ζ : X d => a β k (xToEuclidean ζ))
        = fun ζ : X d => Complex.I ^ (∑ i, γ i) * a (β + γ) k (xToEuclidean ζ) := by
  intro n
  induction n with
  | zero =>
    intro β γ hγ _ _
    have hz : γ = (fun _ => 0) := by
      funext i
      have := Finset.sum_eq_zero_iff.mp hγ i (Finset.mem_univ i)
      omega
    subst hz
    have hb : (β + fun _ : Fin d => (0 : ℕ)) = β := by funext j; simp
    rw [iteratedCoordDerivX_zero]
    funext ζ
    rw [hb]
    simp
  | succ n ih =>
    intro β γ hγ hmem hbudget
    have hne : (∑ i, γ i) ≠ 0 := by omega
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    set γ' : Fin d → ℕ := γ - Pi.single i (1 : ℕ) with hγ'def
    have hγγ' : γ' + Pi.single i (1 : ℕ) = γ := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [hγ'def, Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        omega
      · simp only [hγ'def, Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hj]
        omega
    have hsum' : (∑ j, γ' j) = n := by
      have h := sum_multiIndex_add_single γ' i
      rw [hγγ'] at h
      omega
    have hβ : β ∈ multiIndexLeDeg d Q := by
      rw [mem_multiIndexLeDeg] at hmem ⊢
      rw [sum_add_multiIndex] at hmem
      omega
    have hmem' : β + γ' ∈ multiIndexLeDeg d Q := by
      rw [mem_multiIndexLeDeg] at hmem ⊢
      rw [sum_add_multiIndex] at hmem ⊢
      omega
    have hmemStep : (β + γ') + Pi.single i (1 : ℕ) ∈ multiIndexLeDeg d Q := by
      have hid : (β + γ') + Pi.single i (1 : ℕ) = β + γ := by
        rw [add_assoc, hγγ']
      rw [hid]
      exact hmem
    have hsumβγ' : (∑ j, (β + γ') j) = (∑ j, β j) + n := by
      rw [sum_add_multiIndex, hsum']
    have hsm : ContDiff ℝ ((n + 2 : ℕ) : WithTop ℕ∞)
        (fun ζ : X d => a β k (xToEuclidean ζ)) :=
      contDiff_moment_fibre_of_le hvel hareg hβ (by omega) k
    have hpeel : iteratedCoordDerivX γ (fun ζ : X d => a β k (xToEuclidean ζ))
        = coordDerivX i
            (iteratedCoordDerivX γ' (fun ζ : X d => a β k (xToEuclidean ζ))) := by
      rw [← hγγ']
      exact iteratedCoordDerivX_add_single_of_le γ' i hsm (by omega)
    rw [hpeel, ih β γ' hsum' hmem' (by omega)]
    have hone : ContDiff ℝ ((1 : ℕ) : WithTop ℕ∞)
        (fun ζ : X d => a (β + γ') k (xToEuclidean ζ)) :=
      contDiff_moment_fibre_of_le hvel hareg hmem' (by omega) k
    have hdiff : Differentiable ℝ (fun ζ : X d => a (β + γ') k (xToEuclidean ζ)) :=
      hone.differentiable (by simp)
    rw [coordDerivX_const_mul i (Complex.I ^ (∑ j, γ' j)) hdiff,
      coordDerivX_moment_of_le hvel hareg i hmemStep (by omega) k]
    funext ζ
    have hidx : (β + γ') + Pi.single i (1 : ℕ) = β + γ := by rw [add_assoc, hγγ']
    rw [hidx, ← mul_assoc, ← pow_succ, hsum', hγ]

/-- **The shifted family is again a velocity-moment family**, at a finite regularity budget.

The finite-order twin of `Limit.isVelocityMomentFamilyOn_shift`.  Its zeroth member is `a β`, so
`FieldTrace.fiber_sup_le_moment_sum_on` applied to it is a pointwise bound on `a β`.

Faithfulness: exact (helper; no source label). -/
theorem isVelocityMomentFamilyOn_shift_of_le {Q N q : ℕ}
    {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hareg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Q) (hN : (∑ i, β i) + q + 1 ≤ N) :
    IsVelocityMomentFamilyOn (multiIndexLeDeg d q) (fun γ => a (β + γ)) := by
  intro γ hγ k
  simp only [add_zero]
  have hdeg : (∑ i, γ i) ≤ q := by rwa [mem_multiIndexLeDeg] at hγ
  exact iteratedCoordDerivX_moment_of_le hvel hareg k (∑ i, γ i) β γ rfl
    (add_mem_multiIndexLeDeg hβ hγ) (by omega)

/-! ## The `S3` bundle at a retained moment, at a finite budget -/

/-- **The order-`q` Sobolev bundle of the `β`-th weighted fibre**, at a finite regularity budget.

The finite-order twin of `Limit.s3RegX_moment`.  Budget: `|β| + q + 2 ≤ N`, which at `N = Q + 2` is
`|β| + q ≤ Q` — the trace budget the statement already carries.

Faithfulness: exact (helper; no source label). -/
theorem s3RegX_moment_of_le {Q N q : ℕ} {q0 : ℝ} (H : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) H)
    (hareg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => H 0 m (xToEuclidean ζ)))
    (hmeasfib : ∀ α ∈ multiIndexLeDeg d Q, ∀ k : LatticeVec d,
      AEStronglyMeasurable (H α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2mid : ∀ α ∈ multiIndexLeDeg d Q, ∀ k : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖H α k ξ‖) ^ 2))
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Q) (hN : (∑ i, β i) + q + 2 ≤ N)
    (k : LatticeVec d) :
    S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight q0 0 0 k (xToEuclidean ζ) : ℝ) : ℂ) * H β k (xToEuclidean ζ)) := by
  have hβmem : β ∈ multiIndexLeDeg d Q := by
    rw [mem_multiIndexLeDeg]
    omega
  have hsm : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞)
      (fun ζ : X d => H β k (xToEuclidean ζ)) :=
    contDiff_moment_fibre_of_le hvel hareg hβmem (by omega) k
  have hbundle := s3RegX_flat_of_fibre_L2 (sig := pmidOf q0 d) q (fun γ => H (β + γ))
    (isVelocityMomentFamilyOn_shift_of_le hvel hareg hβ (by omega)) k
    (by simpa using hsm)
    (fun γ hγ => hmeasfib (β + γ) (add_mem_multiIndexLeDeg hβ hγ) k)
    (fun γ hγ => hL2mid (β + γ) (add_mem_multiIndexLeDeg hβ hγ) k)
  rw [pmidOf_sub_succ] at hbundle
  simpa using hbundle

/-! ## The pointwise bound at a retained moment, at a finite budget -/

/-- **The Sobolev sup trace at a retained moment, with the weight kept**, at a finite regularity
budget:

    ⟨k, η⟩^{q₀}·‖H_β(k, η)‖  ≤  C_sup(d, q, 0, 0, q₀)·‖H‖_{X_low} ,     |β| + q ≤ Q ,  d < 2q .

The weighted form is the load-bearing one: its left-hand side is literally
`Limit.EnvBound q₀ (C_sup·‖H‖_{X_low}) (H β)`, i.e. a `(k, η)`-uniform *pointwise envelope at order
`q₀`* — the object the register entry `MATH-P15a-uniqueness-assembly` residual (b) says an `X_low`
class cannot supply.  It can, on the shortened range `|β| + q ≤ Q`, because the class carries the
naming equations and the `S3` bundle alongside the integrated control.

This is the finite-order twin of `Limit.norm_moment_le_xlowNorm`'s own intermediate step, and the
one form of it a member of `Limit.UnregClass` can supply: the class carries
`ContDiff ℝ (⌊P.m⌋ + 2)` and not `ContDiff ℝ ∞`.  Every hypothesis below is a class field or an
immediate consequence of one — `hvel` is `UnregProfileSolution.hvel` truncated, `hareg` is
`UnregClass.hareg`, `hmeasfib` is `UnregProfileSolution.measFibre`, `hL2mid` is `UnregClass.hL2`
and `hfin` is `UnregClass.hfin0`.

`hmeasfib` is asserted only on the **retained** range `|α| ≤ ⌊P.m⌋`, which is all the proof reads
(the shift chain stays inside it, by `Limit.add_mem_multiIndexLeDeg`).  That is what lets the
horizon-indexed `Limit.UnregProfileSolutionOn.measFibre` — truncated in `α`, because off the
retained range the `ε`-limit family is a junk filter limit — feed this trace unchanged.

Faithfulness: exact (`lem:P11-sup` read at a shifted base index and a finite budget; no source
label). -/
theorem sobolevWeight_mul_norm_moment_le_xlowNorm_of_le (P : LDParameters d) {q0 : ℝ}
    {q N : ℕ} (hq : d < 2 * q) (H : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) H)
    (hareg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => H 0 m (xToEuclidean ζ)))
    (hmeasfib : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k : LatticeVec d,
      AEStronglyMeasurable (H α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2mid : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖H α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (H α)) ≠ ⊤)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (hN : (∑ i, β i) + q + 2 ≤ N)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    sobolevWeight q0 k eta * ‖H β k eta‖
      ≤ Csup d q 0 0 q0 * xlowNorm P q0 (fun α => mixedCoeffUncurry (H α)) := by
  have hL2low : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k' : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevWeight q0 k' ξ * ‖H α k' ξ‖) ^ 2) := by
    intro α hα k'
    have h := integrable_gevreyFibre_sq_sub (sig := pmidOf q0 d) (lam := 0) (s := 0) k'
      (H α) (hmeasfib α hα k') (hL2mid α hα k')
    rw [pmidOf_sub_succ] at h
    simpa only [sobolevGevreyWeight_zero_zero] using h
  have htrace := fiber_sup_le_moment_sum_on (mu := 0) (p := 0) (r := q0) q hq
    (le_refl (0 : ℝ)) zero_le_one (fun γ => H (β + γ))
    (isVelocityMomentFamilyOn_shift_of_le hvel hareg hβ (by omega))
    (fun k' => by
      simpa using s3RegX_moment_of_le (q0 := q0) (N := N) H hvel hareg hmeasfib hL2mid hβ hN k')
    k
    (fun γ hγ => by
      simpa only [sobolevGevreyWeight_zero_zero] using
        hL2low (β + γ) (add_mem_multiIndexLeDeg hβ hγ) k)
    eta
  simp only [add_zero, sobolevGevreyWeight_zero_zero] at htrace
  have hinj : Set.InjOn (fun γ : Fin d → ℕ => β + γ) ↑(multiIndexLeDeg d q) :=
    fun _ _ _ _ h => add_left_cancel h
  have himg : (multiIndexLeDeg d q).image (fun γ => β + γ)
      ⊆ multiIndexLeDeg d (Nat.floor P.m) := by
    intro α hα
    rw [Finset.mem_image] at hα
    obtain ⟨γ, hγ, hrfl⟩ := hα
    rw [← hrfl]
    exact add_mem_multiIndexLeDeg hβ hγ
  have hsum : ∑ γ ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq q0 (H (β + γ)) k)
      ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (H α)) := by
    have hstep1 : ∑ γ ∈ multiIndexLeDeg d q, Real.sqrt (fibreSq q0 (H (β + γ)) k)
        = ∑ α ∈ (multiIndexLeDeg d q).image (fun γ => β + γ),
            Real.sqrt (fibreSq q0 (H α) k) := by
      rw [Finset.sum_image hinj]
    have hstep2 : ∑ α ∈ (multiIndexLeDeg d q).image (fun γ => β + γ),
          Real.sqrt (fibreSq q0 (H α) k)
        ≤ ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), Real.sqrt (fibreSq q0 (H α) k) :=
      Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Real.sqrt_nonneg _
    have hstep3 : ∑ α ∈ multiIndexLeDeg d (Nat.floor P.m), Real.sqrt (fibreSq q0 (H α) k)
        ≤ xlowNorm P q0 (fun α => mixedCoeffUncurry (H α)) := by
      rw [xlowNorm_def]
      exact Finset.sum_le_sum fun α hα =>
        sqrt_fibreSq_le_sobolevNormQ q0 (H α) k (fun k' => hL2low α hα k') (hfin α hα)
    calc _ = _ := hstep1
      _ ≤ _ := hstep2
      _ ≤ _ := hstep3
  have htrace' : sobolevWeight q0 k eta * ‖H β k eta‖
      ≤ Csup d q 0 0 q0 * ∑ γ ∈ multiIndexLeDeg d q,
          Real.sqrt (fibreSq q0 (H (β + γ)) k) := htrace
  exact htrace'.trans (mul_le_mul_of_nonneg_left hsum (Csup_pos d q hq 0 0 q0).le)

/-- **The Sobolev sup trace at a retained moment**, at a finite regularity budget:

    ‖H_β(k, η)‖  ≤  C_sup(d, q, 0, 0, q₀)·‖H‖_{X_low} ,     |β| + q ≤ Q ,  d < 2q .

The unweighted corollary of `sobolevWeight_mul_norm_moment_le_xlowNorm_of_le`, discarding
`⟨k,η⟩^{q₀} ≥ 1`.  **The right-hand side is a genuine constant**: it does not depend on `k`, on
`η`, or on the time at which the family is read.  That is what `Limit.ShearSummable` needs — it
compares a shifted shear against the field's `ℓ¹` mass, and wants a majorant uniform in the
summation variable.

Faithfulness: exact (`lem:P11-sup` read at a shifted base index and a finite budget; no source
label). -/
theorem norm_moment_le_xlowNorm_of_le (P : LDParameters d) {q0 : ℝ} (hq0 : 0 ≤ q0)
    {q N : ℕ} (hq : d < 2 * q) (H : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d (Nat.floor P.m)) H)
    (hareg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => H 0 m (xToEuclidean ζ)))
    (hmeasfib : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k : LatticeVec d,
      AEStronglyMeasurable (H α k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hL2mid : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m), ∀ k : LatticeVec d,
      Integrable (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight (pmidOf q0 d) 0 0 k ξ * ‖H α k ξ‖) ^ 2))
    (hfin : ∀ α ∈ multiIndexLeDeg d (Nat.floor P.m),
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (H α)) ≠ ⊤)
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Nat.floor P.m)
    (hN : (∑ i, β i) + q + 2 ≤ N)
    (k : LatticeVec d) (eta : EuclideanSpace ℝ (Fin d)) :
    ‖H β k eta‖ ≤ Csup d q 0 0 q0 * xlowNorm P q0 (fun α => mixedCoeffUncurry (H α)) := by
  have hone : 1 ≤ sobolevWeight q0 k eta := one_le_sobolevWeight hq0 k eta
  refine le_trans (le_mul_of_one_le_left (norm_nonneg _) hone) ?_
  exact sobolevWeight_mul_norm_moment_le_xlowNorm_of_le P hq H hvel hareg hmeasfib
    hL2mid hfin hβ hN k eta

end

end Limit

end LandauDamping
