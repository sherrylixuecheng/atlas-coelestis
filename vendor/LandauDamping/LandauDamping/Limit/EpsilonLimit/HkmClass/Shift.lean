import LandauDamping.Limit.Profile.Solution
import LandauDamping.Base.FieldTrace.FieldBound.ModeDerivatives

/-!
# R9 Stage 1a — the shifted velocity-moment family

`FieldTrace.fiber_sup_le_moment_sum_on` reads a velocity-moment family `a` and returns a *pointwise*
bound on its **zeroth** member `a 0`, paid for by the `L²` fibres of the members `a α`, `|α| ≤ q`.
Every use of it in this development is therefore at `α = 0`, and
`Limit/EpsilonLimit/PointwiseRep.lean`'s scope note records that as a hard limitation.

It is not one.  If `a` is a velocity-moment family through total degree `Q`, then for each fixed
`β` the **shifted** family

    a^{(β)} : γ ↦ a (β + γ)

is again a velocity-moment family, through total degree `Q − |β|`, and its zeroth member is `a β`.
So the embedding applies verbatim at `a β`, at the cost of `|β| + q ≤ Q` instead of `q ≤ Q`.

That is the whole content of this module, and it is pure multi-index calculus: no estimate, no
measure theory, and no hypothesis beyond the naming equations themselves and smoothness of the
zeroth fibre.

## The three steps

* `Limit.contDiff_moment_fibre` — every *named* moment fibre is smooth, not just the zeroth one:
  `a β` is `(i^{|β|})⁻¹` times an iterated coordinate derivative of `a 0`, and
  `FieldTrace.contDiff_iteratedCoordDerivX` does the rest.  This is what supplies the `hsm` slot of
  `FieldTrace.s3RegX_weightMul_of_fibre_bounds` at a shifted index, where no class field carries it.
* `Limit.coordDerivX_moment` — one coordinate derivative of a named moment is the next moment,
  `∂_i a_β = i · a_{β+e_i}`.  Obtained by peeling `FieldTrace.iteratedCoordDerivX_add_single` off
  the naming equation at `β + e_i` and cancelling the nonzero constant `i^{|β|}`.
* `Limit.iteratedCoordDerivX_moment` — the same statement at an arbitrary multi-index `γ`, by
  induction on `|γ|`.

**No Clairaut is used and none is needed.**  The induction peels one *outermost* derivative at a
time through `iteratedCoordDerivX_add_single`, which is an identity about the fixed fold order of
`CoordSobolev.iteratedCoordDerivX`, not a commutation.  That matters: the limiting family this
machinery is built for is only finitely differentiable, and a commutation argument would need
`ContDiff ℝ ∞` of an object that does not have it.

## Interval and regime

No time, no scale, no weight.  Every statement is at one frozen coefficient family, one frozen
lattice mode, and every velocity frequency.  The degree budget is the single arithmetic side
condition `|β| + q ≤ Q`, carried explicitly as `Limit.add_mem_multiIndexLeDeg`.
-/

namespace LandauDamping

namespace Limit

open CoordSobolev CylinderFourier FieldTrace Geometry MultiIndex PeriodicBox

open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## The degree budget -/

/-- The total degree of a sum of multi-indices is the sum of the total degrees. -/
theorem sum_add_multiIndex (β γ : Fin d → ℕ) :
    ∑ i, (β + γ) i = (∑ i, β i) + ∑ i, γ i := by
  simp [Pi.add_apply, Finset.sum_add_distrib]

/-- The shifted index stays inside the retained range exactly when `|β| + q ≤ Q`. -/
theorem add_mem_multiIndexLeDeg {Q q : ℕ} {β γ : Fin d → ℕ}
    (hβ : (∑ i, β i) + q ≤ Q) (hγ : γ ∈ multiIndexLeDeg d q) :
    β + γ ∈ multiIndexLeDeg d Q := by
  rw [mem_multiIndexLeDeg] at hγ ⊢
  rw [sum_add_multiIndex]
  omega

/-- Adding one to a single coordinate adds one to the total degree. -/
theorem sum_multiIndex_add_single (β : Fin d → ℕ) (i : Fin d) :
    ∑ j, ((β + Pi.single i (1 : ℕ) : Fin d → ℕ)) j = (∑ j, β j) + 1 := by
  rw [sum_add_multiIndex]
  simp

/-! ## Smoothness of every named moment fibre -/

/-- **Every named moment fibre is smooth**, not only the zeroth one.

The naming equation reads `a β` off an iterated coordinate derivative of `a 0`, up to the nonzero
constant `i^{|β|}`, and iterated coordinate derivatives of a smooth function are smooth. -/
theorem contDiff_moment_fibre {Q : ℕ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d Q) (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : X d => a β k (xToEuclidean ζ)) := by
  have hI : (Complex.I ^ (∑ i, β i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have h := hvel β hβ k
  have hfun : (fun ζ : X d => a β k (xToEuclidean ζ))
      = fun ζ : X d => (Complex.I ^ (∑ i, β i))⁻¹ *
          iteratedCoordDerivX β (fun z : X d => a 0 k (xToEuclidean z)) ζ := by
    funext ζ
    rw [h]
    rw [← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  rw [hfun]
  exact contDiff_const.mul (contDiff_iteratedCoordDerivX β (hareg k))

/-- **Every named moment fibre is `C^n`, at a finite regularity budget.**

The finite-order twin of `contDiff_moment_fibre`: from `C^N` of the zeroth fibre and the naming
equation at `β`, the `β`-th fibre is `C^n` whenever `|β| + n ≤ N`.  This is the form the
`ε`-limit class needs, where no `C^∞` witness exists at any budget
(`MATH-R9-limit-class-membership` item (b1)).

Faithfulness: exact (helper; no source label). -/
theorem contDiff_moment_fibre_of_le {Q N n : ℕ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hareg : ∀ m : LatticeVec d,
      ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d Q) (hN : (∑ i, β i) + n ≤ N)
    (k : LatticeVec d) :
    ContDiff ℝ (n : WithTop ℕ∞) (fun ζ : X d => a β k (xToEuclidean ζ)) := by
  have hI : (Complex.I ^ (∑ i, β i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have h := hvel β hβ k
  have hfun : (fun ζ : X d => a β k (xToEuclidean ζ))
      = fun ζ : X d => (Complex.I ^ (∑ i, β i))⁻¹ *
          iteratedCoordDerivX β (fun z : X d => a 0 k (xToEuclidean z)) ζ := by
    funext ζ
    rw [h, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]
  rw [hfun]
  exact contDiff_const.mul (contDiff_iteratedCoordDerivX_of_le β (hareg k) hN)

/-! ## One derivative -/

/-- **One coordinate derivative of a named moment is the next moment.**

    ∂_i a_β  =  i · a_{β + e_i} .

Peel `FieldTrace.iteratedCoordDerivX_add_single` off the naming equation at `β + e_i`, rewrite the
inner iterate by the naming equation at `β`, and cancel `i^{|β|}`. -/
theorem coordDerivX_moment {Q : ℕ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    {β : Fin d → ℕ} (i : Fin d)
    (hβi : β + Pi.single i (1 : ℕ) ∈ multiIndexLeDeg d Q) (k : LatticeVec d) :
    coordDerivX i (fun ζ : X d => a β k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I * a (β + Pi.single i (1 : ℕ)) k (xToEuclidean ζ) := by
  have hβ : β ∈ multiIndexLeDeg d Q := by
    rw [mem_multiIndexLeDeg] at hβi ⊢
    rw [sum_multiIndex_add_single] at hβi
    omega
  have hI : (Complex.I ^ (∑ j, β j)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hdiff : Differentiable ℝ (fun ζ : X d => a β k (xToEuclidean ζ)) :=
    (contDiff_moment_fibre hvel hareg hβ k).differentiable (by simp)
  have hpeel := iteratedCoordDerivX_add_single β i (hareg k)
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

/-! ## Every derivative -/

/-- **The naming equation read from a shifted base index**, by induction on `|γ|`.

    ∂^γ a_β  =  i^{|γ|} · a_{β + γ} ,      whenever  `β + γ` is retained.

The induction peels one *outermost* derivative at a time, so it never permutes two coordinate
derivatives and never needs Clairaut — only `FieldTrace.iteratedCoordDerivX_add_single`, which is an
identity about the fold order of `CoordSobolev.iteratedCoordDerivX` itself. -/
theorem iteratedCoordDerivX_moment {Q : ℕ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    (k : LatticeVec d) :
    ∀ (n : ℕ) (β γ : Fin d → ℕ), (∑ i, γ i) = n → β + γ ∈ multiIndexLeDeg d Q →
      iteratedCoordDerivX γ (fun ζ : X d => a β k (xToEuclidean ζ))
        = fun ζ : X d => Complex.I ^ (∑ i, γ i) * a (β + γ) k (xToEuclidean ζ) := by
  intro n
  induction n with
  | zero =>
    intro β γ hγ _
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
    intro β γ hγ hmem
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
      have : (β + γ') + Pi.single i (1 : ℕ) = β + γ := by
        rw [add_assoc, hγγ']
      rw [this]
      exact hmem
    have hsm : ContDiff ℝ ∞ (fun ζ : X d => a β k (xToEuclidean ζ)) :=
      contDiff_moment_fibre hvel hareg hβ k
    have hpeel : iteratedCoordDerivX γ (fun ζ : X d => a β k (xToEuclidean ζ))
        = coordDerivX i
            (iteratedCoordDerivX γ' (fun ζ : X d => a β k (xToEuclidean ζ))) := by
      rw [← hγγ']
      exact iteratedCoordDerivX_add_single γ' i hsm
    rw [hpeel, ih β γ' hsum' hmem']
    have hdiff : Differentiable ℝ (fun ζ : X d => a (β + γ') k (xToEuclidean ζ)) :=
      (contDiff_moment_fibre hvel hareg hmem' k).differentiable (by simp)
    rw [coordDerivX_const_mul i (Complex.I ^ (∑ j, γ' j)) hdiff,
      coordDerivX_moment hvel hareg i hmemStep k]
    funext ζ
    have hidx : (β + γ') + Pi.single i (1 : ℕ) = β + γ := by rw [add_assoc, hγγ']
    rw [hidx, ← mul_assoc, ← pow_succ, hsum', hγ]

/-- **The shifted family is again a velocity-moment family.**

If `a` names its velocity moments through total degree `Q`, then `γ ↦ a (β + γ)` names *its* through
total degree `q`, whenever `|β| + q ≤ Q`.  Its zeroth member is `a β`, so
`FieldTrace.fiber_sup_le_moment_sum_on` applied to it is a pointwise bound on `a β` — the statement
the embedding is normally read as being unable to give away from `β = 0`. -/
theorem isVelocityMomentFamilyOn_shift {Q q : ℕ} {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamilyOn (multiIndexLeDeg d Q) a)
    (hareg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => a 0 m (xToEuclidean ζ)))
    {β : Fin d → ℕ} (hβ : (∑ i, β i) + q ≤ Q) :
    IsVelocityMomentFamilyOn (multiIndexLeDeg d q) (fun γ => a (β + γ)) := by
  intro γ hγ k
  simp only [add_zero]
  exact iteratedCoordDerivX_moment hvel hareg k (∑ i, γ i) β γ rfl
    (add_mem_multiIndexLeDeg hβ hγ)

end

end Limit

end LandauDamping
