import LandauDamping.Limit.Existence.Barrier.Cancellation
import LandauDamping.Limit.Existence.Continuity
import LandauDamping.Limit.Existence.Duhamel

/-!
# P20 barrier — the vector field is equivariant for conjugate reflection

`_formalization/p20_apriori_barrier.blueprint.md` §5, the paragraph that reads

> Whether conjugate symmetry of `w` itself must be hypothesised or can be propagated from `c_in`
> depends on branch C: under (C-i)/(C-ii) it propagates through `Limit.duhamel_unique_long`.

This module supplies what that propagation needs. Item 7 (`lem:P00-L2`, the exact `L²`
cancellation) requires the solution to be conjugate-symmetric, and the barrier's quantified `w`
carries no such hypothesis; the only way to obtain it is to observe that the **reflected** field

    (𝒞w)(t)(k, η)  :=  conj( w(t)(−k, −η) )

solves the *same* Duhamel problem with the *same* datum, and then to invoke uniqueness.

## Equivariance, not preservation — and why the landed lemmas do not suffice

`Gevrey/Nonlinear/Cancellation/Realness.lean` proves that `S_ε`, `Ĵ_ε`, `ρ̂_ε` and `Ê_ε`
**preserve** conjugate symmetry: a fixed point of `𝒞` is mapped to a fixed point of `𝒞`. That is
not what the uniqueness argument needs. To know that `𝒞w` solves the equation one needs the
operator identity

    R_ε[f⁰](t, 𝒞c)  =  𝒞( R_ε[f⁰](t, c) )     for **every** `c` ,

which is *equivariance*. Equivariance implies preservation and not conversely, and every landed
statement in `Realness.lean` is the weaker one — so the chain is re-run here in the equivariant
form. The proofs are the same computations: the `ξ ↦ −ξ` change of variables in the heat
convolution (`FieldTrace.thetaepsHeat_neg`, `FieldTrace.Pieps_neg`), evenness of the Gaussian
symbol (`Nonlinear.sepsSymbol_neg`), the sign flip of the streaming symbol
(`Limit.conj_dtSymbol`), and — the one genuinely new step — the reindexing `ℓ ↦ −ℓ` of the shear
sum, which needs `tsum_star` and `Equiv.tsum_eq` because `Limit.shearDot` is a `tsum` over the
lattice rather than a finite sum.

## Where the hypotheses on `Ŵ` and on `f⁰` enter

Exactly twice, and both are the blueprint's already-disclosed added hypotheses:
`hWconj : Ŵ(−ℓ) = conj(Ŵ(ℓ))` is `MATH-P08-Wreal` (this is that register entry's **seventh**
consumer, and the third inside P00 itself, after blueprint items 6 and 7), and `𝒞(f⁰_0) = f⁰_0`
is the conjugate symmetry of the equilibrium's zeroth moment.
Neither is a decay or regularity assumption: the whole module is exact algebra plus two
measure-preserving changes of variables, and **no** integrability, summability, continuity or
envelope hypothesis appears anywhere in it. Where an integral or a `tsum` diverges both sides take
the same Mathlib junk value, because the reflection is measure-preserving and `star` is continuous.

## Interval and regime

Every `d`, every `ε` (**no** `0 < ε`), every real `t` with no sign condition, every coefficient
field. `Limit.conjRefl` is an involution on `MixedCoeffField d d` and every statement below is an
identity, not an estimate.

## Source

No source label. The source asserts the realness of the regularized field in one clause
(*"`F` real-valued, since `W` and `ρ_ε` give a real field"*), which `ass:P00-potential` as landed
does not supply; `MATH-P08-Wreal` records that, and this module is the operator-level form of the
same fact.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory PeriodicBox

open scoped ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## The reflection operator -/

/-- **Conjugate reflection** `(𝒞c)(k, η) = conj(c(−k, −η))`: the involution whose fixed points are
the conjugate-symmetric fields, i.e. (in the source's reading) the coefficient families of
real-valued functions. -/
def conjRefl (c : MixedCoeffField d d) : MixedCoeffField d d :=
  fun k η => (starRingEnd ℂ) (c (-k) (-η))

theorem conjRefl_apply (c : MixedCoeffField d d) (k : LatticeVec d)
    (η : EuclideanSpace ℝ (Fin d)) : conjRefl c k η = (starRingEnd ℂ) (c (-k) (-η)) := rfl

/-- `𝒞` is an involution. -/
theorem conjRefl_conjRefl (c : MixedCoeffField d d) : conjRefl (conjRefl c) = c := by
  funext k η
  simp [conjRefl]

/-- **Conjugate symmetry is exactly being a fixed point of `𝒞`.** The pointwise spelling is the one
`Limit.re_coeffPairing_regQuad_eq_zero` (item 7) consumes; the operator spelling is the one this
module's equivariance statements produce. -/
theorem conjRefl_eq_iff (c : MixedCoeffField d d) :
    conjRefl c = c ↔ ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      c (-k) (-η) = (starRingEnd ℂ) (c k η) := by
  constructor
  · intro h k η
    have := congrFun (congrFun h k) η
    rw [conjRefl_apply] at this
    rw [← this]
    simp
  · intro h
    funext k η
    rw [conjRefl_apply, h k η]
    simp

/-! ## Equivariance of the regularizer -/

/-- **`Ĵ_ε` commutes with conjugate reflection.** The `ξ ↦ −ξ` change of variables in the heat
convolution, licensed by the evenness of `Θ_ε` and of `Π_ε`; the equivariant form of
`Nonlinear.conjSymmetric_Jeps`, with no hypothesis on `c` at all.

Regime: every `d`, every `ε`, every field. Both sides take the same junk value where the
convolution integral diverges, the reflection being measure preserving. -/
theorem Jeps_conjRefl (ε : ℝ) (c : MixedCoeffField d d) :
    Jeps ε (conjRefl c) = conjRefl (Jeps ε c) := by
  haveI hneg : (volume : Measure (EuclideanSpace ℝ (Fin d))).IsNegInvariant :=
    Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  funext k η
  have hL : (∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (η - ξ) : ℂ) * conjRefl c k ξ)
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (η + ξ) : ℂ) * (starRingEnd ℂ) (c (-k) ξ) := by
    have hself := integral_neg_eq_self
      (fun ζ : EuclideanSpace ℝ (Fin d) =>
        (thetaepsHeat ε (η + ζ) : ℂ) * (starRingEnd ℂ) (c (-k) ζ))
      (volume : Measure (EuclideanSpace ℝ (Fin d)))
    rw [← hself]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hsub : η + -ξ = η - ξ := by abel
    simp only [conjRefl_apply, hsub]
  have hR : (starRingEnd ℂ) (∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (-η - ξ) : ℂ) * c (-k) ξ)
      = ∫ ξ : EuclideanSpace ℝ (Fin d),
        (thetaepsHeat ε (η + ξ) : ℂ) * (starRingEnd ℂ) (c (-k) ξ) := by
    have hc : (∫ ξ : EuclideanSpace ℝ (Fin d),
          (starRingEnd ℂ) ((thetaepsHeat ε (-η - ξ) : ℂ) * c (-k) ξ))
        = (starRingEnd ℂ) (∫ ξ : EuclideanSpace ℝ (Fin d),
          (thetaepsHeat ε (-η - ξ) : ℂ) * c (-k) ξ) := integral_conj
    rw [← hc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hsub : (-η : EuclideanSpace ℝ (Fin d)) - ξ = -(η + ξ) := by abel
    simp only [map_mul, Complex.conj_ofReal, hsub, thetaepsHeat_neg]
  rw [conjRefl_apply (Jeps ε c) k η, Jeps_apply, Jeps_apply, hL, map_mul, Complex.conj_ofReal,
    Pieps_neg, hR]

/-- **The density trace is equivariant**, the on-line evaluation `η = t·ℓ` following the sign of the
mode: `ρ̂_ε[𝒞c](t, ℓ) = conj(ρ̂_ε[c](t, −ℓ))`. -/
theorem densityTrace_conjRefl (ε : ℝ) (c : MixedCoeffField d d) (t : ℝ) (l : LatticeVec d) :
    densityTrace ε (conjRefl c) t l = (starRingEnd ℂ) (densityTrace ε c t (-l)) := by
  rw [densityTrace_def, densityTrace_def, latticeToEuclidean_neg, smul_neg]
  have h := congrFun (congrFun (Jeps_conjRefl ε c) l) (t • latticeToEuclidean l)
  rw [h, conjRefl_apply]

/-- **The regularized field coefficient is equivariant**, given only that `Ŵ` is
conjugate-symmetric: `Ê_ε[𝒞c](t, ℓ)_j = conj(Ê_ε[c](t, −ℓ)_j)`.

⚠ **`MATH-P08-Wreal`'s seventh consumer, in that register entry's own count.** The hypothesis
`hWconj` is strictly weaker than the `Ŵ` real *and* even of
`Nonlinear.fieldCoeff_conjSymmetric`, and is the form `Limit.bareFieldCoeff_conj` and the whole
P15a cancellation chain carry. -/
theorem fieldCoeff_conjRefl (ε : ℝ) {W : LatticeVec d → ℂ}
    (hWconj : ∀ l : LatticeVec d, W (-l) = (starRingEnd ℂ) (W l))
    (c : MixedCoeffField d d) (t : ℝ) (l : LatticeVec d) (j : Fin d) :
    fieldCoeff ε W (conjRefl c) t l j = (starRingEnd ℂ) (fieldCoeff ε W c t (-l) j) := by
  have hd := densityTrace_conjRefl ε c t l
  have hkj : ((((-l) j : ℤ) : ℂ)) = -(((l j : ℤ) : ℂ)) := by simp
  rw [fieldCoeff_apply, fieldCoeff_apply, hd, hWconj l, hkj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_conj, map_intCast]
  ring

/-! ## Equivariance of the two symbols -/

/-- **`S_ε` commutes with conjugate reflection**, its symbol being real and even. -/
theorem Seps_conjRefl (ε : ℝ) (c : MixedCoeffField d d) :
    Seps ε (conjRefl c) = conjRefl (Seps ε c) := by
  funext k η
  rw [Seps_apply, conjRefl_apply, conjRefl_apply (Seps ε c) k η, Seps_apply, map_mul,
    Complex.conj_ofReal, Nonlinear.sepsSymbol_neg]

/-- **The streaming symbol reflects to its own conjugate**, `p_j(−k, −η) = conj(p_j(k, η))`. It is
`i` times a real number that is odd in `(k, η)`, so reflecting it and conjugating it are the same
operation — which is the sign bookkeeping the equivariance of `regQuad` turns on. -/
theorem dtSymbol_neg_neg (t : ℝ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    Nonlinear.dtSymbol t (-k) (-η) j = (starRingEnd ℂ) (Nonlinear.dtSymbol t k η j) := by
  rw [conj_dtSymbol, Nonlinear.dtSymbol_apply, Nonlinear.dtSymbol_apply, latticeToEuclidean_neg,
    smul_neg, sub_neg_eq_add]
  have harg : ((-η + t • latticeToEuclidean k) j : ℝ) = -((η - t • latticeToEuclidean k) j) := by
    simp
    ring
  rw [harg]
  push_cast
  ring

/-- **Multiplication by the streaming symbol commutes with conjugate reflection.** -/
theorem dtMul_conjRefl (t : ℝ) (c : MixedCoeffField d d) (j : Fin d) :
    dtMul t (conjRefl c) j = conjRefl (dtMul t c j) := by
  funext k η
  rw [dtMul_apply, conjRefl_apply, conjRefl_apply (dtMul t c j) k η, dtMul_apply, map_mul,
    dtSymbol_neg_neg, Complex.conj_conj]

/-! ## Equivariance of the shear product

The one step that is not pointwise algebra: the mode sum has to be reindexed by `ℓ ↦ −ℓ`, and the
conjugation has to be pulled out of a `tsum`. Both are unconditional — `tsum_star` because `star` is
a continuous additive equivalence, and `Equiv.tsum_eq` because negation is an equivalence of the
lattice — so no summability hypothesis appears, and the divergent branch is handled by both sides
taking the same junk value. -/

/-- **The shear product is equivariant**, given that the field is conjugate-symmetric mode by mode
and that each factor of the vector family reflects to the corresponding factor. -/
theorem shearDot_conjRefl (t : ℝ) (E E' : LatticeVec d → Fin d → ℂ)
    (u u' : Fin d → MixedCoeffField d d)
    (hE : ∀ (l : LatticeVec d) (j : Fin d), E' l j = (starRingEnd ℂ) (E (-l) j))
    (hu : ∀ j : Fin d, u' j = conjRefl (u j)) :
    shearDot t E' u' = conjRefl (shearDot t E u) := by
  funext k η
  set F : LatticeVec d → ℂ := fun l => ∑ j : Fin d,
    E l j * u j ((-k) - l) ((-η) - t • latticeToEuclidean l) with hFdef
  have hterm : ∀ l : LatticeVec d,
      (∑ j : Fin d, E' l j * u' j (k - l) (η - t • latticeToEuclidean l))
        = (starRingEnd ℂ) (F (-l)) := by
    intro l
    rw [hFdef]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (-k) - (-l) = -(k - l) := by abel
    have h2 : (-η) - t • latticeToEuclidean (-l) = -(η - t • latticeToEuclidean l) := by
      rw [latticeToEuclidean_neg, smul_neg]
      abel
    rw [hE l j, hu j, h1, h2, conjRefl_apply, map_mul]
  have hsum : (∑' l : LatticeVec d,
      ∑ j : Fin d, E' l j * u' j (k - l) (η - t • latticeToEuclidean l))
        = ∑' l : LatticeVec d, (starRingEnd ℂ) (F (-l)) := tsum_congr hterm
  have hreindex : (∑' l : LatticeVec d, (starRingEnd ℂ) (F (-l)))
      = ∑' l : LatticeVec d, (starRingEnd ℂ) (F l) :=
    Equiv.tsum_eq (Equiv.neg (LatticeVec d)) (fun l => (starRingEnd ℂ) (F l))
  have hstar : (∑' l : LatticeVec d, (starRingEnd ℂ) (F l))
      = (starRingEnd ℂ) (∑' l : LatticeVec d, F l) := (tsum_star (f := F)).symm
  rw [shearDot_apply, conjRefl_apply (shearDot t E u) k η, shearDot_apply, hsum, hreindex, hstar,
    hFdef]

/-! ## The vector field -/

/-- **The background term is equivariant**, given a conjugate-symmetric potential and a
conjugate-symmetric family `g`. -/
theorem regBg_conjRefl (ε : ℝ) {W : LatticeVec d → ℂ}
    (hWconj : ∀ l : LatticeVec d, W (-l) = (starRingEnd ℂ) (W l)) (t : ℝ)
    (c : MixedCoeffField d d) (g : Fin d → MixedCoeffField d d)
    (hg : ∀ j : Fin d, conjRefl (g j) = g j) :
    regBg ε W t (conjRefl c) g = conjRefl (regBg ε W t c g) := by
  rw [regBg, regBg]
  exact shearDot_conjRefl t (fieldCoeff ε W c t) (fieldCoeff ε W (conjRefl c) t) g g
    (fun l j => fieldCoeff_conjRefl ε hWconj c t l j) (fun j => (hg j).symm)

/-- **The quadratic term is equivariant**, given only a conjugate-symmetric potential. Both
occurrences of `S_ε` and the streaming factor are handled by the symbol lemmas above; the datum
enters twice — once through the field and once through the shifted factor — and both are covered by
the same reflection. -/
theorem regQuad_conjRefl (ε : ℝ) {W : LatticeVec d → ℂ}
    (hWconj : ∀ l : LatticeVec d, W (-l) = (starRingEnd ℂ) (W l)) (t : ℝ)
    (c : MixedCoeffField d d) :
    regQuad ε W t (conjRefl c) = conjRefl (regQuad ε W t c) := by
  have hinner : shearDot t (fieldCoeff ε W (conjRefl c) t) (dtMul t (Seps ε (conjRefl c)))
      = conjRefl (shearDot t (fieldCoeff ε W c t) (dtMul t (Seps ε c))) := by
    refine shearDot_conjRefl t (fieldCoeff ε W c t) (fieldCoeff ε W (conjRefl c) t)
      (dtMul t (Seps ε c)) (dtMul t (Seps ε (conjRefl c)))
      (fun l j => fieldCoeff_conjRefl ε hWconj c t l j) (fun j => ?_)
    rw [Seps_conjRefl]
    exact dtMul_conjRefl t (Seps ε c) j
  rw [regQuad, regQuad, hinner, Seps_conjRefl]

/-- **The `α = 0` vector field of `eq:reg-profile` is equivariant for conjugate reflection:**

    R_ε[f⁰](t, 𝒞c)  =  𝒞( R_ε[f⁰](t, c) ) ,

for every `c`, given a conjugate-symmetric potential and a conjugate-symmetric equilibrium.

This is the identity that lets `Limit.duhamel_unique_long` propagate conjugate symmetry from the
datum to the solution, which is how item 7's hypothesis on `w` is discharged at the barrier
(`Limit/Existence/Barrier/Main.lean`).

Regime: every `d`, every `ε` (no sign condition), every real `t`, every field. Faithfulness: exact
(a helper; no source label — `MATH-P08-Wreal`). -/
theorem regProfileRhsZero_conjRefl (ε : ℝ) {W : LatticeVec d → ℂ}
    (hWconj : ∀ l : LatticeVec d, W (-l) = (starRingEnd ℂ) (W l))
    {f0 : (Fin d → ℕ) → MixedCoeffField d d} (hf0conj : conjRefl (f0 0) = f0 0) (t : ℝ)
    (c : MixedCoeffField d d) :
    regProfileRhsZero ε W f0 t (conjRefl c) = conjRefl (regProfileRhsZero ε W f0 t c) := by
  -- the velocity gradient of the equilibrium is conjugate-symmetric, componentwise
  have hg : ∀ j : Fin d, conjRefl (gradVCoeff f0 0 j) = gradVCoeff f0 0 j := by
    intro j
    funext m ζ
    have hf := congrFun (congrFun hf0conj (-m)) (-ζ)
    rw [conjRefl_apply] at hf
    rw [conjRefl_apply, gradVCoeff_zero_apply, gradVCoeff_zero_apply]
    have hζ : (((-ζ : EuclideanSpace ℝ (Fin d)) j : ℝ) : ℂ) = -((ζ j : ℝ) : ℂ) := by
      simp
    rw [hζ]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    rw [← hf]
    simp
  have hbg := regBg_conjRefl ε hWconj t c (gradVCoeff f0 0) hg
  have hqd := regQuad_conjRefl ε hWconj t c
  funext k η
  rw [regProfileRhsZero_apply, conjRefl_apply, regProfileRhsZero_apply]
  have h1 := congrFun (congrFun hbg k) η
  have h2 := congrFun (congrFun hqd k) η
  rw [h1, h2, conjRefl_apply, conjRefl_apply]
  simp

end

end Limit

end LandauDamping
