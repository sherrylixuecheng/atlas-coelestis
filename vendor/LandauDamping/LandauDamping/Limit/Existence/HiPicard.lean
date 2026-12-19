import LandauDamping.Limit.Existence.HiParam
import LandauDamping.Base.CoordSobolev.ParamIntegralCoord

/-!
# P20b Layer I5, part 1 — the graded Duhamel map and its iterates

Blueprint items 26–29. The graded counterpart of `Limit/Existence/Picard.lean` and of
`Limit/Existence/Local.lean`'s item 25: the Duhamel map's **moments** satisfy the Duhamel identity
at every multi-index, the map preserves the graded class, and every Picard iterate is in it.

## Item 26 is the identity the whole packet exists to prove

    momentOf (duhamelMapZero ε W f⁰ t0 f^in_0 c) t β (k, η)
      = f^in_β (k, η) + ∫_{t0}^{t} R_ε[f⁰](s, momentOf c s)_β (k, η) ds .

Three landed pieces and nothing else: `∂_η^β` is additive on the two `C^∞` summands
(`Limit.iteratedCoordDerivX_add_fun`); `∂_η^β` of the datum is `i^{|β|} f^in_β` by
`MomentData.hinvel`, which is the naming predicate and needs no proof; and `∂_η^β` passes the
interval integral by item 5 (`CoordSobolev.iteratedCoordDerivX_intervalIntegral`) at item 23's
package, after which item 12 identifies the differentiated integrand. Dividing by `i^{|β|}` is
`Complex.I_ne_zero`.

**Every later item of Part A is a consequence of this one.**

## Why the output's Lipschitz budget does not depend on the input's

`Limit.PicardSetupHi.rhsBound` — the Duhamel integrand's own envelope, read at the total order — is
the graded class's `L` for *every* input in the ball. That is the same phenomenon as at order `0`
(`Limit.regIterZero_duhamelMapZero`'s `hLip : rhsEnvConst ≤ L`), and it is why one `L` serves the
whole iteration rather than a sequence of them.

## Interval and regime

Every `d`, every graded setup `Limit.PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in`.
All three fields of the output class are stated on the window `Set.Icc (t0 - r) (t0 + r)`.

**Role check (blueprint §2, risk R-A0).** The only elapsed factor in this file is
`Limit.envBound_intervalIntegral`'s `|t - t0|`, bounded by `r` through
`Limit.abs_sub_base_le_of_mem_window` — one lemma, no arithmetic — and that `r` is exactly the one
`Limit.PicardSetupHi.budget_ball` expects. Every constant inside `Limit.PicardSetupHi.rhsBound` is
at the absolute horizon `T`; none of them is ever multiplied by `T`.

## Source

`IntakeTex/P10_density_volterra_reduction_pedantic.tex`, `eq:P10-D-duhamel` — item 26 is that
equation at every velocity moment. `IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`,
`eq:reg-profile`, for the vector field being integrated.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## A constant-in-time naming family is its own moment family -/

/-- **The moments of a constant-in-time field are the naming family itself.**

`momentOf (fun _ => a 0) t β = a β`, from `IsVelocityMomentFamily` and the chart. This is what makes
the base case of the graded Picard induction (item 29) three one-liners rather than a computation:
the seed is the constant family `fun _ => f^in_0`, whose moments are literally `f^in_β`.

Faithfulness: exact (helper). -/
theorem momentOf_const_of_isVelocityMomentFamily {a : (Fin d → ℕ) → MixedCoeffField d d}
    (hvel : IsVelocityMomentFamily a) (t : ℝ) (β : Fin d → ℕ) :
    momentOf (fun _ : ℝ => a 0) t β = a β := by
  funext k η
  have hI : (Complex.I ^ (∑ i, β i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have hchart : CoordSobolev.euclidCoordDerivFamily (fun ξ => a 0 k ξ) β η
      = Complex.I ^ (∑ i, β i) * a β k η := by
    have h := euclidCoordDerivFamily_xToEuclidean (fun ξ => a 0 k ξ) β (euclideanToX η)
    rw [xToEuclidean_euclideanToX] at h
    rw [h, hvel β k]
    simp only [xToEuclidean_euclideanToX]
  rw [momentOf_apply, hchart, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]

/-! ## Item 26 — the graded Duhamel identity -/

section Graded

variable {ε q0 t0 r T C_W gamma S0 : ℝ} {Sf0 Sin L : ℕ → ℝ} {W : LatticeVec d → ℂ}
  {f0 f_in : (Fin d → ℕ) → MixedCoeffField d d} {c : ℝ → MixedCoeffField d d}

/-- **Blueprint item 26 — the Duhamel identity at every velocity moment.**

    momentOf (duhamelMapZero ε W f⁰ t0 f^in_0 c) t β (k, η)
      = f^in_β (k, η) + ∫_{t0}^{t} R_ε[f⁰](s, momentOf c s)_β (k, η) ds .

See the module docstring for the three landed pieces. **This is the identity the whole of Part A
exists to prove**, and every later item is a consequence of it.

Faithfulness: exact. -/
theorem momentOf_duhamelMapZero
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (hc : RegIterHi q0 P.budget L t0 r c) {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r))
    (β : Fin d → ℕ) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    momentOf (duhamelMapZero ε W f0 t0 (f_in 0) c) t β k η
      = f_in β k η + ∫ s in t0..t, regProfileRhs ε W f0 s (momentOf c s) β k η := by
  obtain ⟨hsm, hcont, hbd⟩ := RegIterHi.paramPackage P hc ht k
  have hsub : Set.uIcc t0 t ⊆ Set.Icc (t0 - r) (t0 + r) := uIcc_subset_window P.hbase.hr ht
  have hI : (Complex.I ^ (∑ i, β i)) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  -- item 12, at every time of the integration range
  have hid : ∀ s ∈ Set.uIcc t0 t, CoordSobolev.iteratedCoordDerivX β
      (fun z : X d => regProfileRhsZero ε W f0 s (c s) k (xToEuclidean z))
      = fun z : X d => Complex.I ^ (∑ i, β i)
          * regProfileRhs ε W f0 s (momentOf c s) β k (xToEuclidean z) := fun s hs =>
    iteratedCoordDerivX_regProfileRhsZero_momentOf P.hbase.hε W s s c
      (hc.hsm s (hsub hs)) P.hdata.hf0vel P.hdata.hf0sm β k
  -- the two summands of the Duhamel map's fibre are `C^∞`
  have hDat : ContDiff ℝ ∞ (fun z : X d => f_in 0 k (xToEuclidean z)) := P.hdata.hinsm k
  have hInt : ContDiff ℝ ∞
      (fun z : X d => ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k (xToEuclidean z)) :=
    CoordSobolev.contDiff_intervalIntegral_of_iteratedCoordDerivX_bound hsm hcont hbd
  -- `∂_η^β` of the whole fibre
  have hD : CoordSobolev.iteratedCoordDerivX β
      (fun z : X d => duhamelMapZero ε W f0 t0 (f_in 0) c t k (xToEuclidean z))
      = fun z : X d => Complex.I ^ (∑ i, β i) * f_in β k (xToEuclidean z)
          + ∫ s in t0..t, Complex.I ^ (∑ i, β i)
              * regProfileRhs ε W f0 s (momentOf c s) β k (xToEuclidean z) := by
    have hfun : (fun z : X d => duhamelMapZero ε W f0 t0 (f_in 0) c t k (xToEuclidean z))
        = fun z : X d => f_in 0 k (xToEuclidean z)
            + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k (xToEuclidean z) := rfl
    rw [hfun, iteratedCoordDerivX_add_fun (F := ℂ) β hDat hInt, P.hdata.hinvel β k,
      CoordSobolev.iteratedCoordDerivX_intervalIntegral hsm hcont hbd β]
    funext z
    congr 1
    exact intervalIntegral.integral_congr fun s hs => congrFun (hid s hs) z
  -- read it on the velocity frequency and divide by the naming factor
  have hval : CoordSobolev.euclidCoordDerivFamily
      (fun ξ => duhamelMapZero ε W f0 t0 (f_in 0) c t k ξ) β η
      = Complex.I ^ (∑ i, β i) * f_in β k η
        + ∫ s in t0..t, Complex.I ^ (∑ i, β i)
            * regProfileRhs ε W f0 s (momentOf c s) β k η := by
    have h := euclidCoordDerivFamily_xToEuclidean
      (fun ξ => duhamelMapZero ε W f0 t0 (f_in 0) c t k ξ) β (euclideanToX η)
    rw [xToEuclidean_euclideanToX] at h
    rw [h, hD]
    simp only [xToEuclidean_euclideanToX]
  have hpull : (∫ s in t0..t,
        Complex.I ^ (∑ i, β i) * regProfileRhs ε W f0 s (momentOf c s) β k η)
      = Complex.I ^ (∑ i, β i)
          * ∫ s in t0..t, regProfileRhs ε W f0 s (momentOf c s) β k η :=
    intervalIntegral.integral_const_mul _ _
  rw [momentOf_apply, hval, hpull, ← mul_add, ← mul_assoc, inv_mul_cancel₀ hI, one_mul]

/-! ## Item 27 — the Duhamel map's fibres are smooth -/

/-- **Blueprint item 27.** `ContDiff.add` of the datum's fibre (`MomentData.hinsm`) and item 3 at
item 23's package. This is the graded class's new field `hsm` for the Duhamel map's output.

Faithfulness: exact. -/
theorem contDiff_duhamelMapZero_fibre
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (hc : RegIterHi q0 P.budget L t0 r c) {t : ℝ} (ht : t ∈ Set.Icc (t0 - r) (t0 + r))
    (k : LatticeVec d) :
    ContDiff ℝ ∞
      (fun ζ : X d => duhamelMapZero ε W f0 t0 (f_in 0) c t k (xToEuclidean ζ)) := by
  obtain ⟨hsm, hcont, hbd⟩ := RegIterHi.paramPackage P hc ht k
  have hfun : (fun ζ : X d => duhamelMapZero ε W f0 t0 (f_in 0) c t k (xToEuclidean ζ))
      = fun ζ : X d => f_in 0 k (xToEuclidean ζ)
          + ∫ s in t0..t, regProfileRhsZero ε W f0 s (c s) k (xToEuclidean ζ) := rfl
  rw [hfun]
  exact (P.hdata.hinsm k).add
    (CoordSobolev.contDiff_intervalIntegral_of_iteratedCoordDerivX_bound hsm hcont hbd)

/-! ## Item 28 — the Duhamel map preserves the graded class -/

/-- **Blueprint item 28 — `Limit.duhamelMapZero` maps the graded class into itself.**

Three fields. `hsm` is item 27. `henv` at order `n = ∑ j, β j` is item 26 followed by the triangle
inequality, `MomentData.hinenv` on the datum and `Limit.envBound_intervalIntegral` on the integral
(the weight is constant in `s`, so this is the pointwise substitute for Minkowski), closed by
`Limit.PicardSetupHi.budget_ball` — whose right-hand side is *literally*
`Limit.PicardSetupHi.rhsBound n`, so no arithmetic bridges the two. `hlip` is
`Limit.envBound_intervalIntegral_sub` at the same integrand bound.

⚠ `Limit.envBound_intervalIntegral_sub` is **asymmetric**: its `hbound` is over `Set.uIoc t' t`
while its two integrability slots are over `t0..t` and `t0..t'`. The window membership for the first
is `Limit.uIoc_sub_subset_window`, named for exactly this and spent at every order.

Faithfulness: exact. -/
theorem regIterHi_duhamelMapZero
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in)
    (hc : RegIterHi q0 P.budget L t0 r c) :
    RegIterHi q0 P.budget P.rhsBound t0 r (duhamelMapZero ε W f0 t0 (f_in 0) c) := by
  refine ⟨fun t ht k => contDiff_duhamelMapZero_fibre P hc ht k, ?_, ?_⟩
  · -- `henv`
    intro t ht β k η
    have helap : |t - t0| ≤ r := abs_sub_base_le_of_mem_window ht
    have hB0 : (0 : ℝ) ≤ P.rhsBound (∑ j, β j) := P.rhsBound_nonneg _
    have hw0 : (0 : ℝ) ≤ mixedBracket k η ^ q0 :=
      Real.rpow_nonneg (mixedBracket_nonneg _ _) _
    have hint : mixedBracket k η ^ q0
        * ‖∫ s in t0..t, regProfileRhs ε W f0 s (momentOf c s) β k η‖
        ≤ P.rhsBound (∑ j, β j) * |t - t0| :=
      envBound_intervalIntegral (F := fun s => regProfileRhs ε W f0 s (momentOf c s) β)
        (fun s hs => RegIterHi.envBound_regProfileRhs_momentOf P hc
          (uIoc_subset_window P.hbase.hr ht hs) β) k η
    have hdat := P.hdata.hinenv β k η
    have hmono : P.rhsBound (∑ j, β j) * |t - t0| ≤ r * P.rhsBound (∑ j, β j) := by
      rw [mul_comm r]
      exact mul_le_mul_of_nonneg_left helap hB0
    -- the ball inequality, with the integrand's bound folded: `budget_ball`'s right-hand side IS
    -- `rhsBound` by definition, so no arithmetic bridges the two
    have hball : Sin (∑ j, β j) + r * P.rhsBound (∑ j, β j) ≤ P.budget (∑ j, β j) :=
      P.budget_ball (∑ j, β j)
    rw [momentOf_duhamelMapZero P hc ht β k η]
    have htri := norm_add_le (f_in β k η)
      (∫ s in t0..t, regProfileRhs ε W f0 s (momentOf c s) β k η)
    have hsplit : mixedBracket k η ^ q0
        * ‖f_in β k η + ∫ s in t0..t, regProfileRhs ε W f0 s (momentOf c s) β k η‖
        ≤ mixedBracket k η ^ q0 * ‖f_in β k η‖
          + mixedBracket k η ^ q0
              * ‖∫ s in t0..t, regProfileRhs ε W f0 s (momentOf c s) β k η‖ := by
      nlinarith [mul_le_mul_of_nonneg_left htri hw0]
    linarith
  · -- `hlip`
    intro t ht t' ht' β k η
    have hint := envBound_intervalIntegral_sub (t0 := t0)
      (F := fun s => regProfileRhs ε W f0 s (momentOf c s) β)
      (fun s hs => RegIterHi.envBound_regProfileRhs_momentOf P hc
        (uIoc_sub_subset_window ht ht' hs) β) k η
      (RegIterHi.intervalIntegrable_regProfileRhs_momentOf P.hbase.hε P.hbase.hq0 P.hbase.hr W
        hc P.hdata.hf0contAll β k η ht)
      (RegIterHi.intervalIntegrable_regProfileRhs_momentOf P.hbase.hε P.hbase.hq0 P.hbase.hr W
        hc P.hdata.hf0contAll β k η ht')
    change mixedBracket k η ^ q0
        * ‖momentOf (duhamelMapZero ε W f0 t0 (f_in 0) c) t β k η
            - momentOf (duhamelMapZero ε W f0 t0 (f_in 0) c) t' β k η‖
      ≤ P.rhsBound (∑ j, β j) * |t - t'|
    have hval : momentOf (duhamelMapZero ε W f0 t0 (f_in 0) c) t β k η
          - momentOf (duhamelMapZero ε W f0 t0 (f_in 0) c) t' β k η
        = (∫ s in t0..t, regProfileRhs ε W f0 s (momentOf c s) β k η)
          - ∫ s in t0..t', regProfileRhs ε W f0 s (momentOf c s) β k η := by
      rw [momentOf_duhamelMapZero P hc ht β k η, momentOf_duhamelMapZero P hc ht' β k η]
      ring
    rw [hval]
    exact hint

/-! ## Item 29 — every graded Picard iterate is in the class -/

/-- **Blueprint item 29.** Induction off item 28, mirroring the landed
`Limit.picardIterZero_mem_class`. The base case is the constant-in-time family `fun _ => f^in_0`,
whose moments are `f^in_β` (`Limit.momentOf_const_of_isVelocityMomentFamily`): `hsm` is
`MomentData.hinsm` at every index, `henv` is `MomentData.hinenv` widened by
`Limit.PicardSetupHi.sin_le_budget`, and `hlip` is trivial because the moments do not move.

Faithfulness: exact. -/
theorem picardIterZero_mem_classHi
    (P : PicardSetupHi d ε q0 t0 r T C_W gamma Sf0 Sin S0 W f0 f_in) (n : ℕ) :
    RegIterHi q0 P.budget P.rhsBound t0 r (picardIterZero ε W f0 t0 (f_in 0) n) := by
  induction n with
  | zero =>
      have hmom : ∀ (t : ℝ) (β : Fin d → ℕ),
          momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) t β = f_in β := fun t β =>
        momentOf_const_of_isVelocityMomentFamily P.hdata.hinvel t β
      refine ⟨fun t _ k => P.hdata.hinsm k, fun t _ β => ?_, fun t _ t' _ β => ?_⟩
      · rw [hmom t β]
        exact (P.hdata.hinenv β).mono (P.sin_le_budget _)
      · intro k η
        change mixedBracket k η ^ q0
            * ‖momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) t β k η
                - momentOf (picardIterZero ε W f0 t0 (f_in 0) 0) t' β k η‖
          ≤ P.rhsBound (∑ j, β j) * |t - t'|
        rw [hmom t β, hmom t' β, sub_self, norm_zero, mul_zero]
        exact mul_nonneg (P.rhsBound_nonneg _) (abs_nonneg _)
  | succ n ih =>
      rw [picardIterZero_succ]
      exact regIterHi_duhamelMapZero P ih

end Graded

end

end Limit

end LandauDamping
