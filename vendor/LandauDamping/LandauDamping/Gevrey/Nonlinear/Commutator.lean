import Mathlib
import LandauDamping.Gevrey.Nonlinear.Commutator.RegionSplit
import LandauDamping.Gevrey.Nonlinear.Interface
import LandauDamping.Gevrey.Nonlinear.VelocityWeight

/-!
# P08 slice 9, items 65–66 — `cor:P08-maincomm`, both halves

`cor:P08-maincomm`'s identity `eq:P08-commfourier` and its estimate `eq:P08-maincomm`, of
`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`.

`[B, L]w = B(Lw) − L(Bw)` with `L = 𝓕_ε(t)·𝒟ₜ`. The source's proof is three steps: apply
`eq:P08-prodfourier` to `w`, distribute the scalar `B(t,X)` across the absolutely convergent
`ℓ`-sum (`lem:P08-mult-diag-note`, item 60), apply `eq:P08-prodfourier` again to `Bw` in place of
`w`, and subtract. The two `ℓ`-sums differ **only** in the weight factor, `B(t,X)` against
`B(t,Y)`, which is what makes the commutator a difference of weights rather than a new operator —
and that difference is what the region geometry of slice 1 was built to estimate.

## The `PacketCFourier` argument is satisfiable

`commutator_coeff` takes a `PacketCFourier d`. Slice 7 discharged all three of that structure's
fields and produced the term `packetCFourier_of_shear` (`Interface/Discharge.lean`), so this
statement is conditional on a **satisfiable** hypothesis rather than on an uninhabited structure —
the exposure the register filed as `MATH-P08-PacketC-nonvacuity`. The argument is kept rather than
inlined because the structure is the gate's statement boundary; a caller supplies the witness.

## The second shear-sign check, and what it actually confirms

The blueprint requires the shear sign to be checked **twice**, independently: once where the
transported product identity is first stated (done at `Interface/Discharge.lean`'s
`prod_plain_of_shear`) and once here, where `eq:P08-commfourier` is assembled. The reason for two
checks was never doubt about the base library — it is that a sign error in P08's *own* composition
builds clean.

What this module confirms is the composition, not the convention: the frequency `Y` at which the
weight is evaluated must be the **same** `(k − ℓ, η − t·ℓ)` at which the profile coefficient is
read, and the `𝒟ₜ` factor must be `i(η − t·k)` — evaluated at `X`, **not** at `Y`. That second
point is `dtSymbol_shift`, and it is exactly the cancellation the source flags as "the only point
to record". If either shift were `+t`, the two `ℓ`-sums would not share a summand index and the
subtraction below would not collapse to a weight difference.

## `B` is the bare-parameter weight

`B(t,·)` is spelled `sobolevGevreyWeight σ lam s`, not `Gevrey.symbolB`, for slice 1's reason:
`symbolB` is stated over `LDParameters`, which bundles `m > d/2`, and `rem:P08-unused` forbids
importing that into this packet.

## Item 66 is the one place `[0,∞]` becomes `ℝ`

`abs_inner_commutator_le` is the **only** conversion point in the packet (gate G6): everything from
slice 5 to slice 8 lives in `ℝ≥0∞`, where `⊤` is a legitimate value and every estimate is
unconditional, and the source's `eq:P08-maincomm` is an inequality between real numbers. Two
different silent-zero traps meet here — `(⊤ : ℝ≥0∞).toReal = 0` on the way down, and a real `tsum`
of a non-summable family being `0` on the way up — so the conclusion is a **conjunction**: the three
`≠ ⊤` facts for the three factors of the right-hand side, and then the real inequality. Stating the
inequality alone would be a true statement about junk values on any profile whose weighted norms are
infinite, and nothing downstream could use it.

The three finiteness clauses are discharged from the three summability hypotheses `hrho`, `hsumB`,
`hsumD` (plus the two `MemLp` families), which together are the source's own "`‖Bŵ‖ < ∞`" — stated
for both norms `eq:P08-normnotation` names, since the source's right-hand side contains both.

## The normalization of the pairing, carried explicitly

The left-hand side is `(2π)^d·|⟪Bw, [B,L]w⟫|` with `⟪·,·⟫` the repository's mass-one-torus inner
product. That factor is not a fudge and not a weakening: `(2π)^d⟪·,·⟫` **is** the source's
`L²(Q_d × ℝ^d)` pairing, because `boxNorm d d` squared is `(2π)^d‖·‖²`, and
`plancherel_inner_sourceNormalized` proves the corresponding pairing identity with the constant
explicit. Both sides of the display are therefore source-normalized: the right-hand side's `‖Bŵ‖` is
the coefficient norm of `eq:P08-normnotation`, which is the same normalization.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `cor:P08-maincomm`
(`eq:P08-commfourier`, `eq:P08-maincomm`), `lem:P08-NLfourier` (`eq:P08-prodfourier`),
`lem:P08-mult-diag-note`, `lem:P08-isometry`, `eq:P08-normnotation`, `eq:P08-M`.
-/

namespace LandauDamping.Nonlinear

open MeasureTheory CylinderFourier FieldTrace LandauDamping.Background
open scoped ComplexConjugate CylinderFourier ENNReal

noncomputable section

variable {d : ℕ}

/-- **`B` on the coefficient side.** `Bw` is the weighted profile when its mixed coefficients are
the profile's multiplied by the Sobolev–Gevrey weight — the same multiplier shape as `IsDtCoeff`,
and for the same reason: everything in this slice is pointwise in `(k, η)`. -/
def IsWeightCoeff (σ lam s : ℝ) (w Bw : CylinderL2 d d) : Prop :=
  ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
    srcCoeffIntegral d d Bw k η
      = (sobolevGevreyWeight σ lam s k η : ℂ) * srcCoeffIntegral d d w k η

/-- The `ell`-sum of `eq:P08-prodfourier` converges absolutely once the transport factor is
attached.

`PacketCFourier.summable` gives absolute convergence one field component at a time; the transport
factor `sum_j E_j(l) a_j` is a *finite* sum of those families weighted by scalars that do not depend
on `l` — which is precisely why `dtSymbol_shift` matters, since it is what makes the weights
`l`-independent. This is the source's "in the sense of absolutely convergent sums-integrals".

Regime: every `t`, every summable field family, every profile satisfying `ass:P08-S`, and every
scalar family `a` (in the application, `a j = dtSymbol t k eta j`). -/
theorem summable_transport_weighted (S : PacketCFourier d) (t : ℝ)
    (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d)) (h : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖E ℓ‖)
    (hreg : ProfileSliceRegular d h)
    (a : Fin d → ℂ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    Summable fun ℓ : Fin d → ℤ => (∑ j, E ℓ j * a j)
      * srcCoeffIntegral d d h (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  refine (summable_sum fun j (_ : j ∈ Finset.univ) =>
    (S.summable t E j h hE hreg k η).mul_left (a j)).congr fun ℓ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **Item 65 — `eq:P08-commfourier`.** The mixed coefficient of the commutator `[B,L]w` is the
`ℓ`-sum of the transport factor against the **difference of weights** `B(t,X) − B(t,Y)`.

The two `ℓ`-sums produced by `prod_deriv` — one for `B(Lw)`, one for `L(Bw)` — share their
summand index and their transport factor, and differ only in where the weight is read. Subtracting
collapses them, which is the whole content of the display.

Regime: every `t`, every `(σ, lam, s)`, every field family with summable modulus, every profile
whose `𝒟ₜ`-image and weighting are given on the coefficient side. Pointwise in `(k, η)`. -/
theorem commutator_coeff (S : PacketCFourier d) (σ lam s t : ℝ)
    (E : (Fin d → ℤ) → EuclideanSpace ℂ (Fin d))
    (w Bw : CylinderL2 d d) (Dtw DtBw : Fin d → CylinderL2 d d)
    (BLw LBw : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖E ℓ‖)
    (hregw : ∀ j : Fin d, ProfileSliceRegular d (Dtw j))
    (hregBw : ∀ j : Fin d, ProfileSliceRegular d (DtBw j))
    (hDtw : IsDtCoeff t w Dtw)
    (hDtBw : IsDtCoeff t Bw DtBw)
    (hBw : IsWeightCoeff σ lam s w Bw)
    (hregwProf : ProfileSliceRegular d w) (hregBwProf : ProfileSliceRegular d Bw)
    (Lw : CylinderL2 d d)
    (hLw : (Lw : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (Dtw j : Cylinder d d → ℂ) p)
    (hLBw : (LBw : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff E (p.1 + torusShift (t • p.2)) j * (DtBw j : Cylinder d d → ℂ) p)
    (hBLw : IsWeightCoeff σ lam s Lw BLw)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    srcCoeffIntegral d d BLw k η - srcCoeffIntegral d d LBw k η
      = ∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
          * (((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ)
              - ((sobolevGevreyWeight σ lam s (k - ℓ)
                    (η - t • latticeToEuclidean ℓ) : ℝ) : ℂ))
          * srcCoeffIntegral d d w (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
  -- Both `ell`-sums, from `eq:P08-prodfourier` at `w` and at `Bw`.
  have hLwc := S.prod_deriv t E w Dtw Lw hE hregw hDtw hLw k η
  have hLBwc := S.prod_deriv t E Bw DtBw LBw hE hregBw hDtBw hLBw k η
  -- Absolute convergence of each, which is what licenses the term-by-term subtraction.
  have hs1 : Summable fun ℓ : Fin d → ℤ =>
      ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ)
        * ((∑ j, E ℓ j * dtSymbol t k η j)
            * srcCoeffIntegral d d w (k - ℓ) (η - t • latticeToEuclidean ℓ)) :=
    (summable_transport_weighted S t E w hE hregwProf (fun j => dtSymbol t k η j) k η).mul_left _
  have hs2 : Summable fun ℓ : Fin d → ℤ =>
      (∑ j, E ℓ j * dtSymbol t k η j)
        * srcCoeffIntegral d d Bw (k - ℓ) (η - t • latticeToEuclidean ℓ) :=
    summable_transport_weighted S t E Bw hE hregBwProf (fun j => dtSymbol t k η j) k η
  calc srcCoeffIntegral d d BLw k η - srcCoeffIntegral d d LBw k η
      = ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ)
            * (∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
                * srcCoeffIntegral d d w (k - ℓ) (η - t • latticeToEuclidean ℓ))
          - ∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
              * srcCoeffIntegral d d Bw (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
        rw [hBLw k η, hLwc, hLBwc]
    _ = (∑' ℓ : Fin d → ℤ, ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ)
              * ((∑ j, E ℓ j * dtSymbol t k η j)
                  * srcCoeffIntegral d d w (k - ℓ) (η - t • latticeToEuclidean ℓ)))
          - ∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
              * srcCoeffIntegral d d Bw (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
        rw [multiplier_tsum_comm (n := d)
          (fun k η => ((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ))
          (fun ℓ k η => (∑ j, E ℓ j * dtSymbol t k η j)
            * srcCoeffIntegral d d w (k - ℓ) (η - t • latticeToEuclidean ℓ)) k η]
    _ = ∑' ℓ : Fin d → ℤ, (((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ)
              * ((∑ j, E ℓ j * dtSymbol t k η j)
                  * srcCoeffIntegral d d w (k - ℓ) (η - t • latticeToEuclidean ℓ))
            - (∑ j, E ℓ j * dtSymbol t k η j)
                * srcCoeffIntegral d d Bw (k - ℓ) (η - t • latticeToEuclidean ℓ)) :=
        (hs1.tsum_sub hs2).symm
    _ = ∑' ℓ : Fin d → ℤ, (∑ j, E ℓ j * dtSymbol t k η j)
          * (((sobolevGevreyWeight σ lam s k η : ℝ) : ℂ)
              - ((sobolevGevreyWeight σ lam s (k - ℓ)
                    (η - t • latticeToEuclidean ℓ) : ℝ) : ℂ))
          * srcCoeffIntegral d d w (k - ℓ) (η - t • latticeToEuclidean ℓ) := by
        refine tsum_congr fun ℓ => ?_
        rw [hBw (k - ℓ) (η - t • latticeToEuclidean ℓ)]
        ring

/-! ## Item 66 — the two norms of `eq:P08-normnotation`, in `ℝ` -/

/-- The Gevrey majorant, collapsed onto a single `ENNReal.ofReal` scalar times the fibre modulus, at
**every** Sobolev exponent — the general form of `ennGevreyMajorant_symbolB`, needed here at both
`σ+1` and `σ+1+s/2`. -/
theorem ennGevreyMajorant_eq_ofReal_weight (a lam s : ℝ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ennGevreyMajorant a lam s h k η
      = ENNReal.ofReal (sobolevGevreyWeight a lam s k η) * ‖h k η‖ₑ := by
  rw [ennGevreyMajorant, sobolevGevreyWeight]

/-- The Gevrey majorant **is** the modulus of the weighted coefficient field: the weight is
nonnegative, so `|B·ĥ| = B·|ĥ|` with no absolute value left over. This is what identifies
`ennMixedL2 (ennGevreyMajorant …)` with the source's `‖Bĥ‖` of `eq:P08-normnotation`. -/
theorem ennGevreyMajorant_eq_enorm_weightMul (a lam s : ℝ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    ennGevreyMajorant a lam s h k η = ‖weightMul (sobolevGevreyWeight a lam s) h k η‖ₑ := by
  have hs : ‖((sobolevGevreyWeight a lam s k η : ℝ) : ℂ)‖ₑ
      = ENNReal.ofReal (sobolevGevreyWeight a lam s k η) := by
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sobolevGevreyWeight_nonneg _ _ _ _ _)]
  rw [ennGevreyMajorant_eq_ofReal_weight, weightMul_apply, enorm_mul, hs]

/-- **Bridge from the `[0,∞]` norm of the trilinear layer to `eq:P08-normnotation`'s real norm.**
On a family whose weighted fibres are `L²` with square-summable fibre norms, the `ℝ≥0∞` mixed norm
of the Gevrey majorant is finite and equals `ENNReal.ofReal ‖Bĥ‖`.

⚠️ `≠ ⊤` is in the **conclusion**, conjoined with the identity, for the reason recorded on
`ennStreamNormA_ne_top_and_eq` and in this module's header: `mixedL2` is a `Real.sqrt` of a real
`tsum`, so a consumer converting back has to rule out `⊤` from the same lemma. -/
theorem ennMixedL2_ennGevreyMajorant_ne_top_and_eq (a lam s : ℝ)
    (h : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hm : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight a lam s) h k) 2
      (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hs : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight a lam s) h) k ^ 2) :
    ennMixedL2 (ennGevreyMajorant a lam s h) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant a lam s h)
        = ENNReal.ofReal (mixedL2 (weightMul (sobolevGevreyWeight a lam s) h)) := by
  have hfun : ennGevreyMajorant a lam s h
      = fun k η => ‖weightMul (sobolevGevreyWeight a lam s) h k η‖ₑ := by
    funext k η
    exact ennGevreyMajorant_eq_enorm_weightMul a lam s h k η
  rw [hfun]
  exact ennMixedL2_enorm_ne_top_and_eq _ hm hs

/-! ## Item 66 — `cor:P08-maincomm`'s estimate `eq:P08-maincomm` -/

/-- **Item 66 — `cor:P08-maincomm` (`eq:P08-maincomm`).** The commutator pairing is bounded by the
source's two-term right-hand side, with `eq:P08-M`'s constants:

`|⟪Bw, [B,L]w⟫| ≤ M₁·⟨t⟩²·‖Aρ_ε(t)‖·‖Bŵ‖² + M₂·λ·⟨t⟩^{2−κ}·‖Aρ_ε(t)‖·‖⟨·⟩^{s/2}Bŵ‖²`,

`M₁ = √2S_qC_W(9^{σ+1}+8+C_{s,σ})`, `M₂ = (8√2/7)S_qC_WC_{s,σ}`, `κ = σ − q`. Both are `def`s of
signature `(d : ℕ) (s σ C_W : ℝ)`: no `ε`, no `t`, no `α`, no `λ`, no profile, and no
`LDParameters` — `rem:P08-quantifiers` made type-level.

**The conclusion is a conjunction, and the first three clauses are the point.** This is the packet's
single `ℝ≥0∞ → ℝ` conversion (gate G6), so the finiteness of each factor of the right-hand side is
asserted *here*, in conclusion position: `‖Aρ_ε(t)‖`, `‖Bŵ‖` and `‖⟨·⟩^{s/2}Bŵ‖` are each `≠ ⊤`.
Without them the inequality alone would be a true statement about junk values whenever a weighted
norm is infinite (`toReal ⊤ = 0`, and a non-summable real `tsum` is `0`).

**The pairing is source-normalized**, hence the explicit `(2π)^d`: see the module header. The
right-hand side's norms are the coefficient norms of `eq:P08-normnotation`, i.e. the same
normalization, so the display is the source's with no constant hidden.

Proof: `lem:P08-isometry` and the triangle inequality
(`twoPiPow_mul_enorm_inner_le_tsum_lintegral`), `eq:P08-commfourier` for the second factor
(`commutator_coeff`), the Cauchy–Schwarz contraction of `Ê_ε(t,ℓ)` against `i(η−tk)`
(`enorm_mul_enorm_summand_le`), then the region split with `lem:P08-T2`/`lem:P08-T3` on Region I and
`lem:P08-T4` on Region II (`tsum_lintegral_commutatorMajorant_le`), and finally the three bridges to
the real norms.

Regime: `ass:P08-params` (`q ≤ σ`, `0 < s < 1`, `0 ≤ λ`), `ass:P08-W` (`0 < C_W`, `1 ≤ γ_W`, the
mode bound off the zero mode), `t ≥ 0`, `ass:P08-S` as `ProfileSliceRegular`, and the source's own
finiteness of the two weighted norms. The operators enter as the coefficient identities `IsDtCoeff`
and `IsWeightCoeff` exactly as at item 65, and for the same reason — this declaration has not been
re-pointed at `isDtCoeff_of_shiftedVelocityDeriv`, the bridge that closed
`MATH-P08-Dt-carrier-seam` on 2026-08-07, and that bridge in turn takes its `L²` classes from the
caller. -/
theorem abs_inner_commutator_le {σ s lam C_W γW : ℝ}
    (hσq : ((qOrder d : ℕ) : ℝ) ≤ σ) (hs0 : 0 < s) (hs1 : s < 1) (hlam : 0 ≤ lam)
    (hC_W : 0 < C_W) (hγW : 1 ≤ γW) (S : PacketCFourier d) (t : ℝ) (ht : 0 ≤ t)
    (W ρ : (Fin d → ℤ) → ℂ)
    (hW : ∀ l : Fin d → ℤ, l ≠ 0 → ‖W l‖ ≤ C_W * latticeNorm l ^ (-(1 + γW)))
    (w Bw : CylinderL2 d d) (Dtw DtBw : Fin d → CylinderL2 d d)
    (BLw LBw Lw : CylinderL2 d d)
    (hE : Summable fun ℓ : Fin d → ℤ => ‖fieldSymbol W ρ ℓ‖)
    (hregw : ∀ j : Fin d, ProfileSliceRegular d (Dtw j))
    (hregBw : ∀ j : Fin d, ProfileSliceRegular d (DtBw j))
    (hDtw : IsDtCoeff t w Dtw) (hDtBw : IsDtCoeff t Bw DtBw)
    (hBw : IsWeightCoeff (σ + 1) lam s w Bw)
    (hregwProf : ProfileSliceRegular d w) (hregBwProf : ProfileSliceRegular d Bw)
    (hregBLw : ProfileSliceRegular d BLw) (hregLBw : ProfileSliceRegular d LBw)
    (hLw : (Lw : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (Dtw j : Cylinder d d → ℂ) p)
    (hLBw : (LBw : Cylinder d d → ℂ) =ᵐ[cylinderMeasure d d] fun p =>
      ∑ j, fieldOfCoeff (fieldSymbol W ρ) (p.1 + torusShift (t • p.2)) j
        * (DtBw j : Cylinder d d → ℂ) p)
    (hBLw : IsWeightCoeff (σ + 1) lam s Lw BLw)
    (hmeasw : ∀ k : Fin d → ℤ, Measurable (srcCoeffIntegral d d w k))
    (hrho : Summable fun k : Fin d → ℤ =>
      (sobolevGevreyWeight σ lam s k (t • latticeToEuclidean k) * ‖ρ k‖) ^ 2)
    (hmemB : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d w) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumB : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s) (srcCoeffIntegral d d w)) k ^ 2)
    (hmemD : ∀ k : Fin d → ℤ, MemLp (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
      (srcCoeffIntegral d d w) k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumD : Summable fun k : Fin d → ℤ =>
      fiberL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
        (srcCoeffIntegral d d w)) k ^ 2) :
    ennStreamNormA σ lam s t ρ ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d w)) ≠ ⊤
      ∧ ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s (srcCoeffIntegral d d w)) ≠ ⊤
      ∧ (2 * Real.pi) ^ d * ‖(inner ℂ Bw BLw : ℂ) - (inner ℂ Bw LBw : ℂ)‖
        ≤ M1 d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
              * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
                  (srcCoeffIntegral d d w)) ^ 2
            + M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
              * streamNormA σ lam s t ρ
              * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
                  (srcCoeffIntegral d d w)) ^ 2 := by
  obtain ⟨hAtop, hAeq⟩ := ennStreamNormA_ne_top_and_eq σ lam s t ρ hrho
  obtain ⟨hBtop, hBeq⟩ :=
    ennMixedL2_ennGevreyMajorant_ne_top_and_eq (σ + 1) lam s _ hmemB hsumB
  obtain ⟨hDtop, hDeq⟩ :=
    ennMixedL2_ennGevreyMajorant_ne_top_and_eq (σ + 1 + s / 2) lam s _ hmemD hsumD
  refine ⟨hAtop, hBtop, hDtop, ?_⟩
  -- ▸ `eq:P08-commfourier` at every mode
  have hcomm := commutator_coeff S (σ + 1) lam s t (fieldSymbol W ρ) w Bw Dtw DtBw BLw LBw
    hE hregw hregBw hDtw hDtBw hBw hregwProf hregBwProf Lw hLw hLBw hBLw
  -- ▸ the coefficient of the difference, a.e. on each mode
  have hsub := ae_slice_of_ae_coeffMeasure (srcCoeff_sub BLw LBw)
  have hc : ∀ k : Fin d → ℤ, (fun η => srcCoeff d d (BLw - LBw) (k, η)) =ᵐ[volume]
      fun η => srcCoeffIntegral d d BLw k η - srcCoeffIntegral d d LBw k η := by
    intro k
    filter_upwards [hsub k,
      coeFn_srcCoeff_eq_srcCoeffIntegral d d BLw k (hregBLw.coeff_integrable k),
      coeFn_srcCoeff_eq_srcCoeffIntegral d d LBw k (hregLBw.coeff_integrable k)] with η h0 h1 h2
    rw [h0]
    simp only [Pi.sub_apply]
    rw [h1, h2]
  -- ▸ `lem:P08-isometry` and the triangle inequality
  have hpair := twoPiPow_mul_enorm_inner_le_tsum_lintegral Bw (BLw - LBw)
    (fun k η => srcCoeffIntegral d d Bw k η)
    (fun k η => srcCoeffIntegral d d BLw k η - srcCoeffIntegral d d LBw k η)
    (fun k => coeFn_srcCoeff_eq_srcCoeffIntegral d d Bw k (hregBwProf.coeff_integrable k)) hc
  -- ▸ the whole chain, in `[0,∞]`
  have hchain : ENNReal.ofReal ((2 * Real.pi) ^ d)
        * ‖(inner ℂ Bw BLw : ℂ) - (inner ℂ Bw LBw : ℂ)‖ₑ
      ≤ ENNReal.ofReal (M1 d s σ C_W * jbr t ^ 2) * ennStreamNormA σ lam s t ρ
            * ennMixedL2 (ennGevreyMajorant (σ + 1) lam s (srcCoeffIntegral d d w)) ^ 2
          + ENNReal.ofReal (M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
            * ennStreamNormA σ lam s t ρ
            * ennMixedL2 (ennGevreyMajorant (σ + 1 + s / 2) lam s
                (srcCoeffIntegral d d w)) ^ 2 := by
    refine le_trans ?_ (tsum_lintegral_commutatorMajorant_le hσq hs0 hs1 hlam hC_W hγW t ht W ρ hW
      (srcCoeffIntegral d d w) hmeasw)
    rw [← inner_sub_right]
    refine le_trans hpair (ENNReal.tsum_le_tsum fun k => ?_)
    rw [← lintegral_tsum fun l =>
      (measurable_commutatorMajorant σ lam s t W ρ hmeasw k l).aemeasurable]
    refine lintegral_mono fun η => ?_
    calc ‖srcCoeffIntegral d d Bw k η‖ₑ
          * ‖srcCoeffIntegral d d BLw k η - srcCoeffIntegral d d LBw k η‖ₑ
        = ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * srcCoeffIntegral d d w k η‖ₑ
            * ‖∑' l : Fin d → ℤ, (∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                * (((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
                    - ((sobolevGevreyWeight (σ + 1) lam s (k - l)
                          (η - t • latticeToEuclidean l) : ℝ) : ℂ))
                * srcCoeffIntegral d d w (k - l) (η - t • latticeToEuclidean l)‖ₑ := by
          rw [hBw k η, hcomm k η]
      _ ≤ ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * srcCoeffIntegral d d w k η‖ₑ
            * ∑' l : Fin d → ℤ, ‖(∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                * (((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
                    - ((sobolevGevreyWeight (σ + 1) lam s (k - l)
                          (η - t • latticeToEuclidean l) : ℝ) : ℂ))
                * srcCoeffIntegral d d w (k - l) (η - t • latticeToEuclidean l)‖ₑ :=
          mul_le_mul' le_rfl enorm_tsum_le_tsum_enorm
      _ = ∑' l : Fin d → ℤ,
            ‖((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ) * srcCoeffIntegral d d w k η‖ₑ
              * ‖(∑ j, fieldSymbol W ρ l j * dtSymbol t k η j)
                  * (((sobolevGevreyWeight (σ + 1) lam s k η : ℝ) : ℂ)
                      - ((sobolevGevreyWeight (σ + 1) lam s (k - l)
                            (η - t • latticeToEuclidean l) : ℝ) : ℂ))
                  * srcCoeffIntegral d d w (k - l) (η - t • latticeToEuclidean l)‖ₑ :=
          ENNReal.tsum_mul_left.symm
      _ ≤ ∑' l : Fin d → ℤ,
            commutatorMajorant σ lam s t W ρ (srcCoeffIntegral d d w) k l η :=
          ENNReal.tsum_le_tsum fun l =>
            enorm_mul_enorm_summand_le σ lam s t W ρ (srcCoeffIntegral d d w) k l η
  -- ▸ the single conversion to `ℝ`
  rw [hAeq, hBeq, hDeq] at hchain
  have hsA : (0 : ℝ) ≤ streamNormA σ lam s t ρ := streamNormA_nonneg _ _ _ _ _
  have hnB : (0 : ℝ) ≤ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
      (srcCoeffIntegral d d w)) := mixedL2_nonneg _
  have hnD : (0 : ℝ) ≤ mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
      (srcCoeffIntegral d d w)) := mixedL2_nonneg _
  have hM1 : (0 : ℝ) ≤ M1 d s σ C_W * jbr t ^ 2 :=
    mul_nonneg (M1_pos hs0 (le_trans (qOrder_nonneg d) hσq) hC_W).le (pow_nonneg (jbr_pos t).le 2)
  have hM2 : (0 : ℝ) ≤ M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ))) :=
    mul_nonneg (mul_nonneg (M2_pos hs0 (le_trans (qOrder_nonneg d) hσq) hC_W).le hlam)
      (Real.rpow_nonneg (jbr_pos t).le _)
  have hR1 : ENNReal.ofReal (M1 d s σ C_W * jbr t ^ 2)
        * ENNReal.ofReal (streamNormA σ lam s t ρ)
        * ENNReal.ofReal (mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
            (srcCoeffIntegral d d w))) ^ 2
      = ENNReal.ofReal (M1 d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
              (srcCoeffIntegral d d w)) ^ 2) := by
    rw [← ENNReal.ofReal_pow hnB, ← ENNReal.ofReal_mul hM1,
      ← ENNReal.ofReal_mul (mul_nonneg hM1 hsA)]
  have hR2 : ENNReal.ofReal (M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ))))
        * ENNReal.ofReal (streamNormA σ lam s t ρ)
        * ENNReal.ofReal (mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
            (srcCoeffIntegral d d w))) ^ 2
      = ENNReal.ofReal (M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
          * streamNormA σ lam s t ρ
          * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
              (srcCoeffIntegral d d w)) ^ 2) := by
    rw [← ENNReal.ofReal_pow hnD, ← ENNReal.ofReal_mul hM2,
      ← ENNReal.ofReal_mul (mul_nonneg hM2 hsA)]
  have hnn1 : (0 : ℝ) ≤ M1 d s σ C_W * jbr t ^ 2 * streamNormA σ lam s t ρ
      * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1) lam s)
          (srcCoeffIntegral d d w)) ^ 2 :=
    mul_nonneg (mul_nonneg hM1 hsA) (pow_nonneg hnB 2)
  have hnn2 : (0 : ℝ) ≤ M2 d s σ C_W * lam * jbr t ^ (2 - (σ - (qOrder d : ℝ)))
      * streamNormA σ lam s t ρ
      * mixedL2 (weightMul (sobolevGevreyWeight (σ + 1 + s / 2) lam s)
          (srcCoeffIntegral d d w)) ^ 2 :=
    mul_nonneg (mul_nonneg hM2 hsA) (pow_nonneg hnD 2)
  rw [hR1, hR2, ← ENNReal.ofReal_add hnn1 hnn2, ← ofReal_norm_eq_enorm,
    ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ d)] at hchain
  exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hchain

end

end LandauDamping.Nonlinear
