import LandauDamping.Limit.Profile.Defs
import LandauDamping.Gevrey.Nonlinear.Algebraic.Steps
import LandauDamping.Gevrey.Nonlinear.VelocityWeight
import LandauDamping.Base.CoordSobolev.LeibnizProduct
import LandauDamping.Base.FieldTrace.FiberSobolev.SymbolDeriv.SigmaDeriv

/-!
# P10 Layers S and M — `lem:P00-Smap` on the coefficient carrier

`eq:reg-profile` applies `S_ε` twice, and `S_ε` is the only operation in the equation that does
**not** commute with `∂_η^α`: the Gaussian symbol `σ_ε(k,η) = e^{-ε²⟨k,η⟩²}` is differentiated
too. `lem:P00-Smap` (quoted and proved inside `lem:P15-reg-bounded`'s proof,
`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex:325–351`) is the Leibniz expansion that
repairs this,

    ∂_η^α(σ_ε φ) = Σ_{β ≤ α} C(α,β) (∂_η^{α−β}σ_ε) ∂_η^β φ ,

together with the uniform bound `|∂_η^γ σ_ε(k,η)| ≤ C_γ`.

## What is cited, not rebuilt — blueprint finding F6

**The whole `σ_ε` derivative calculus is already landed** (`PROM-P08-sigmaderiv`, closed
2026-08-10, 34 declarations under `Base/FieldTrace/FiberSobolev/SymbolDeriv/`), and this module
consumes it rather than rebuilding it:

* `Nonlinear.sepsDerivSymbol ε β k` — the named symbol family `∂_η^β σ_ε(k, ·)`, real-valued
  (`Gevrey/Nonlinear/Algebraic/Steps.lean`).
* `GaussianSymbol.euclidCoordDerivFamily_sepsSymbol` — its closed Hermite form,
  **hypothesis-free**.
* `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one` — the tex's `|∂_η^γσ_ε| ≤ C_γ` at
  `SigmaConst d |γ|`, under `0 < ε` and nothing else, hence at exactly the tex's regime ("for
  *every* `ε > 0`, not merely `ε ≤ ε₁`"). **`GATE-F(iii)`: this is the bound this development
  fixes as the convention.** Layer M as scoped needs no bound at all — everything below is an
  identity — so the choice costs nothing here and is recorded for later consumers.
* `CoordSobolev.euclidCoordDerivFamily_mul` — the multi-index Leibniz rule on the very same
  `ℓ²` carrier, so **no transport is needed**. This is why Layer M is short.

What was genuinely missing is the **`ℝ → ℂ` reading** of that layer (Layer S: `S1`, `S2`), and the
assembly on the coefficient carrier (Layer M: `M1`–`M4`).

## Two conventions, both forced and neither negotiable

* **The Leibniz index sits on the *first* factor.** `euclidCoordDerivFamily_mul` sums over
  `γ ∈ Finset.Iic β` with `∂^γ` on the first factor and `∂^{β−γ}` on the second, and
  `β − γ` is truncated `ℕ` subtraction made honest by the `Finset.Iic` guard. The tex writes the
  mirror form `Σ_{β≤α}C(α,β)(∂^{α−β}σ_ε)∂^βφ`; **`σ_ε` is therefore put in the first slot** so
  that no reindex is performed and the landed sum's own guard is the one that governs the
  truncation. The two forms are the same sum.
* **`(-Complex.I)^{|γ|}` is created by the normalization, not chosen.** Dividing
  `∂_η^α(σ_ε·â_0)` by `i^{|α|}` to recover a moment family turns the Leibniz coefficient into
  `(-i)^{|γ|}`, because `i^{|α−γ|}/i^{|α|} = i^{−|γ|} = (−i)^{|γ|}` and `|α−γ| = |α|−|γ|` holds
  honestly for `γ ≤ α`. `I_pow_add_mul_neg_I_pow` below is that computation, done once. It is
  **not** a `Complex.I` sign convention and must not be normalized against one.

## Interval and regime

Every `ε` (`σ_ε` depends on `ε` only through `ε²`, so no sign hypothesis anywhere below), every
real `t`, every `d`, every multi-index. Nothing in this module is an inequality.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex`: `lem:P00-Smap` as quoted and proved
inside `lem:P15-reg-bounded`'s proof (`:325–351`), specifically its Leibniz display (`:334–337`).
`eq:P07-leibniz` for `M4`.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Calculus helpers

Like the three in `Profile/Defs.lean`, these carry no Landau-damping object; register entry
`PROM-P10-coordderiv-linear` records them as promotion candidates. -/

/-- **A continuous linear map commutes with `∂_ξ^β` on the `ℓ²` carrier.** The sup-normed statement
is the landed `FieldTrace.iteratedCoordDerivX_clm`; reading it through the change of norm
`CoordSobolev.toEuclid` costs one composition, the transport pattern of every lemma in
`Base/CoordSobolev/Separable.lean`.

Faithfulness: exact (helper). -/
theorem euclidCoordDerivFamily_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (Φ : F →L[ℝ] G)
    {f : EuclideanSpace ℝ (Fin d) → F} (hf : ContDiff ℝ ∞ f) (β : Fin d → ℕ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.euclidCoordDerivFamily (fun z => Φ (f z)) β ξ
      = Φ (CoordSobolev.euclidCoordDerivFamily f β ξ) := by
  rw [CoordSobolev.euclidCoordDerivFamily_apply, CoordSobolev.euclidCoordDerivFamily_apply]
  exact FieldTrace.iteratedCoordDerivX_clm Φ (CoordSobolev.contDiff_comp_toEuclid hf) β _

/-- **The `ℓ²`-carrier derivative family, read on `X d`.** `euclidCoordDerivFamily` evaluated at
`xToEuclidean ζ` *is* `iteratedCoordDerivX` of the pulled-back function at `ζ`, because
`FieldTrace.xToEuclidean` and `CoordSobolev.toEuclid` are the same re-norming
(`CylinderFourier.xToEuclidean_eq_toEuclid`, `rfl`).

This is the seam Layer M works across: the `σ_ε` calculus is stated on the `ℓ²` carrier, while
`IsVelocityMomentFamily` is stated on `X d`.

Faithfulness: exact (helper). -/
theorem euclidCoordDerivFamily_xToEuclidean {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanSpace ℝ (Fin d) → F) (β : Fin d → ℕ) (ζ : X d) :
    CoordSobolev.euclidCoordDerivFamily f β (xToEuclidean ζ)
      = CoordSobolev.iteratedCoordDerivX β (fun z : X d => f (xToEuclidean z)) ζ := rfl

/-- **The one sign the moment normalization creates**, `i^{m+n}·(−i)^n = i^m`.

Consumed at `m = |α| − |γ|`, `n = |γ|`: dividing the Leibniz expansion of `∂_η^α(σ_ε·â_0)` by
`i^{|α|}` leaves exactly `(−i)^{|γ|}` on the `γ`-th summand. Derived here rather than asserted,
per the blueprint's risk note.

Faithfulness: exact (helper). -/
theorem I_pow_add_mul_neg_I_pow (m n : ℕ) :
    Complex.I ^ (m + n) * (-Complex.I) ^ n = Complex.I ^ m := by
  have hI : Complex.I ^ n * Complex.I ^ n = (-1 : ℂ) ^ n := by
    rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq]
  have hneg : (-Complex.I : ℂ) ^ n = (-1 : ℂ) ^ n * Complex.I ^ n := by
    rw [← neg_one_mul Complex.I, mul_pow]
  have hone : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by
    rw [← mul_pow]
    norm_num
  calc Complex.I ^ (m + n) * (-Complex.I) ^ n
      = Complex.I ^ m * ((-1 : ℂ) ^ n * (Complex.I ^ n * Complex.I ^ n)) := by
        rw [pow_add, hneg]; ring
    _ = Complex.I ^ m * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by rw [hI]
    _ = Complex.I ^ m := by rw [hone, mul_one]

/-- **`|α − γ| + |γ| = |α|`, honestly, given `γ ≤ α`.** Truncated `ℕ` subtraction makes this false
without the hypothesis, and the hypothesis is exactly what the `Finset.Iic α` guard of the landed
Leibniz sum supplies.

Faithfulness: exact (helper). -/
theorem sum_sub_add_sum_of_le {α γ : Fin d → ℕ} (h : ∀ j, γ j ≤ α j) :
    (∑ i, (α - γ : Fin d → ℕ) i) + (∑ i, γ i) = ∑ i, α i := by
  have hpt : ∀ i : Fin d, (α - γ : Fin d → ℕ) i + γ i = α i := by
    intro i
    have hi := h i
    simp only [Pi.sub_apply]
    omega
  calc (∑ i, (α - γ : Fin d → ℕ) i) + (∑ i, γ i)
      = ∑ i, ((α - γ : Fin d → ℕ) i + γ i) := (Finset.sum_add_distrib).symm
    _ = ∑ i, α i := Finset.sum_congr rfl fun i _ => hpt i

/-! ## Layer S — the `ℝ → ℂ` reading of the landed `σ_ε` calculus -/

/-- **`S1`.** The complex-valued regularizer symbol is `C^∞` in the velocity frequency.

The landed `Nonlinear.differentiable_ofReal_sepsSymbol` is only `Differentiable`, so the
`ContDiff ℝ ∞` that the Leibniz rule needs is genuinely absent from the tree; it is one
composition away from the landed `Nonlinear.contDiff_sepsSymbol`.

No sign hypothesis on `ε` — `ε` enters only as `ε²`, matching `sepsSymbol`'s own regime.

Faithfulness: exact (helper — the `ℝ ↔ ℂ` seam of finding F6's landed layer). -/
theorem contDiff_ofReal_sepsSymbol (ε : ℝ) (k : LatticeVec d) :
    ContDiff ℝ ∞ (fun ζ : EuclideanSpace ℝ (Fin d) => ((sepsSymbol ε k ζ : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (Nonlinear.contDiff_sepsSymbol ε k)

/-- **`S2`.** The multi-index derivative of the complex-valued symbol is the inclusion of the
landed real-valued family `Nonlinear.sepsDerivSymbol`:

    ∂_ξ^β [ (σ_ε(k, ·) : ℂ) ] (ξ) = ( ∂_ξ^β σ_ε(k, ·) (ξ) : ℂ ) .

`Complex.ofRealCLM` is a continuous linear map, so this is `euclidCoordDerivFamily_clm`; the
first-order case is the landed `CoordSobolev.euclidCoordDerivX_ofReal`, and the same pattern at
`Complex.ofRealLI` is used at `Base/GevreySymbol/WeightCoordDeriv.lean:112`.

Faithfulness: exact (helper). -/
theorem euclidCoordDerivFamily_ofReal_sepsSymbol (ε : ℝ) (β : Fin d → ℕ) (k : LatticeVec d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.euclidCoordDerivFamily
        (fun ζ : EuclideanSpace ℝ (Fin d) => ((sepsSymbol ε k ζ : ℝ) : ℂ)) β ξ
      = ((Nonlinear.sepsDerivSymbol ε β k ξ : ℝ) : ℂ) := by
  rw [Nonlinear.sepsDerivSymbol_apply]
  exact euclidCoordDerivFamily_clm Complex.ofRealCLM (Nonlinear.contDiff_sepsSymbol ε k) β ξ

/-! ## Layer M — the two-factor Leibniz assembly -/

/-- **`M1` — `lem:P00-Smap`'s Leibniz display, on the `ℓ²` carrier.**

    ∂_ξ^β (σ_ε(k, ·) · ψ) (ξ)
      = Σ_{γ ≤ β} C(β,γ) · (∂_ξ^γ σ_ε(k, ·))(ξ) · (∂_ξ^{β−γ} ψ)(ξ) .

This **is** the tex's display `∂_η^α(σ_εφ) = Σ_{β≤α}C(α,β)(∂_η^{α−β}σ_ε)∂_η^βφ`, with `σ_ε` in the
**first** slot per the module docstring's first convention, so that the landed sum's own
`Finset.Iic` guard is what governs the truncated subtraction. **The tex's own reindex is not
performed**; the two forms are the same sum.

Route: `CoordSobolev.euclidCoordDerivFamily_mul` — same carrier as the landed `σ_ε` calculus, so
no transport — then `S2` termwise inside the `Finset.Iic` sum.

Regime: every `ε`, `β`, `k`, `ξ`, and every `C^∞` second factor. No inequality.

Faithfulness: exact. -/
theorem euclidCoordDerivFamily_sepsSymbol_mul (ε : ℝ) (β : Fin d → ℕ) (k : LatticeVec d)
    {ψ : EuclideanSpace ℝ (Fin d) → ℂ} (hψ : ContDiff ℝ ∞ ψ) (ξ : EuclideanSpace ℝ (Fin d)) :
    CoordSobolev.euclidCoordDerivFamily
        (fun z => ((sepsSymbol ε k z : ℝ) : ℂ) * ψ z) β ξ
      = ∑ γ ∈ Finset.Iic β, ((∏ j, Nat.choose (β j) (γ j) : ℕ) : ℂ)
          * ((Nonlinear.sepsDerivSymbol ε γ k ξ : ℝ) : ℂ)
          * CoordSobolev.euclidCoordDerivFamily ψ (β - γ) ξ := by
  rw [CoordSobolev.euclidCoordDerivFamily_mul β (contDiff_ofReal_sepsSymbol ε k) hψ ξ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [euclidCoordDerivFamily_ofReal_sepsSymbol ε γ k ξ]

/-- **`M2` — the velocity-moment family of `S_ε b_0`, written out.**

    sepsMoment ε b α (k, η)
      = Σ_{γ ≤ α} C(α,γ) · (−i)^{|γ|} · (∂_η^γ σ_ε)(k,η) · b_{α−γ}(k, η) .

The `(−i)^{|γ|}` is the normalization of the module docstring's second convention, **not** a sign
choice: it is what dividing `∂_η^α(σ_ε·b̂_0)` by `i^{|α|}` leaves behind.

Faithfulness: exact. -/
def sepsMoment (ε : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    MixedCoeffField d d :=
  fun k η => ∑ γ ∈ Finset.Iic α, ((∏ j, Nat.choose (α j) (γ j) : ℕ) : ℂ)
    * (-Complex.I) ^ (∑ j, γ j)
    * ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * b (α - γ) k η

/-- **`M2`, the `α = 0` collapse — and the place truncated `ℕ` subtraction dies for the
`Finset.Iic` index.**

`Finset.Iic 0 = {0}`, `C(0,0) = 1`, `(−i)^0 = 1`, `∂^0σ_ε = σ_ε`
(`Nonlinear.sepsDerivSymbol_zero`) and `0 − 0 = 0`, so the whole double sum is `S_ε b_0`. This is
the analogue for the `Finset.Iic` index of `dtMoment_zero`'s discharge for the `α − e_j` bracket;
**both are required and neither subsumes the other**, because they guard different subtractions. -/
@[simp]
theorem sepsMoment_zero (ε : ℝ) (b : (Fin d → ℕ) → MixedCoeffField d d) :
    sepsMoment ε b 0 = Seps ε (b 0) := by
  classical
  have hIic : Finset.Iic (0 : Fin d → ℕ) = {0} := by
    ext γ
    rw [MultiIndex.mem_Iic_pi, Finset.mem_singleton]
    constructor
    · intro h
      funext i
      exact Nat.le_zero.mp (h i)
    · intro h i
      simp [h]
  funext k η
  have hz : Nonlinear.sepsDerivSymbol ε (0 : Fin d → ℕ) k η = sepsSymbol ε k η := by
    exact Nonlinear.sepsDerivSymbol_zero ε k η
  rw [sepsMoment, hIic, Finset.sum_singleton, Seps_apply, hz]
  simp

/-- **`M3` — `lem:P00-Smap`'s conclusion on the coefficient carrier: `S_ε` preserves the
velocity-moment class, with an explicit family.**

If `b` names the velocity moments of `b_0` (`∂_η^α b̂_0 = i^{|α|} b̂_α`) and every fibre of `b_0`
is smooth, then `sepsMoment ε b` names the velocity moments of `S_ε b_0`.

Route: `M2`'s `α = 0` collapse puts the `α = 0` member at `σ_ε · b_0`; `M1` expands `∂_η^α` of
that; `hb` turns each `∂^{α−γ}b̂_0` into `i^{|α−γ|}b̂_{α−γ}`; and
`I_pow_add_mul_neg_I_pow` reconciles `i^{|α−γ|}` with `i^{|α|}(−i)^{|γ|}`, using
`sum_sub_add_sum_of_le` at the `Finset.Iic` guard.

⚠ **`hreg` is a divergence from the blueprint's `M3`, disclosed.** The blueprint states `M3` with
a `hreg` hypothesis already, and it is load-bearing: `iteratedCoordDerivX` is total and the
Leibniz rule's `ContDiff` side condition is not derivable. It is standing data throughout this
development (the `S3RegX` bundle's content).

Regime: every `ε` (no sign condition), every `α`, `k`.

Faithfulness: exact — this is `lem:P00-Smap` on the coefficient carrier. -/
theorem isVelocityMomentFamily_sepsMoment (ε : ℝ)
    {b : (Fin d → ℕ) → MixedCoeffField d d} (hb : IsVelocityMomentFamily b)
    (hreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => b 0 m (xToEuclidean ζ))) :
    IsVelocityMomentFamily (sepsMoment ε b) := by
  classical
  intro α k
  -- the `α = 0` member is `σ_ε · b_0`
  have h0 : (fun ζ : X d => sepsMoment ε b 0 k (xToEuclidean ζ))
      = fun ζ : X d => ((sepsSymbol ε k (xToEuclidean ζ) : ℝ) : ℂ)
          * b 0 k (xToEuclidean ζ) := by
    rw [sepsMoment_zero]
    rfl
  -- smoothness of the velocity fibre on the `ℓ²` carrier
  have hbfib : ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin d) => b 0 k ξ) := by
    have h := hreg k
    have hcomp : (fun ξ : EuclideanSpace ℝ (Fin d) => b 0 k ξ)
        = (fun ζ : X d => b 0 k (xToEuclidean ζ)) ∘ (CoordSobolev.toEuclid d).symm := by
      funext ξ
      rfl
    rw [hcomp]
    exact h.comp (CoordSobolev.toEuclid d).symm.toContinuousLinearMap.contDiff
  rw [h0]
  funext ζ
  rw [← euclidCoordDerivFamily_xToEuclidean
      (fun ξ : EuclideanSpace ℝ (Fin d) => ((sepsSymbol ε k ξ : ℝ) : ℂ) * b 0 k ξ) α ζ,
    euclidCoordDerivFamily_sepsSymbol_mul ε α k hbfib (xToEuclidean ζ), sepsMoment,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun γ hγ => ?_
  have hle : ∀ j, γ j ≤ α j := MultiIndex.mem_Iic_pi.mp hγ
  -- `hb` at the shifted index, read through the carrier bridge
  have hmom : CoordSobolev.euclidCoordDerivFamily
        (fun ξ : EuclideanSpace ℝ (Fin d) => b 0 k ξ) (α - γ) (xToEuclidean ζ)
      = Complex.I ^ (∑ i, (α - γ : Fin d → ℕ) i) * b (α - γ) k (xToEuclidean ζ) := by
    rw [euclidCoordDerivFamily_xToEuclidean]
    exact congrFun (hb (α - γ) k) ζ
  have hsign : Complex.I ^ (∑ i, (α - γ : Fin d → ℕ) i)
      = Complex.I ^ (∑ i, α i) * (-Complex.I) ^ (∑ j, γ j) := by
    rw [← sum_sub_add_sum_of_le hle]
    exact (I_pow_add_mul_neg_I_pow _ _).symm
  rw [hmom, hsign]
  ring

/-! ## `M4` — the `𝒟ₜ` bracket, named once -/

/-- **`M4` — the `α`-th velocity moment of `𝒟ₜ c_0`, named.**

    dtMoment t c α j (k, η) = i(η − t·k)_j · c_α(k, η) + α_j · c_{α − e_j}(k, η) .

This is item 2's right-hand side, given a name so that neither the regularized side (`M5`) nor the
unregularized side (`Profile/Unreg.lean`) writes it inline — two spellings of one bracket in one
tree is the failure `run_acceleration.md` §1.3 records.

Faithfulness: exact (naming). -/
def dtMoment (t : ℝ) (c : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ) :
    Fin d → MixedCoeffField d d :=
  fun j k η => Nonlinear.dtSymbol t k η j * c α k η + (α j : ℂ) * c (α - Pi.single j 1) k η

@[simp]
theorem dtMoment_apply (t : ℝ) (c : (Fin d → ℕ) → MixedCoeffField d d) (α : Fin d → ℕ)
    (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    dtMoment t c α j k η
      = Nonlinear.dtSymbol t k η j * c α k η + (α j : ℂ) * c (α - Pi.single j 1) k η := rfl

/-- **`M4`, the `α = 0` collapse — and the place truncated `ℕ` subtraction dies for the
`α − e_j` bracket.**

At `α = 0` the remainder's coefficient `(0 : ℂ)` kills it, so the bracket is `dtMul t (c 0)`. The
truncated subtraction `0 - Pi.single j 1 = 0` is never inspected: it is the *coefficient* that
vanishes, not the index. -/
@[simp]
theorem dtMoment_zero (t : ℝ) (c : (Fin d → ℕ) → MixedCoeffField d d) :
    dtMoment t c 0 = dtMul t (c 0) := by
  funext j k η
  rw [dtMoment_apply, dtMul_apply]
  simp

/-- **`M4`, the naming equation.** `dtMoment t c α j` *is* the `α`-th velocity moment of
`(𝒟ₜ c_0)_j`, which is item 2 (`eq:P07-leibniz`) restated at `dtMoment`.

⚠ The `hreg` divergence of item 2 is inherited; see `iteratedCoordDerivX_dtSymbol_mul`.

Faithfulness: weaker: a standing `ContDiff ℝ ∞` hypothesis on the `α = 0` velocity fibre is added,
which `eq:P07-leibniz` does not state, because `iteratedCoordDerivX` is total. -/
theorem iteratedCoordDerivX_dtMul {c : (Fin d → ℕ) → MixedCoeffField d d}
    (hc : IsVelocityMomentFamily c)
    (hreg : ∀ m : LatticeVec d, ContDiff ℝ ∞ (fun ζ : X d => c 0 m (xToEuclidean ζ)))
    (t : ℝ) (α : Fin d → ℕ) (j : Fin d) (k : LatticeVec d) :
    CoordSobolev.iteratedCoordDerivX α
        (fun ζ : X d => dtMul t (c 0) j k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i) * dtMoment t c α j k (xToEuclidean ζ) := by
  have h := iteratedCoordDerivX_dtSymbol_mul hc hreg t α j k
  rw [show (fun ζ : X d => dtMul t (c 0) j k (xToEuclidean ζ))
      = fun ζ : X d => Nonlinear.dtSymbol t k (xToEuclidean ζ) j
          * c 0 k (xToEuclidean ζ) from rfl, h]
  rfl

end

end Limit

end LandauDamping
