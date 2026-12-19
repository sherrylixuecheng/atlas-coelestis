import Mathlib
import LandauDamping.Base.FieldTrace.FiberSobolev.FiberBounds

/-!
# The `W^{q,2}` aggregate bound and the regularizer's linearity -- P00A `M008.g`/`M013`

Two independent consequences of `M008.e`.

**`M008.g`** aggregates the per-derivative `L²` bounds into the `η`-Sobolev norm of the fibre, in
the honest single-Gaussian form

    ‖J_ε a k‖_{W^{q,2}}  ≤  C_{ε,q} · e^{-ε²|k|²} · ‖h‖_{L²},

`C_{ε,q} := CepsHonest` being uniform in `k`. **`M013`** records that the regularizer is
subtractive in the data and that the `L²` class is closed under differences -- the facts the
Lipschitz-in-data estimates of `L9` run on.

## What "honest" means here, and why it matters

The packet displays the two-factor form `(1+|k|)^{-q} e^{-cε²|k|²}`. **`M008.g` proves the
single-Gaussian form instead**, and that is deliberate: a single Gaussian in `k` already dominates
every polynomial, so the `(1+|k|)^{-q}` factor is decorative for summability purposes. Deriving it
is the `M008.h` corollary, not a strengthening. Stating the honest form first keeps the constant
*explicitly* uniform in `k`, which is what the lattice sum of `M010` needs.

The trade is recorded in `CepsHonest`: it is uniform in `k` but **blows up as `ε ↓ 0`**. That is
intrinsic — the kernel's derivatives grow as the regularization is removed — and it is why the
whole `FieldTrace` layer is stated at fixed `ε`.

## Two places the constant-free Plancherel shows through

`M008.g`'s source form carries a factor `(√c_d)⁻¹`, inherited from `fiber_L2_le`'s `c_d^{-1/2}`.
**Here that factor is `1`**, because slice 2 established that the framework's Plancherel constant
is `1` and defined `mixedL2Norm` accordingly. So:

* `CepsHonest d n ε q` is just `youngConst ε q`, with the `d` parameter retained only to keep the
  downstream signature stable;
* the fibre bound `hAle` reads `‖a k‖_{L²} ≤ ‖h‖_{L²}` with no prefactor.

This is the third place the constant-free choice pays off, after `mixedL2Norm_coeffFieldOf` and
`fiber_L2_le` itself. Recorded because a reader comparing against the source will find a factor
missing and should know it is `1` rather than dropped.

## `M013`'s integral split is not free

`Jeps_sub` needs `∫(f − g) = ∫f − ∫g`, which requires **both** integrands integrable — a Bochner
integral of a non-integrable function is `0` by convention, so without integrability the two sides
genuinely differ. `integrable_smul_kernel` (`M008.d`) supplies it. **This is the second time in
Phase 4 that a linearity lemma turned on exactly this point**; the first was
`Volterra/Uniqueness.lean`'s `volterraOp_sub`, where it was the only non-free ingredient of the
whole debt.

`MixedCoeffL2_sub` is the countable-sum Minkowski bound `‖a₁−a₂‖² ≤ 2‖a₁‖² + 2‖a₂‖²`, applied
fibrewise and summed in `ℝ≥0∞`.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 2864-3011 (`M008.g`) and
3257-3330 (`M013`) at TestProject tag `phase4-reference` (`d806e17`). Statements verbatim modulo
the pullback vocabulary, `latticeFreqSq k` becoming `latticeNorm k ^ 2`, and the `c_d` removal
above.
-/

open MeasureTheory
open CylinderFourier
open PeriodicBox
open Geometry
open CoordSobolev
open MultiIndex
open scoped BigOperators ENNReal NNReal ContDiff

namespace FieldTrace

noncomputable section

section M008g

variable {d n : ℕ} {ε : ℝ}

/-! ## `M008.g` -- the `W^{q,2}` aggregate -/

/-- **M008.g (Bochner bridge).**  For `f ∈ L²`, the Bochner squared `L²` integral equals the square
of the real `eLpNorm`: `∫ ‖f‖² = ((eLpNorm f 2).toReal)²`.  Proved through the `L²` inner product
(`‖F‖² = re⟪F,F⟫ = ∫ ‖F‖²` for the `Lp` representative `F = hf.toLp f`), mirroring
`integral_normSq_eq_fourier`. -/
theorem integral_norm_sq_eq_eLpNorm_toReal_sq {f : X n → ℂ} (hf : MemLp f 2 volume) :
    ∫ η : X n, ‖f η‖ ^ 2 = ((eLpNorm f 2 volume).toReal) ^ 2 := by
  have hFf : ⇑(hf.toLp f) =ᵐ[volume] f := hf.coeFn_toLp
  have hii := L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (hf.toLp f)
  have h2 : (∫ x, RCLike.re (inner ℂ ((hf.toLp f) x) ((hf.toLp f) x)))
      = ∫ x, ‖(hf.toLp f) x‖ ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall (fun x => inner_self_eq_norm_sq _))
  have hkey : ‖hf.toLp f‖ ^ 2 = ∫ x, ‖(hf.toLp f) x‖ ^ 2 := by
    calc ‖hf.toLp f‖ ^ 2
        = RCLike.re (inner ℂ (hf.toLp f) (hf.toLp f)) :=
          (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
      _ = ∫ x, ‖(hf.toLp f) x‖ ^ 2 := by
          rw [L2.inner_def, ← h2]
          exact (RCLike.reCLM.integral_comp_comm hii).symm
  calc ∫ η : X n, ‖f η‖ ^ 2
      = ∫ η : X n, ‖(hf.toLp f) η‖ ^ 2 :=
        integral_congr_ae (hFf.mono (fun x hx => by simp only [hx]))
    _ = ‖hf.toLp f‖ ^ 2 := hkey.symm
    _ = ((eLpNorm f 2 volume).toReal) ^ 2 := by rw [Lp.norm_toLp]

/-! ### `M008.g` -- **retired by the P11 slice-3 repair**

`eLpNorm_iteratedCoordDerivX_JepsX_toReal_le` and `etaSobolevNorm_Jeps_le` stood here. Both
consumed `FiberBounds.eLpNorm_iteratedCoordDerivX_JepsX_le`, which the repair retires (see that
module's disposal note): the derivative-on-kernel identity behind it needs `Integrable (a k)`, and
the repaired fibre has only `a k in L2`. Neither statement is false; both are unreachable without
a Gaussian-domination convolution calculus, and both are **consumerless**, their only downstream
node `DensityTraceBound.regularized_fiber_Wq2_bound` being retired with them.

`CepsHonest` and `CepsHonest_pos` are left in place and are now **unused by any live chain**; they
are `youngConst` under another name and deleting them is a separate decision.
`integral_norm_sq_eq_eLpNorm_toReal_sq` is likewise left in place -- it is generic `L2` bookkeeping,
and `HeatConv.integral_norm_sq_eq_eLpNorm_sq` is its measure-generic restatement, which the live
chain uses.
-/

/-- **M008.g.**  The honest aggregate `W^{q,2}_η` constant
`CepsHonest d n ε q := youngConst ε q · (√(cd d n))⁻¹`.  Uniform in `k`; blows up as `ε ↓ 0`.
Kept opaque-positive (`CepsHonest_pos`).

**Unused by any live chain since the P11 slice-3 repair** -- see the retirement note above. -/
noncomputable def CepsHonest (_d n : ℕ) (ε : ℝ) (q : ℕ) : ℝ :=
  youngConst (d := n) ε q

/-- **M008.g.**  `CepsHonest d n ε q > 0` (`youngConst > 0` and `√(cd d n) > 0`). -/
theorem CepsHonest_pos (hε : 0 < ε) (q : ℕ) : 0 < CepsHonest d n ε q := by
  rw [CepsHonest]
  exact youngConst_pos (d := n) hε q

end M008g

/-! ## `M013` -- linearity of the regularizer -/

section M013

variable {d n : ℕ}

/-- The Gaussian symbol is subtractive in the data fibre. Pure algebra, no hypotheses. -/
theorem Seps_sub (ε : ℝ) (a₁ a₂ : MixedCoeffField d n) (k : LatticeVec d) :
    Seps ε (a₁ - a₂) k = Seps ε a₁ k - Seps ε a₂ k := by
  funext ξ
  simp only [Seps_apply, Pi.sub_apply]
  ring

/-- **`M013`.** The composite regularizer is subtractive in the data.

**The integral split is the whole content**, and it is not free: `∫(f − g) = ∫f − ∫g` needs both
integrands integrable, since a Bochner integral of a non-integrable function is `0` by convention.
After the P11 slice-3 repair that integrability comes from `HeatConv`'s Cauchy-Schwarz
(`integrable_thetaepsHeat_mul_fiber`, `L²·L² ⊆ L¹`) rather than from `M008.d`'s
`integrable_smul_kernel`, which needed the retired `L¹` inner factor -- which is why this lemma
still carries the full data bundle for *both* arguments. -/
theorem Jeps_sub {ε : ℝ} (hε : 0 < ε) {a₁ a₂ : MixedCoeffField d n}
    (hm₁ : ∀ k, AEStronglyMeasurable (a₁ k) volume) (ha₁ : MixedCoeffL2 a₁)
    (hm₂ : ∀ k, AEStronglyMeasurable (a₂ k) volume) (ha₂ : MixedCoeffL2 a₂)
    (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin n)) :
    Jeps ε (a₁ - a₂) k η = Jeps ε a₁ k η - Jeps ε a₂ k η := by
  have hi₁ := integrable_thetaepsHeat_mul_fiber hε a₁ hm₁ ha₁ k η
  have hi₂ := integrable_thetaepsHeat_mul_fiber hε a₂ hm₂ ha₂ k η
  rw [Jeps_apply, Jeps_apply, Jeps_apply, ← mul_sub, ← integral_sub hi₁ hi₂]
  congr 1
  refine integral_congr_ae (ae_of_all _ (fun ξ => ?_))
  simp only [Pi.sub_apply]
  ring

/-- **`M013`.** The mixed coefficient `L²` class is closed under differences: countable-sum
Minkowski, `‖a₁ − a₂‖² ≤ 2‖a₁‖² + 2‖a₂‖²`, applied fibrewise and summed in `ℝ≥0∞`. -/
theorem MixedCoeffL2_sub {a₁ a₂ : MixedCoeffField d n}
    (hm₁ : ∀ k, AEStronglyMeasurable (a₁ k) volume)
    (_hm₂ : ∀ k, AEStronglyMeasurable (a₂ k) volume)
    (ha₁ : MixedCoeffL2 a₁) (ha₂ : MixedCoeffL2 a₂) :
    MixedCoeffL2 (a₁ - a₂) := by
  have hmeasint : ∀ (a : MixedCoeffField d n), (∀ k, AEStronglyMeasurable (a k) volume) →
      ∀ k, AEMeasurable (fun η => mixedCoeffSquareIntegrand a k η) volume := by
    intro a hm k
    simp only [mixedCoeffSquareIntegrand]
    exact ((hm k).aemeasurable.enorm).pow_const 2
  have hfiber : ∀ k, (∫⁻ η, mixedCoeffSquareIntegrand (a₁ - a₂) k η)
      ≤ 2 * (∫⁻ η, mixedCoeffSquareIntegrand a₁ k η)
        + 2 * (∫⁻ η, mixedCoeffSquareIntegrand a₂ k η) := by
    intro k
    calc (∫⁻ η, mixedCoeffSquareIntegrand (a₁ - a₂) k η)
        ≤ ∫⁻ η, (2 * mixedCoeffSquareIntegrand a₁ k η
                  + 2 * mixedCoeffSquareIntegrand a₂ k η) := by
          refine lintegral_mono (fun η => ?_)
          simp only [mixedCoeffSquareIntegrand, Pi.sub_apply]
          have hr : ‖a₁ k η - a₂ k η‖ ^ 2 ≤ 2 * ‖a₁ k η‖ ^ 2 + 2 * ‖a₂ k η‖ ^ 2 := by
            nlinarith [norm_sub_le (a₁ k η) (a₂ k η), norm_nonneg (a₁ k η),
              norm_nonneg (a₂ k η), norm_nonneg (a₁ k η - a₂ k η),
              sq_nonneg (‖a₁ k η‖ - ‖a₂ k η‖)]
          have hcast : ‖a₁ k η - a₂ k η‖ₑ ^ 2 ≤ ENNReal.ofReal (‖a₁ k η - a₂ k η‖ ^ 2) := by
            rw [← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          refine hcast.trans ?_
          calc ENNReal.ofReal (‖a₁ k η - a₂ k η‖ ^ 2)
              ≤ ENNReal.ofReal (2 * ‖a₁ k η‖ ^ 2 + 2 * ‖a₂ k η‖ ^ 2) :=
                ENNReal.ofReal_le_ofReal hr
            _ = 2 * ‖a₁ k η‖ₑ ^ 2 + 2 * ‖a₂ k η‖ₑ ^ 2 := by
                rw [ENNReal.ofReal_add (by positivity) (by positivity),
                    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
                    ← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm,
                    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
      _ = 2 * (∫⁻ η, mixedCoeffSquareIntegrand a₁ k η)
            + 2 * (∫⁻ η, mixedCoeffSquareIntegrand a₂ k η) := by
          rw [lintegral_add_left' ((hmeasint a₁ hm₁ k).const_mul 2),
              lintegral_const_mul' 2 _ (by simp), lintegral_const_mul' 2 _ (by simp)]
  have hbound : mixedCoeffSquare (a₁ - a₂)
      ≤ 2 * mixedCoeffSquare a₁ + 2 * mixedCoeffSquare a₂ := by
    calc mixedCoeffSquare (a₁ - a₂)
        ≤ ∑' k : LatticeVec d, (2 * (∫⁻ η, mixedCoeffSquareIntegrand a₁ k η)
                  + 2 * (∫⁻ η, mixedCoeffSquareIntegrand a₂ k η)) := by
          rw [mixedCoeffSquare_eq_tsum_lintegral]; exact ENNReal.tsum_le_tsum hfiber
      _ = 2 * mixedCoeffSquare a₁ + 2 * mixedCoeffSquare a₂ := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
              mixedCoeffSquare_eq_tsum_lintegral, mixedCoeffSquare_eq_tsum_lintegral]
  refine lt_of_le_of_lt hbound ?_
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by simp) ha₁, ENNReal.mul_lt_top (by simp) ha₂⟩

end M013

end

end FieldTrace
