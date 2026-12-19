import LandauDamping.Limit.CauchyRepair.UniqDerived

/-!
# P15a Layer H-E items 49–50 — the `σ_ε`-derivative multiplier and the streaming shear at one
order lower

Two estimates the regularized half of `prop:P15a-cauchy-repaired` needs and the unregularized half
did not.

## Item 49 and `GATE-F-bis`

The blueprint's item 49 — a Sobolev bound for a multiplier dominated by `C·⟨k,η⟩^{-n}` — **is
already landed**, at a general symbol and a general (signed) exponent, as
`Limit.sobolevNormQ_symbol_mul_le` (`CauchyRepair/Streaming.lean`, written for the streaming symbol
at `n = 1`). What this module adds is its two instantiations at `∂_η^γ σ_ε`, which is where
`GATE-F-bis` is spent:

* **(ii), the bracket-gain form** — `sobolevNormQ_sepsDerivSymbol_mul_le`, off
  `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le`
  (`|∂^γ_η σ_ε| ≤ Σ^{(|γ|)}⟨k,η⟩^{−|γ|}`). It **gains `|γ|` Sobolev orders**, which is exactly what
  pays for the derivative `𝒟ₜ` costs at the `γ ≠ 0` Leibniz remainders of `sepsMoment`, where no
  cancellation is available. The exponent count is `q_0 − |γ| + 1 ≤ q_0` for `|γ| ≥ 1`.
* **(iii), the multiplier form** — `sobolevNormQ_sepsDerivSymbol_mul_le_multiplier`, off
  `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one` (`|∂^γ_η σ_ε| ≤ Σ^{(|γ|)}`). It
  gains nothing and costs nothing, which is all that is wanted at `γ = 0`, where the exact
  cancellation `eq:P15a-exact-cancel` (`CauchyRepair/Cancellation.lean`) does the work instead.

P10's `GATE-F` fixed the convention as (iii) alone, on the stated ground that "Layer M as scoped
needs no bound at all". **That resolution is amended here, not overridden**: both forms are landed
facts about `σ_ε` and this module names both, so a consumer can cite whichever mechanism its
summand has. With (iii) alone the `γ ≠ 0` summands are *not* controllable — dropping the bracket
drops precisely the gain that pays for the lost derivative.

**Both constants are `ε`-free**: `GaussianSymbol.SigmaConst d n` takes no `ε` argument, and the only
hypothesis on `ε` is `0 < ε`. That is what keeps the regularized estimates `ε`-uniform, which is the
whole point of `prop:P15a-cauchy-repaired`.

## Item 50 — the streaming shear, measured one order lower

    ‖Φ·𝒟ₜg‖_{H^{q_0−1}} ≤ (1+|t|)·(the vector product estimate's bound on ‖Φ·g‖_{H^{q_0}}) .

The mechanism is `lem:P15a-divfree`: `Nonlinear.dtSymbol_shift` moves the streaming symbol from the
**inner** (shifted) frequency to the **outer** one, where it is a plain Fourier multiplier of order
one and item 49 prices it at `(1+|t|)·⟨k,η⟩`. The alternative — pricing `𝒟ₜ` on the data first, by
`sobolevNormQ_dtMoment_le` — costs one Sobolev order **on `g`**; this costs one order on the
left-hand side instead, which is the form the `γ ≠ 0` Leibniz remainders need, since there the
bracket gain of item 49(ii) is what refunds it.

Because the outer symbol depends on the component index `j`, the constant cannot be pulled out of
the `Fin d`-sum before the shear is decomposed: `shearDot t E (dtMul t g)` is genuinely
`Fin d`-indexed for the same reason blueprint finding **N3** gives, so the decomposition into `d`
single-component scalar shears (`CauchyRepair/VectorProduct.lean`) is used here too, and the
right-hand side has the **per-component** shape of `shearDot_vector_sobolevNormQ_le` rather than the
scalar shape of `shearDot_sobolevNormQ_le`.

## Interval and regime

Every real `t` — the constant `1 + |t|` is even in `t`, and `ht : 0 ≤ t` is carried only for
interface fidelity with `shearDot_sobolevNormQ_le`, as there. Every `d ≥ 1`, every `q_0` with
`q0Admissible P q0` (from which `1 ≤ q_0` and `d/2 < q_0` are derived, not assumed), every `ε > 0`
for the symbol lemmas and no sign condition on `ε` anywhere else.

## Source

`IntakeTex/P15_epsilon_limit_and_scattering_pedantic.tex` (`prop:P15-cauchy`'s proof) and
`lem:P00-Smap` / `eq:P08-sigma-deriv` for the symbol bound — the first time in this development that
`lem:P00-Smap` is needed **as an estimate** rather than as an identity.
-/

namespace LandauDamping

namespace Limit

open CylinderFourier FieldTrace Geometry MeasureTheory MultiIndex PeriodicBox
open scoped ContDiff

noncomputable section

variable {d : ℕ}

/-! ## Item 49 — the `σ_ε`-derivative multiplier, both conventions of `GATE-F-bis` -/

/-- **Item 49, `GATE-F-bis` branch (ii) — the bracket-gain form.**

    ‖(∂_η^γ σ_ε)·c‖_{H^{q}} ≤ Σ^{(|γ|)}·‖c‖_{H^{q−|γ|}} ,

with finiteness of the left-hand side. `Limit.sobolevNormQ_symbol_mul_le` at the **negative**
exponent `n = −|γ|`, whose domination slot is the landed
`GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le` read through
`Nonlinear.sepsDerivSymbol_apply`.

**The constant is `ε`-free** — `GaussianSymbol.SigmaConst d |γ|` takes no `ε` argument — so this is
the estimate that keeps the regularized `Lin` bound `ε`-uniform. The `|γ|` orders *gained* here are
what pay for the order `𝒟ₜ` loses at the `γ ≠ 0` Leibniz remainders of `sepsMoment`, where the
exact cancellation of `eq:P15a-exact-cancel` is unavailable because the two moment indices are
mismatched.

Regime: every `ε > 0`, every multi-index `γ`, every real `q`, every `d`.

Faithfulness: exact — `eq:P08-sigma-deriv` transported to a norm estimate on the coefficient
carrier. -/
theorem sobolevNormQ_sepsDerivSymbol_mul_le {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ) (q : ℝ)
    (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight (q - ((∑ j, γ j : ℕ) : ℝ)))
      (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
          (fun k η => ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * c k η)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry
            (fun k η => ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * c k η))
          ≤ GaussianSymbol.SigmaConst d (∑ j, γ j)
              * sobolevNormQ (q - ((∑ j, γ j : ℕ) : ℝ)) (mixedCoeffUncurry c) := by
  have hshift : q + -((∑ j, γ j : ℕ) : ℝ) = q - ((∑ j, γ j : ℕ) : ℝ) := by ring
  have hdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)‖
        ≤ GaussianSymbol.SigmaConst d (∑ j, γ j)
            * mixedBracket k η ^ (-((∑ j, γ j : ℕ) : ℝ)) := by
    intro k η
    rw [Complex.norm_real, Real.norm_eq_abs, Nonlinear.sepsDerivSymbol_apply]
    exact GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le γ hε k η
  have hfin' : weightedCoeffSq (sobolevWeight (q + -((∑ j, γ j : ℕ) : ℝ)))
      (mixedCoeffUncurry c) ≠ ⊤ := by rw [hshift]; exact hfin
  have h := sobolevNormQ_symbol_mul_le (q := q) (n := -((∑ j, γ j : ℕ) : ℝ))
    (GaussianSymbol.SigmaConst_nonneg d (∑ j, γ j))
    (fun k η => ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)) hdom c hfin'
  rwa [hshift] at h

/-- **Item 49, `GATE-F-bis` branch (iii) — the multiplier form.**

    ‖(∂_η^γ σ_ε)·c‖_{H^{q}} ≤ Σ^{(|γ|)}·‖c‖_{H^{q}} ,

with finiteness of the left-hand side. `Limit.sobolevNormQ_symbol_mul_le` at `n = 0`, off the
landed `GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one` (the bracket **dropped**, since
`⟨k,η⟩ ≥ 1` and the exponent `−|γ|` is nonpositive).

This is the convention P10's `GATE-F` fixed, and it is the right one at `γ = 0`: there no bracket
is gained and none is needed, because `eq:P15a-exact-cancel` removes the lost derivative exactly
rather than paying for it. **It is not sufficient at `γ ≠ 0`** — see the module docstring and
`sobolevNormQ_sepsDerivSymbol_mul_le`.

Faithfulness: exact — `eq:P08-sigma-deriv`'s bracket-dropped corollary as a norm estimate. -/
theorem sobolevNormQ_sepsDerivSymbol_mul_le_multiplier {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ)
    (q : ℝ) (c : MixedCoeffField d d)
    (hfin : weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry c) ≠ ⊤) :
    weightedCoeffSq (sobolevWeight q) (mixedCoeffUncurry
          (fun k η => ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * c k η)) ≠ ⊤
      ∧ sobolevNormQ q (mixedCoeffUncurry
            (fun k η => ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ) * c k η))
          ≤ GaussianSymbol.SigmaConst d (∑ j, γ j) * sobolevNormQ q (mixedCoeffUncurry c) := by
  have hdom : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)‖
        ≤ GaussianSymbol.SigmaConst d (∑ j, γ j) * mixedBracket k η ^ (0 : ℝ) := by
    intro k η
    rw [Real.rpow_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
      Nonlinear.sepsDerivSymbol_apply]
    exact GaussianSymbol.abs_euclidCoordDerivFamily_sepsSymbol_le_one γ hε k η
  have h := sobolevNormQ_symbol_mul_le (q := q) (n := 0)
    (GaussianSymbol.SigmaConst_nonneg d (∑ j, γ j))
    (fun k η => ((Nonlinear.sepsDerivSymbol ε γ k η : ℝ) : ℂ)) hdom c (by rwa [add_zero])
  rwa [add_zero] at h

/-! ## The streaming symbol at the outer frequency, one component at a time -/

/-- **Summability transfers from the datum to the streaming bracket.** After
`Nonlinear.dtSymbol_shift` the bracket's symbol is the `l`-independent constant
`i(η − t·k)_j`, so the lattice family of `𝒟ₜg` is a scalar multiple of that of `g`. -/
theorem summable_shear_dtMul_of_summable (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d)
    (h : Summable fun l : LatticeVec d =>
      E l j * g (k - l) (η - t • latticeToEuclidean l)) :
    Summable fun l : LatticeVec d =>
      E l j * dtMul t g j (k - l) (η - t • latticeToEuclidean l) := by
  refine (h.mul_left (Nonlinear.dtSymbol t k η j)).congr fun l => ?_
  rw [dtMul_apply, Nonlinear.dtSymbol_shift]
  ring

/-- **`lem:P15a-divfree` on one component.** The single-component scalar shear of the streaming
bracket is the outer-frequency symbol times the single-component scalar shear of the datum:

    (Φ_j·(𝒟ₜg)_j)^(k,η) = i(η − t·k)_j · (Φ_j·g)^(k,η) .

`Nonlinear.dtSymbol_shift` termwise, then `tsum_mul_left` — which is unconditional, so **no
summability is needed**: both sides are the same `tsum` up to a constant factor.

Faithfulness: exact (helper). -/
theorem shearDot_singleField_dtMul (t : ℝ) (E : LatticeVec d → Fin d → ℂ) (j : Fin d)
    (g : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) :
    shearDot t (singleField E j) (fun _ => dtMul t g j) k η
      = Nonlinear.dtSymbol t k η j * shearDot t (singleField E j) (fun _ => g) k η := by
  have h1 := congrFun (congrFun (shearDot_singleField t E j (dtMul t g j)) k) η
  have h2 := congrFun (congrFun (shearDot_singleField t E j g) k) η
  rw [h1, h2, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  rw [dtMul_apply, Nonlinear.dtSymbol_shift]
  ring

/-- **The streaming shear, decomposed with the symbol outside.**

    (Φ·𝒟ₜg)^(k,η) = ∑_j i(η − t·k)_j · (Φ_j·g)^(k,η) ,

the `Fin d`-decomposition of `CauchyRepair/VectorProduct.lean` composed with
`shearDot_singleField_dtMul`. The summability hypothesis is about the **datum's** lattice family,
not the bracket's; `summable_shear_dtMul_of_summable` transfers it.

Faithfulness: exact (helper). -/
theorem shearDot_dtMul_eq_sum_singleField (t : ℝ) (E : LatticeVec d → Fin d → ℂ)
    (g : MixedCoeffField d d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d))
    (hsum : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      E l j * g (k - l) (η - t • latticeToEuclidean l)) :
    shearDot t E (dtMul t g) k η
      = ∑ j : Fin d, Nonlinear.dtSymbol t k η j
          * shearDot t (singleField E j) (fun _ => g) k η := by
  classical
  rw [shearDot_eq_sum_singleField t E (dtMul t g) k η
    fun j => summable_shear_dtMul_of_summable t E g k η j (hsum j)]
  exact Finset.sum_congr rfl fun j _ => shearDot_singleField_dtMul t E j g k η

/-! ## Item 50 — the streaming shear measured one Sobolev order lower -/

/-- **Item 50 — the packet's one genuinely new inequality.**

    ‖Φ·𝒟ₜg‖_{H^{q_0−1}}
      ≤ (1+|t|)·∑_j 2^{q_0}·[ (∑_ℓ‖Ê(ℓ)_j‖)·‖g‖_{H^{q_0}}
                              + (√2⟨t⟩)^{q_0}·(∑_ℓ(⟨ℓ⟩^{q_0}‖Ê(ℓ)_j‖)²)^{1/2}·‖g‖_{ℓ¹_kL²_η} ] .

The right-hand side is the landed vector product estimate's bound on `‖Φ·g‖_{H^{q_0}}` — the datum
is measured at order `q_0`, **not** `q_0 + 1` — and the whole price of the streaming bracket is the
factor `(1+|t|)` and the one order dropped on the left.

## Route

`shearDot_dtMul_eq_sum_singleField` puts the streaming symbol at the outer frequency, one component
at a time (`lem:P15a-divfree`); `sobolevNormQ_finsetSum_le` splits the `Fin d`-sum;
`Limit.sobolevNormQ_symbol_mul_le` at `n = 1` and `C = 1 + |t|` prices each outer symbol against
`norm_dtSymbol_le`, raising the weight from `q_0 − 1` to `q_0`; and the landed
`shearDot_sobolevNormQ_le` closes each single-component scalar shear, its `ℓ¹`-in-`j` slots
discharged **exactly** by `sum_norm_singleField`, so no constant is lost by the decomposition.

## Hypotheses

* `hE1 j`, `hE2 j` — the two mode summabilities per slot, as in
  `shearDot_vector_sobolevNormQ_le`.
* `hgfin` is the standing `weightedCoeffSq … ≠ ⊤` at order `q_0`, on the dominating side;
  `l1L2Norm g ≠ ⊤` is derived from it inside the dep, not assumed.
* `hsum` is fibrewise lattice summability of the **datum's** family, which is what makes the
  decomposition true rather than vacuous; the bracket's own summability is derived.
* `ht : 0 ≤ t` is carried for interface fidelity with `shearDot_sobolevNormQ_le` and is unused —
  `1 + |t|` and `jbr t` are both even in `t`.

⚠ **Divergence from the blueprint's displayed right-hand side, disclosed.** The blueprint writes
item 50's bound as `(1+t)·(item 23's right-hand side at order q_0)`, i.e. with item 23's *scalar*
`∑_j ‖Ê(ℓ)_j‖` factors. That shape is not available: the outer streaming symbol `i(η−t·k)_j` carries
the component index, so the `j`-sum cannot be collapsed before the shear is decomposed, and the
honest right-hand side is the **per-component** one of `shearDot_vector_sobolevNormQ_le` (item 31).
This is blueprint finding **N3** recurring one layer down; the two shapes differ by the ℓ²-triangle
inequality `√(∑_ℓ(⟨ℓ⟩^{q_0}∑_j‖Ê(ℓ)_j‖)²) ≤ ∑_j√(∑_ℓ(⟨ℓ⟩^{q_0}‖Ê(ℓ)_j‖)²)`, so the landed form is
the weaker (larger) bound and dominates the blueprint's display term by term.

Regime: every `d ≥ 1`, every `q_0` with `q0Admissible P q0`, every real `t`.

Faithfulness: weaker: the constant carries the factor `1 + |t|` of blueprint finding **M1** (the
source's `p(ξ) ≤ ⟨ξ⟩` bound drops it), and the right-hand side has the per-component shape of item
31 rather than the scalar shape of item 23, per the disclosure above. -/
theorem sobolevNormQ_shearDot_dtMul_le (P : LDParameters d) {q0 : ℝ} (hq0 : q0Admissible P q0)
    {t : ℝ} (ht : 0 ≤ t) (E : LatticeVec d → Fin d → ℂ) (g : MixedCoeffField d d)
    (hE1 : ∀ j : Fin d, Summable fun l : LatticeVec d => ‖E l j‖)
    (hE2 : ∀ j : Fin d, Summable fun l : LatticeVec d => (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
    (hg : ∀ k : LatticeVec d,
      AEStronglyMeasurable (g k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hgfin : weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry g) ≠ ⊤)
    (hsum : ∀ (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)) (j : Fin d),
      Summable fun l : LatticeVec d =>
        E l j * g (k - l) (η - t • latticeToEuclidean l)) :
    sobolevNormQ (q0 - 1) (mixedCoeffUncurry (shearDot t E (dtMul t g)))
      ≤ (1 + |t|) * ∑ j : Fin d, peetreConst q0
          * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry g)
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
              * (l1L2Norm g).toReal) := by
  classical
  have hq0sub : q0 - 1 + 1 = q0 := by ring
  have ht0 : (0 : ℝ) ≤ 1 + |t| := by positivity
  -- the `j`-th single-component scalar shear of the datum
  set S : Fin d → MixedCoeffField d d :=
    fun j => shearDot t (singleField E j) (fun _ => g) with hSdef
  -- the two mode summabilities, at the single-component family
  have hE1' : ∀ j : Fin d,
      Summable fun l : LatticeVec d => ∑ j' : Fin d, ‖singleField E j l j'‖ :=
    fun j => (hE1 j).congr fun l => (sum_norm_singleField E j l).symm
  have hE2' : ∀ j : Fin d, Summable fun l : LatticeVec d =>
      (latticeBracket l ^ q0 * ∑ j' : Fin d, ‖singleField E j l j'‖) ^ 2 :=
    fun j => (hE2 j).congr fun l => by rw [sum_norm_singleField]
  -- fibrewise summability of each single-component family
  have hsumsingle : ∀ j : Fin d, ShearSummable t (singleField E j) (fun _ => g) := by
    intro j k η j'
    by_cases hj : j' = j
    · subst hj
      exact (hsum k η j').congr fun l => by rw [singleField_apply, if_pos rfl]
    · have hz : Summable fun _ : LatticeVec d => (0 : ℂ) := summable_zero
      exact hz.congr fun l => by rw [singleField_apply, if_neg hj, zero_mul]
  -- measurability and finiteness of each single-component scalar shear
  have hmS : ∀ j : Fin d,
      AEStronglyMeasurable (mixedCoeffUncurry (S j)) (coeffMeasure d d) :=
    fun j => aestronglyMeasurable_shearDot_coeffMeasure t (singleField E j)
      (fun _ => g) (fun _ k => hg k) (hsumsingle j)
  have hfS : ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight q0) (mixedCoeffUncurry (S j)) ≠ ⊤ :=
    fun j => weightedCoeffSq_shearDot_ne_top P hq0 (singleField E j) g
      (hE1' j) (hE2' j) hg hgfin
  -- the outer streaming symbol, priced at one Sobolev order
  have hdtdom : ∀ (j : Fin d) (k : LatticeVec d) (η : EuclideanSpace ℝ (Fin d)),
      ‖Nonlinear.dtSymbol t k η j‖ ≤ (1 + |t|) * mixedBracket k η ^ (1 : ℝ) := by
    intro j k η
    rw [Real.rpow_one]
    exact norm_dtSymbol_le t k η j
  have hsym : ∀ j : Fin d,
      weightedCoeffSq (sobolevWeight (q0 - 1)) (mixedCoeffUncurry
          (fun k η => Nonlinear.dtSymbol t k η j * S j k η)) ≠ ⊤
        ∧ sobolevNormQ (q0 - 1) (mixedCoeffUncurry
            (fun k η => Nonlinear.dtSymbol t k η j * S j k η))
          ≤ (1 + |t|) * sobolevNormQ q0 (mixedCoeffUncurry (S j)) := by
    intro j
    have h := sobolevNormQ_symbol_mul_le (q := q0 - 1) (n := 1) ht0
      (fun k η => Nonlinear.dtSymbol t k η j) (hdtdom j) (S j) (by rw [hq0sub]; exact hfS j)
    rwa [hq0sub] at h
  -- the field, rewritten as the `Fin d`-sum with the symbol outside
  have hfield : mixedCoeffUncurry (shearDot t E (dtMul t g))
      = mixedCoeffUncurry (fun k η =>
          ∑ j : Fin d, Nonlinear.dtSymbol t k η j * S j k η) := by
    funext p
    exact shearDot_dtMul_eq_sum_singleField t E g p.1 p.2 fun j => hsum p.1 p.2 j
  -- the landed vector-slot product estimate at each single-component family
  have hprod : ∀ j : Fin d, sobolevNormQ q0 (mixedCoeffUncurry (S j))
      ≤ peetreConst q0
          * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry g)
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
              * (l1L2Norm g).toReal) := by
    intro j
    have h := shearDot_sobolevNormQ_le P hq0 ht (singleField E j) g (hE1' j) (hE2' j) hg hgfin
    have hc1 : (∑' l : LatticeVec d, ∑ j' : Fin d, ‖singleField E j l j'‖)
        = ∑' l : LatticeVec d, ‖E l j‖ :=
      tsum_congr fun l => sum_norm_singleField E j l
    have hc2 : (∑' l : LatticeVec d,
          (latticeBracket l ^ q0 * ∑ j' : Fin d, ‖singleField E j l j'‖) ^ 2)
        = ∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2 :=
      tsum_congr fun l => by rw [sum_norm_singleField]
    rwa [hc1, hc2] at h
  -- assemble
  calc sobolevNormQ (q0 - 1) (mixedCoeffUncurry (shearDot t E (dtMul t g)))
      = sobolevNormQ (q0 - 1) (mixedCoeffUncurry (fun k η =>
          ∑ j : Fin d, Nonlinear.dtSymbol t k η j * S j k η)) := by rw [hfield]
    _ ≤ ∑ j : Fin d, sobolevNormQ (q0 - 1) (mixedCoeffUncurry
          (fun k η => Nonlinear.dtSymbol t k η j * S j k η)) :=
        sobolevNormQ_finsetSum_le (q0 - 1) Finset.univ
          (fun j => fun k η => Nonlinear.dtSymbol t k η j * S j k η)
          (fun j _ => aestronglyMeasurable_symbol_mul
            (measurable_dtSymbol_uncurry t j) (S j) (hmS j))
          (fun j _ => (hsym j).1)
    _ ≤ ∑ j : Fin d, (1 + |t|) * sobolevNormQ q0 (mixedCoeffUncurry (S j)) :=
        Finset.sum_le_sum fun j _ => (hsym j).2
    _ ≤ ∑ j : Fin d, (1 + |t|) * (peetreConst q0
          * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry g)
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
              * (l1L2Norm g).toReal)) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hprod j) ht0
    _ = (1 + |t|) * ∑ j : Fin d, peetreConst q0
          * ((∑' l : LatticeVec d, ‖E l j‖) * sobolevNormQ q0 (mixedCoeffUncurry g)
            + (Real.sqrt 2 * jbr t) ^ q0
              * Real.sqrt (∑' l : LatticeVec d, (latticeBracket l ^ q0 * ‖E l j‖) ^ 2)
              * (l1L2Norm g).toReal) := (Finset.mul_sum _ _ _).symm

end

end Limit

end LandauDamping
