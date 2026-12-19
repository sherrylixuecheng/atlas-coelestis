/-
# `lem:P11-sup` — the weighted fiber sup bound by weighted velocity moments (P11 item 11a)

The one deliverable of this file is `FieldTrace.fiber_sup_le_moment_sum`: at a **single** velocity
frequency `η`, the weighted fiber `Ψ(k,η)·|â_k(η)|` is bounded by an explicit constant times a
**finite** sum of `L²` moment norms `‖Ψ·(v^α a)^_k‖_{L²}`, `|α| ≤ q`.

The route is the four-carrier composition of §Risks 2 of the P11 blueprint, in the order

1. `FieldTrace.sobolev_sup_embedding` reduces the pointwise value to `CoordSobolev.etaSobolevNorm`;
2. `√(∑ …) ≤ ∑ √(…)` opens the Sobolev norm's `β`-sum (`sqrt_sum_le_sum_sqrt`);
3. `CoordSobolev.norm_iteratedCoordDerivX_mul_le` (Leibniz) splits `∂^β(Ψ·â_k)`, with the weight leg
   bounded by item 10's coordinate corollary and the coefficient leg *named* by `hvel`;
4. Chebyshev (`sq_sum_le_card_mul_sum_sq`) plus `√(∑) ≤ ∑√` again turns the `L²` norm of a
   finite sum into a finite sum of `L²` norms.

**Step 4 deliberately avoids Minkowski.** `Base/CountableMinkowskiL2.lean` is `tsum`/`eLpNorm`-shaped
and restating it for a finite sum in the `√(∫(·)²)` spelling costs an `eLpNorm ↔ √(∫(·)²)` bridge and
a `eLpNorm_comp_measurePreserving` transport. Chebyshev costs a `√(card)` factor instead, and that
factor is absorbed into `symbolLeibnizConst`, whose value no consumer reads.

**No `(β,γ) → α = β − γ` reindexing happens either.** The Leibniz sum's binomials are bounded by
`2^q` and each individual term `Ψ·|(v^{β−γ}a)^_k|` is bounded by the *whole* `α`-sum via
`Finset.single_le_sum` (legitimate because `β − γ` is itself of order `≤ q` and every summand is
nonnegative). The number of terms is bounded by `iicCard d q`. This is why the anticipated
combinatorial reindexing lemma was not needed.
-/
import Mathlib
import LandauDamping.Base.GevreySymbol.WeightCoordDeriv
import LandauDamping.Base.CoordSobolev.LeibnizProduct

open MeasureTheory
open CylinderFourier
open CoordSobolev
open Geometry
open MultiIndex
open PeriodicBox
open scoped ContDiff

namespace FieldTrace

variable {d : ℕ}

/-! ## Two elementary devices

Both are general-purpose and are staged for promotion with the rest of this directory
(`_formalization/analysisbase_promotion_ledger.md`); neither is Landau-damping-specific. -/

/-- **Subadditivity of `√` over a `Finset`.** `√(∑ f) ≤ ∑ √f` for nonnegative `f`.

Mathlib carries no `Real.sqrt_add_le` (AnalysisBase's `Analysis/QuadraticClosure.lean` records the
same gap), so the two-term case is not available to induct on either. The direct route is shorter:
`∑ f = ∑ (√f)²  ≤ (∑ √f)²` by `Finset.sum_sq_le_sq_sum_of_nonneg`, then take `√` of both sides. -/
theorem sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  have hsq : ∀ i ∈ s, 0 ≤ Real.sqrt (f i) := fun i _ => Real.sqrt_nonneg _
  have hkey : (∑ i ∈ s, f i) ≤ (∑ i ∈ s, Real.sqrt (f i)) ^ 2 := by
    have h1 : (∑ i ∈ s, f i) = ∑ i ∈ s, Real.sqrt (f i) ^ 2 :=
      Finset.sum_congr rfl fun i hi => (Real.sq_sqrt (hf i hi)).symm
    rw [h1]
    exact Finset.sum_sq_le_sq_sum_of_nonneg hsq
  calc Real.sqrt (∑ i ∈ s, f i)
      ≤ Real.sqrt ((∑ i ∈ s, Real.sqrt (f i)) ^ 2) := Real.sqrt_le_sqrt hkey
    _ = ∑ i ∈ s, Real.sqrt (f i) := Real.sqrt_sq (Finset.sum_nonneg hsq)

/-- A `β`-uniform bound on the number of sub-multi-indices of a multi-index of total order `≤ q`:
every such `β` satisfies `β j ≤ q` componentwise, so `Finset.Iic β ⊆ Finset.Iic (fun _ => q)`.

Kept as a named constant rather than the closed form `∏ (β j + 1)` precisely because the Leibniz
step needs a bound that does **not** depend on `β`. -/
def iicCard (d q : ℕ) : ℕ := (Finset.Iic (fun _ : Fin d => q)).card

theorem iicCard_pos (d q : ℕ) : 0 < iicCard d q :=
  Finset.card_pos.mpr ⟨fun _ => 0, MultiIndex.mem_Iic_pi.mpr fun _ => Nat.zero_le _⟩

theorem card_Iic_le_iicCard {q : ℕ} {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d q) :
    (Finset.Iic β).card ≤ iicCard d q := by
  have hβq : ∀ j, β j ≤ q := fun j =>
    le_trans (Finset.single_le_sum (f := β) (fun i _ => Nat.zero_le _) (Finset.mem_univ j))
      (MultiIndex.mem_multiIndexLeDeg.mp hβ)
  refine Finset.card_le_card fun γ hγ => ?_
  exact MultiIndex.mem_Iic_pi.mpr fun j =>
    le_trans (MultiIndex.mem_Iic_pi.mp hγ j) (hβq j)

/-- The Leibniz binomial product is bounded by `2^q` on multi-indices of total order `≤ q`:
`∏_j C(β_j, γ_j) ≤ ∏_j 2^{β_j} = 2^{∑ β} ≤ 2^q`. -/
theorem prod_choose_le_two_pow {q : ℕ} {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d q)
    (γ : Fin d → ℕ) : (∏ j, (Nat.choose (β j) (γ j) : ℝ)) ≤ 2 ^ q := by
  calc (∏ j, (Nat.choose (β j) (γ j) : ℝ))
      ≤ ∏ j : Fin d, ((2 : ℝ) ^ (β j)) := by
        refine Finset.prod_le_prod₀ (fun j _ => by positivity) (fun j _ => ?_)
        exact_mod_cast Nat.choose_le_two_pow (β j) (γ j)
    _ = (2 : ℝ) ^ (∑ j, β j) := Finset.prod_pow_eq_pow_sum Finset.univ β 2
    _ ≤ (2 : ℝ) ^ q := pow_le_pow_right₀ one_le_two (MultiIndex.mem_multiIndexLeDeg.mp hβ)

/-! ## The constants of `eq:P11-Csup` -/

/-- **The Leibniz constant of `lem:P11-sup`.** Explicit, and a function of `(d, q, μ, p, r)` only —
which is all any consumer of `eq:P11-Csup` uses.

The three groups of factors are, in order: the `β`-sum's cardinality `N` (step 2), the `√N` of
Chebyshev (step 4), and the per-`β` Leibniz bound `iicCard · 2^q · symbolDerivConst q` (step 3). -/
noncomputable def symbolLeibnizConst (d q : ℕ) (mu p r : ℝ) : ℝ :=
  ((multiIndexLeDeg d q).card : ℝ) * Real.sqrt ((multiIndexLeDeg d q).card : ℝ)
    * ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r)

theorem card_multiIndexLeDeg_pos (d q : ℕ) : 0 < (multiIndexLeDeg d q).card :=
  Finset.card_pos.mpr ⟨fun _ => 0, MultiIndex.mem_multiIndexLeDeg.mpr (by simp)⟩

theorem symbolLeibnizConst_pos (d q : ℕ) (mu p r : ℝ) : 0 < symbolLeibnizConst d q mu p r := by
  have hN : (0 : ℝ) < ((multiIndexLeDeg d q).card : ℝ) :=
    Nat.cast_pos.mpr (card_multiIndexLeDeg_pos d q)
  have hI : (0 : ℝ) < (iicCard d q : ℝ) := Nat.cast_pos.mpr (iicCard_pos d q)
  have hS : (0 : ℝ) < symbolDerivConst q mu p r := symbolDerivConst_pos q mu p r
  have hsq : (0 : ℝ) < Real.sqrt ((multiIndexLeDeg d q).card : ℝ) := Real.sqrt_pos.mpr hN
  rw [symbolLeibnizConst]
  positivity

theorem symbolLeibnizConst_nonneg (d q : ℕ) (mu p r : ℝ) : 0 ≤ symbolLeibnizConst d q mu p r :=
  (symbolLeibnizConst_pos d q mu p r).le

/-- **`eq:P11-Csup`**, in the repo's own explicit form: the sup-embedding constant times the
Leibniz constant. -/
noncomputable def Csup (d q : ℕ) (mu p r : ℝ) : ℝ := CqCore d q * symbolLeibnizConst d q mu p r

theorem Csup_pos (d q : ℕ) (hq : d < 2 * q) (mu p r : ℝ) : 0 < Csup d q mu p r :=
  mul_pos (CqCore_pos d q hq) (symbolLeibnizConst_pos d q mu p r)

/-- `symbolLeibnizConst` is nondecreasing in the Gevrey radius `μ`, inherited from
`symbolDerivConst_mono`.

**`hmu : 0 ≤ mu` gained by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`(d q : ℕ) {mu mu' : ℝ} (h : mu ≤ mu') (p : ℝ) {r : ℝ} (hr : 0 ≤ r)` and its docstring claimed the
monotonicity was inherited from `symbolDerivConst_mono` with no sign condition. `psiSup` now
carries `|μ|`, so `symbolDerivConst_mono` needs `0 ≤ μ` (`μ = -5 ≤ 0` is a counterexample without
it) and so does this. Every call site is a Gevrey radius and already has it. -/
theorem symbolLeibnizConst_mono_mu (d q : ℕ) {mu mu' : ℝ} (hmu : 0 ≤ mu) (h : mu ≤ mu') (p : ℝ)
    {r : ℝ} (hr : 0 ≤ r) : symbolLeibnizConst d q mu p r ≤ symbolLeibnizConst d q mu' p r := by
  rw [symbolLeibnizConst, symbolLeibnizConst]
  have hN : (0 : ℝ) ≤ ((multiIndexLeDeg d q).card : ℝ)
      * Real.sqrt ((multiIndexLeDeg d q).card : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ hN
  have hI : (0 : ℝ) ≤ (iicCard d q : ℝ) * 2 ^ q := by positivity
  exact mul_le_mul_of_nonneg_left (symbolDerivConst_mono q hmu h hr le_rfl) hI

/-- **`C_sup` is nondecreasing in the Gevrey radius `μ`, and `lem:P11-profiles` cannot do without
it.** Item 19 must replace the time-dependent `λ(τ)` inside the constant by `λ̄ = λ(0) ≥ λ(τ)`,
which is exactly this monotonicity; the source's own text calls it "the only reason a single
`τ`-independent constant exists". `CqCore` does not depend on `μ` at all, so the whole content is
`symbolDerivConst_mono`.

**`hmu : 0 ≤ mu` gained by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`(d q : ℕ) {mu mu' : ℝ} (h : mu ≤ mu') (p : ℝ) {r : ℝ} (hr : 0 ≤ r)`; the new hypothesis is
inherited from `symbolLeibnizConst_mono_mu`, and its one call site
(`Gevrey/Density/Profiles.lean`, at `μ = λ(τ)`) supplies it from `lam_pos`. -/
theorem Csup_mono_mu (d q : ℕ) {mu mu' : ℝ} (hmu : 0 ≤ mu) (h : mu ≤ mu') (p : ℝ) {r : ℝ}
    (hr : 0 ≤ r) : Csup d q mu p r ≤ Csup d q mu' p r := by
  rw [Csup, Csup]
  exact mul_le_mul_of_nonneg_left (symbolLeibnizConst_mono_mu d q hmu h p hr)
    (Real.sqrt_nonneg _)

/-! ## The naming predicate -/

/-- **`run_acceleration.md` §1.1's naming predicate.** `a α` *is named* as the coefficient family of
`v^α g` through `∂^α_η ĝ_k = i^{|α|}(v^α g)^_k`.

It is **not** a definition of `a α`: for abstract `L²` data the product `v^α·g` need not be in `L²`,
so the family must be carried as a binder together with this equation. -/
def IsVelocityMomentFamily (a : (Fin d → ℕ) → MixedCoeffField d d) : Prop :=
  ∀ (α : Fin d → ℕ) (k : LatticeVec d),
    iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ))
      = fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ)

/-- Smoothness of the **weight** is not a hypothesis, so smoothness of the *product* `Ψ·g` gives
smoothness of the bare coefficient fiber `g`: divide by `Ψ`, which is smooth and **strictly
positive** everywhere (`sobolevGevreyWeight_pos`).

This is why `lem:P11-sup` needs no separate smoothness hypothesis on `a 0` beyond the `S3RegX`
bundle it already carries — the Leibniz rule's `ContDiff` side condition on the coefficient leg is
derivable. -/
theorem contDiff_coeff_of_weightMul {mu p r : ℝ} {N : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (k : LatticeVec d)
    (h : ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * g (xToEuclidean ζ))) :
    ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d => g (xToEuclidean ζ)) := by
  have hΨRinv : ContDiff ℝ ∞
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r mu p k ξ)⁻¹) :=
    ((contDiff_sobolevGevreyWeight mu p r k).of_le le_top).inv
      (fun ξ => ne_of_gt (sobolevGevreyWeight_pos r mu p k ξ))
  have hinvc : ContDiff ℝ (N : WithTop ℕ∞) (fun ζ : X d =>
      (((sobolevGevreyWeight r mu p k (xToEuclidean ζ))⁻¹ : ℝ) : ℂ)) := by
    exact CoordSobolev.contDiff_nat_of_infty
      (CoordSobolev.contDiff_comp_toEuclid (Complex.ofRealCLM.contDiff.comp hΨRinv)) N
  have hfun : (fun ζ : X d => g (xToEuclidean ζ))
      = fun ζ : X d => (((sobolevGevreyWeight r mu p k (xToEuclidean ζ))⁻¹ : ℝ) : ℂ)
          * (((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * g (xToEuclidean ζ)) := by
    funext ζ
    rw [← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (ne_of_gt (sobolevGevreyWeight_pos r mu p k (xToEuclidean ζ))),
      Complex.ofReal_one, one_mul]
  rw [hfun]
  exact hinvc.mul h

/-! ## Step 3 — the pointwise Leibniz bound -/

/-- **Step 3 of `lem:P11-sup`, pointwise.** Every coordinate derivative of order `≤ q` of the
weighted fiber is bounded, at every point, by a `β`-independent constant times the **full** finite
sum of weighted moment fibers:

`‖∂^β(Ψ·â_k)(ζ)‖ ≤ (iicCard d q · 2^q · symbolDerivConst q μ p r) · ∑_{|α| ≤ q} Ψ·|â^{(α)}_k|`.

Three bounds are applied to each Leibniz term: the binomial by `prod_choose_le_two_pow`, the weight
leg by item 10's coordinate corollary followed by `symbolDerivConst_mono_order` (which is what
freezes the per-`γ` order `∑ γ ≤ q` at the single top order `q`), and the coefficient leg by `hvel`
followed by `Finset.single_le_sum`. `‖i^{|α|}‖ = 1`, so the naming factor is free.

**`hmu : 0 ≤ mu` dropped by P14 item 18 (`rem:P14-sign`).** The landed statement opened
`{mu p r : ℝ} (hmu : 0 ≤ mu) (hp1 : p ≤ 1)` and spent `hmu` in exactly two forwarded arguments —
`norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le` and `symbolDerivConst_mono_order` —
neither of which asks for it any more. -/
theorem norm_iteratedCoordDerivX_weightMul_le_on {mu p r : ℝ} (hp1 : p ≤ 1)
    (q : ℕ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ)) =
        fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
    (k : LatticeVec d) (hsm : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d q) (ζ : X d) :
    ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ) * a 0 k (xToEuclidean z)) ζ‖
      ≤ ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r)
          * ∑ α ∈ multiIndexLeDeg d q,
              sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖ := by
  have hΨc : ContDiff ℝ ∞
      (fun ζ : X d => ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ)) := by
    exact CoordSobolev.contDiff_comp_toEuclid
      (Complex.ofRealCLM.contDiff.comp ((contDiff_sobolevGevreyWeight mu p r k).of_le le_top))
  have hΨ0 : (0 : ℝ) ≤ sobolevGevreyWeight r mu p k (xToEuclidean ζ) :=
    sobolevGevreyWeight_nonneg r mu p k (xToEuclidean ζ)
  have hsdc0 : (0 : ℝ) ≤ symbolDerivConst q mu p r := (symbolDerivConst_pos q mu p r).le
  have hSnn : (0 : ℝ) ≤ ∑ α ∈ multiIndexLeDeg d q,
      sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖ :=
    Finset.sum_nonneg fun α _ => mul_nonneg hΨ0 (norm_nonneg _)
  -- every Leibniz term is bounded by the same `γ`-independent quantity
  have hterm : ∀ γ ∈ Finset.Iic β,
      (∏ j, (Nat.choose (β j) (γ j) : ℝ))
          * ‖iteratedCoordDerivX γ
              (fun z : X d => ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)) ζ‖
          * ‖iteratedCoordDerivX (β - γ) (fun z : X d => a 0 k (xToEuclidean z)) ζ‖
        ≤ ((2 : ℝ) ^ q * symbolDerivConst q mu p r)
            * ∑ α ∈ multiIndexLeDeg d q,
                sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖ := by
    intro γ hγ
    have hγβ : ∀ j, γ j ≤ β j := MultiIndex.mem_Iic_pi.mp hγ
    -- the weight leg, at the top order
    have hsum_le : (∑ j, γ j) ≤ q :=
      le_trans (Finset.sum_le_sum fun j _ => hγβ j) (MultiIndex.mem_multiIndexLeDeg.mp hβ)
    have hw : ‖iteratedCoordDerivX γ
          (fun z : X d => ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)) ζ‖
        ≤ symbolDerivConst q mu p r * sobolevGevreyWeight r mu p k (xToEuclidean ζ) := by
      refine le_trans (norm_iteratedCoordDerivX_sobolevGevreyWeight_complex_le hp1 k γ ζ) ?_
      exact mul_le_mul_of_nonneg_right
        (symbolDerivConst_mono_order p r hsum_le) hΨ0
    have hmem : (β - γ) ∈ multiIndexLeDeg d q :=
      MultiIndex.mem_multiIndexLeDeg.mpr
        (le_trans (Finset.sum_le_sum fun j _ => Nat.sub_le (β j) (γ j))
          (MultiIndex.mem_multiIndexLeDeg.mp hβ))
    -- the coefficient leg, named by `hvel`
    have hcoef : ‖iteratedCoordDerivX (β - γ) (fun z : X d => a 0 k (xToEuclidean z)) ζ‖
        = ‖a (β - γ) k (xToEuclidean ζ)‖ := by
      rw [congrFun (hvel (β - γ) hmem k) ζ]
      simp [norm_pow, Complex.norm_I]
    -- the named moment is one summand of the full `α`-sum
    have hsingle : sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a (β - γ) k (xToEuclidean ζ)‖
        ≤ ∑ α ∈ multiIndexLeDeg d q,
            sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖ :=
      Finset.single_le_sum (f := fun α => sobolevGevreyWeight r mu p k (xToEuclidean ζ)
        * ‖a α k (xToEuclidean ζ)‖) (fun α _ => mul_nonneg hΨ0 (norm_nonneg _)) hmem
    have hbin : (∏ j, (Nat.choose (β j) (γ j) : ℝ)) ≤ 2 ^ q := prod_choose_le_two_pow hβ γ
    have hbin0 : (0 : ℝ) ≤ ∏ j, (Nat.choose (β j) (γ j) : ℝ) :=
      Finset.prod_nonneg fun j _ => Nat.cast_nonneg _
    calc (∏ j, (Nat.choose (β j) (γ j) : ℝ))
            * ‖iteratedCoordDerivX γ
                (fun z : X d => ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)) ζ‖
            * ‖iteratedCoordDerivX (β - γ) (fun z : X d => a 0 k (xToEuclidean z)) ζ‖
        ≤ (2 : ℝ) ^ q * (symbolDerivConst q mu p r
              * sobolevGevreyWeight r mu p k (xToEuclidean ζ))
            * ‖a (β - γ) k (xToEuclidean ζ)‖ := by
          rw [hcoef]
          refine mul_le_mul_of_nonneg_right (mul_le_mul hbin hw (norm_nonneg _) ?_)
            (norm_nonneg _)
          positivity
      _ = ((2 : ℝ) ^ q * symbolDerivConst q mu p r)
            * (sobolevGevreyWeight r mu p k (xToEuclidean ζ)
                * ‖a (β - γ) k (xToEuclidean ζ)‖) := by ring
      _ ≤ ((2 : ℝ) ^ q * symbolDerivConst q mu p r)
            * ∑ α ∈ multiIndexLeDeg d q,
                sobolevGevreyWeight r mu p k (xToEuclidean ζ)
                  * ‖a α k (xToEuclidean ζ)‖ :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
  calc ‖iteratedCoordDerivX β (fun z : X d =>
          ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ) * a 0 k (xToEuclidean z)) ζ‖
      ≤ ∑ γ ∈ Finset.Iic β, (∏ j, (Nat.choose (β j) (γ j) : ℝ))
            * ‖iteratedCoordDerivX γ
                (fun z : X d => ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)) ζ‖
            * ‖iteratedCoordDerivX (β - γ) (fun z : X d => a 0 k (xToEuclidean z)) ζ‖ :=
        CoordSobolev.norm_iteratedCoordDerivX_mul_le_of_le β
          (CoordSobolev.contDiff_nat_of_infty hΨc (q + 2)) hsm
          (by rw [mem_multiIndexLeDeg] at hβ; omega) ζ
    _ ≤ ∑ _γ ∈ Finset.Iic β, ((2 : ℝ) ^ q * symbolDerivConst q mu p r)
            * ∑ α ∈ multiIndexLeDeg d q,
                sobolevGevreyWeight r mu p k (xToEuclidean ζ)
                  * ‖a α k (xToEuclidean ζ)‖ := Finset.sum_le_sum hterm
    _ = ((Finset.Iic β).card : ℝ) * (((2 : ℝ) ^ q * symbolDerivConst q mu p r)
            * ∑ α ∈ multiIndexLeDeg d q,
                sobolevGevreyWeight r mu p k (xToEuclidean ζ)
                  * ‖a α k (xToEuclidean ζ)‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((iicCard d q : ℝ)) * (((2 : ℝ) ^ q * symbolDerivConst q mu p r)
            * ∑ α ∈ multiIndexLeDeg d q,
                sobolevGevreyWeight r mu p k (xToEuclidean ζ)
                  * ‖a α k (xToEuclidean ζ)‖) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast card_Iic_le_iicCard hβ
    _ = ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r)
          * ∑ α ∈ multiIndexLeDeg d q,
              sobolevGevreyWeight r mu p k (xToEuclidean ζ)
                * ‖a α k (xToEuclidean ζ)‖ := by ring

theorem norm_iteratedCoordDerivX_weightMul_le {mu p r : ℝ} (hp1 : p ≤ 1)
    (q : ℕ) (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (k : LatticeVec d) (hsm : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d q) (ζ : X d) :
    ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ) * a 0 k (xToEuclidean z)) ζ‖
      ≤ ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r)
          * ∑ α ∈ multiIndexLeDeg d q,
              sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖ :=
  norm_iteratedCoordDerivX_weightMul_le_on hp1 q a (fun α _ k' => hvel α k') k hsm hβ ζ

/-! ## Step 4 — the per-`β` `L²` bound -/

/-- **Step 4 of `lem:P11-sup`.** The `L²` norm of one Sobolev summand, bounded by the finite sum of
weighted moment `L²` norms.

`hL2` is the hypothesis the source statement does not supply and the estimate genuinely needs: see
the module docstring of `fiber_sup_le_moment_sum`.

**`hmu : 0 ≤ mu` is vacuous from P14 item 18 (`rem:P14-sign`) onward and is retained deliberately**
(hence the binder name `_hmu`). Item 18 dropped `0 ≤ μ` from
`norm_iteratedCoordDerivX_weightMul_le`, the only place this lemma spent it. The hypothesis is kept
so that this lemma, `fiber_sup_le_moment_sum` and `MomentSum.tsum_fiber_sup_le` keep their landed
argument lists: `tsum_fiber_sup_le`'s consumers (`Gevrey/Density/InitialNb.lean`,
`Gevrey/Density/Profiles.lean`) are outside P14 item 18's edit scope. Register entry
`DEBT-P14-momentsup-hmu`. -/
theorem sqrt_integral_norm_iteratedCoordDerivX_sq_le_on {mu p r : ℝ} (_hmu : 0 ≤ mu)
    (hp1 : p ≤ 1) (q : ℕ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ)) =
        fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
    (k : LatticeVec d) (hsm : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d q) :
    Real.sqrt (∫ ζ : X d, ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ) * a 0 k (xToEuclidean z)) ζ‖ ^ 2)
      ≤ ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r)
          * (Real.sqrt ((multiIndexLeDeg d q).card : ℝ)
              * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
                  (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)) := by
  have hemb : MeasurableEmbedding (xToEuclidean (n := d)) :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
  set Mc : ℝ := (iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r with hMc
  have hMc0 : (0 : ℝ) ≤ Mc := by
    rw [hMc]
    have : (0 : ℝ) ≤ symbolDerivConst q mu p r := (symbolDerivConst_pos q mu p r).le
    positivity
  -- transport of the `L²` hypothesis to the sup-normed carrier
  have htrans : ∀ α ∈ multiIndexLeDeg d q, Integrable (fun ζ : X d =>
      (sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖) ^ 2) :=
    fun α hα => ((xToEuclidean_measurePreserving d).integrable_comp_emb hemb).mpr (hL2 α hα)
  have hJ : ∀ α : Fin d → ℕ, (∫ ζ : X d,
        (sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖) ^ 2)
      = ∫ ξ : EuclideanSpace ℝ (Fin d), (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2 :=
    fun α => (xToEuclidean_measurePreserving d).integral_comp hemb
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)
  -- the pointwise square bound, through Chebyshev
  have hpt : ∀ ζ : X d, ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ) * a 0 k (xToEuclidean z)) ζ‖ ^ 2
      ≤ Mc ^ 2 * (((multiIndexLeDeg d q).card : ℝ) * ∑ α ∈ multiIndexLeDeg d q,
          (sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖) ^ 2) := by
    intro ζ
    have hC := norm_iteratedCoordDerivX_weightMul_le_on (mu := mu) (r := r)
      hp1 q a hvel k hsm hβ ζ
    have hsq : ‖iteratedCoordDerivX β (fun z : X d =>
          ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)
            * a 0 k (xToEuclidean z)) ζ‖ ^ 2
        ≤ (Mc * ∑ α ∈ multiIndexLeDeg d q,
            sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hC 2
    refine le_trans hsq ?_
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Mc)
    exact sq_sum_le_card_mul_sum_sq (s := multiIndexLeDeg d q)
      (f := fun α => sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖)
  -- integrate
  have hmaj : Integrable (fun ζ : X d => Mc ^ 2 * (((multiIndexLeDeg d q).card : ℝ)
      * ∑ α ∈ multiIndexLeDeg d q,
          (sobolevGevreyWeight r mu p k (xToEuclidean ζ) * ‖a α k (xToEuclidean ζ)‖) ^ 2)) :=
    ((integrable_finsetSum (multiIndexLeDeg d q) htrans).const_mul
      ((multiIndexLeDeg d q).card : ℝ)).const_mul (Mc ^ 2)
  have hint : (∫ ζ : X d, ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)
          * a 0 k (xToEuclidean z)) ζ‖ ^ 2)
      ≤ Mc ^ 2 * (((multiIndexLeDeg d q).card : ℝ) * ∑ α ∈ multiIndexLeDeg d q,
          ∫ ξ : EuclideanSpace ℝ (Fin d), (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2) := by
    refine le_trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ζ => by positivity)
      hmaj (Filter.Eventually.of_forall hpt)) ?_
    rw [integral_const_mul, integral_const_mul,
      integral_finsetSum (multiIndexLeDeg d q) htrans]
    refine le_of_eq ?_
    congr 2
    exact Finset.sum_congr rfl fun α _ => hJ α
  -- take square roots
  have hJ0 : ∀ α ∈ multiIndexLeDeg d q,
      (0 : ℝ) ≤ ∫ ξ : EuclideanSpace ℝ (Fin d), (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2 :=
    fun α _ => integral_nonneg fun ξ => by positivity
  calc Real.sqrt (∫ ζ : X d, ‖iteratedCoordDerivX β (fun z : X d =>
          ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)
            * a 0 k (xToEuclidean z)) ζ‖ ^ 2)
      ≤ Real.sqrt (Mc ^ 2 * (((multiIndexLeDeg d q).card : ℝ) * ∑ α ∈ multiIndexLeDeg d q,
          ∫ ξ : EuclideanSpace ℝ (Fin d), (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)) :=
        Real.sqrt_le_sqrt hint
    _ = Mc * (Real.sqrt ((multiIndexLeDeg d q).card : ℝ)
          * Real.sqrt (∑ α ∈ multiIndexLeDeg d q,
              ∫ ξ : EuclideanSpace ℝ (Fin d),
                (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg Mc), Real.sqrt_sq hMc0,
          Real.sqrt_mul (Nat.cast_nonneg _)]
    _ ≤ Mc * (Real.sqrt ((multiIndexLeDeg d q).card : ℝ)
          * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
              (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) hMc0
        exact sqrt_sum_le_sum_sqrt _ _ hJ0

theorem sqrt_integral_norm_iteratedCoordDerivX_sq_le {mu p r : ℝ} (_hmu : 0 ≤ mu)
    (hp1 : p ≤ 1) (q : ℕ) (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : IsVelocityMomentFamily a) (k : LatticeVec d)
    (hsm : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞) (fun ζ : X d => a 0 k (xToEuclidean ζ)))
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2))
    {β : Fin d → ℕ} (hβ : β ∈ multiIndexLeDeg d q) :
    Real.sqrt (∫ ζ : X d, ‖iteratedCoordDerivX β (fun z : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ) * a 0 k (xToEuclidean z)) ζ‖ ^ 2)
      ≤ ((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r)
          * (Real.sqrt ((multiIndexLeDeg d q).card : ℝ)
              * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
                  (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2)) :=
  sqrt_integral_norm_iteratedCoordDerivX_sq_le_on _hmu hp1 q a
    (fun α _ k' => hvel α k') k hsm hL2 hβ

/-! ## `lem:P11-sup` -/

/-- **`lem:P11-sup` (`eq:P11-sup`) — P11 item 11a.**

At a single velocity frequency `η`, the weighted fiber is bounded by `Csup d q μ p r` times the
finite sum of weighted velocity-moment `L²` norms:

`Ψ(k,η)·|â_k(η)| ≤ C_sup(d,q,μ,p,r) · ∑_{|α| ≤ q} ‖Ψ(k,·)·â^{(α)}_k‖_{L²}`.

**Pointwise in `η`, not an `sSup`** — inherited from `sobolev_sup_embedding`, and what lets item 11b
take the `k`-wise supremum afterwards.

⚠ **`hL2` is an added hypothesis, and the statement is not provable without it.** The right side
spells the moment norms as `√(∫ …)`, and a Bochner integral of a non-integrable nonnegative function
is `0` by convention; so if some weighted moment fiber `Ψ·â^{(α)}_k` fails to be in `L²`, that
summand silently collapses to `0` while the left side does not, and the inequality can fail. This is
the same junk-value trap as §Risks 4 of the P11 blueprint, one layer down: `hreg` forces only the
`α = 0` fiber (and the derivatives of the *product*) into `L²`, never the individual moments. Both
consumers supply it — item 14 from `SmallData.budget`, item 19 from `Ener_eps` — so nothing
downstream weakens.

The blueprint's `hp0 : 0 < p` and `hr : 0 ≤ r` are **not** needed and are omitted: item 10 needs
only `p ≤ 1`.

**`hmu : 0 ≤ mu` is vacuous from P14 item 18 (`rem:P14-sign`) onward and is retained deliberately.**
This sentence previously read "item 10 needs only `0 ≤ μ` and `p ≤ 1`"; item 10 no longer needs
`0 ≤ μ` at all, and `hmu` now only travels down to
`sqrt_integral_norm_iteratedCoordDerivX_sq_le`, where it is inert. It is kept so this lemma and
`MomentSum.tsum_fiber_sup_le` keep their landed argument lists — see
`sqrt_integral_norm_iteratedCoordDerivX_sq_le` and register entry `DEBT-P14-momentsup-hmu`. -/
theorem fiber_sup_le_moment_sum_on (q : ℕ) (hq : d < 2 * q) {mu p r : ℝ}
    (hmu : 0 ≤ mu) (hp1 : p ≤ 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d)
    (hvel : ∀ α ∈ multiIndexLeDeg d q, ∀ k : LatticeVec d,
      iteratedCoordDerivX α (fun ζ : X d => a 0 k (xToEuclidean ζ)) =
        fun ζ : X d => Complex.I ^ (∑ i, α i) * a α k (xToEuclidean ζ))
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)))
    (k : LatticeVec d)
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) => (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2))
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu p k η * ‖a 0 k η‖
      ≤ Csup d q mu p r * ∑ α ∈ multiIndexLeDeg d q,
          Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
            (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2) := by
  have hsm : ContDiff ℝ ((q + 2 : ℕ) : WithTop ℕ∞)
      (fun ζ : X d => a 0 k (xToEuclidean ζ)) :=
    contDiff_coeff_of_weightMul k (hreg k).1
  have hT0 : (0 : ℝ) ≤ ∑ α ∈ multiIndexLeDeg d q,
      Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
        (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2) :=
    Finset.sum_nonneg fun α _ => Real.sqrt_nonneg _
  -- Step 1: the sup-embedding, evaluated at the single point `η`
  have hstep1 : sobolevGevreyWeight r mu p k η * ‖a 0 k η‖
      ≤ CqCore d q * etaSobolevNorm q (fun ζ : X d =>
          ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ)) := by
    have hemb := sobolev_sup_embedding q hq (hreg k) (euclideanToX η)
    rw [xToEuclidean_euclideanToX] at hemb
    refine le_trans (le_of_eq ?_) hemb
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sobolevGevreyWeight_nonneg r mu p k η)]
  -- Step 2: open the Sobolev norm's `β`-sum
  have hstep2 : etaSobolevNorm q (fun ζ : X d =>
        ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ) * a 0 k (xToEuclidean ζ))
      ≤ ∑ β ∈ multiIndexLeDeg d q, Real.sqrt (∫ ζ : X d,
          ‖iteratedCoordDerivX β (fun z : X d =>
            ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)
              * a 0 k (xToEuclidean z)) ζ‖ ^ 2) := by
    rw [etaSobolevNorm_def, etaSobolevNormSq_def]
    exact sqrt_sum_le_sum_sqrt _ _ fun β _ => integral_nonneg fun ζ => by positivity
  -- Steps 3-4: each summand, uniformly in `β`
  have hstep34 : ∑ β ∈ multiIndexLeDeg d q, Real.sqrt (∫ ζ : X d,
        ‖iteratedCoordDerivX β (fun z : X d =>
          ((sobolevGevreyWeight r mu p k (xToEuclidean z) : ℝ) : ℂ)
            * a 0 k (xToEuclidean z)) ζ‖ ^ 2)
      ≤ ((multiIndexLeDeg d q).card : ℝ)
          * (((iicCard d q : ℝ) * 2 ^ q * symbolDerivConst q mu p r)
              * (Real.sqrt ((multiIndexLeDeg d q).card : ℝ)
                  * ∑ α ∈ multiIndexLeDeg d q, Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
                      (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2))) := by
    refine le_trans (Finset.sum_le_sum fun β hβ =>
      sqrt_integral_norm_iteratedCoordDerivX_sq_le_on hmu hp1 q a hvel k hsm hL2 hβ) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  -- assemble
  refine le_trans hstep1 (le_trans (mul_le_mul_of_nonneg_left
    (le_trans hstep2 hstep34) (CqCore_pos d q hq).le) (le_of_eq ?_))
  rw [Csup, symbolLeibnizConst]
  ring

theorem fiber_sup_le_moment_sum (q : ℕ) (hq : d < 2 * q) {mu p r : ℝ}
    (hmu : 0 ≤ mu) (hp1 : p ≤ 1)
    (a : (Fin d → ℕ) → MixedCoeffField d d) (hvel : IsVelocityMomentFamily a)
    (hreg : ∀ k : LatticeVec d, S3RegX q (fun ζ : X d =>
      ((sobolevGevreyWeight r mu p k (xToEuclidean ζ) : ℝ) : ℂ)
        * a 0 k (xToEuclidean ζ)))
    (k : LatticeVec d)
    (hL2 : ∀ α ∈ multiIndexLeDeg d q, Integrable
      (fun ξ : EuclideanSpace ℝ (Fin d) =>
        (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2))
    (η : EuclideanSpace ℝ (Fin d)) :
    sobolevGevreyWeight r mu p k η * ‖a 0 k η‖
      ≤ Csup d q mu p r * ∑ α ∈ multiIndexLeDeg d q,
          Real.sqrt (∫ ξ : EuclideanSpace ℝ (Fin d),
            (sobolevGevreyWeight r mu p k ξ * ‖a α k ξ‖) ^ 2) :=
  fiber_sup_le_moment_sum_on q hq hmu hp1 a (fun α _ k' => hvel α k') hreg k hL2 η

end FieldTrace
