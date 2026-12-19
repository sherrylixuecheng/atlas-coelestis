import Mathlib
import LandauDamping.Base.MixedL2Sum
import LandauDamping.Gevrey.Nonlinear.VelocityExpansion

/-!
# P08 slice 4 — `lem:P08-vSeps-norm` and `lem:P08-H1`: the norms of the velocity mismatch

`eq:P08-vSeps` is an exact identity; this module is where it becomes an estimate. Taking mixed
`ℓ²_k L²_η` norms of the expansion turns it into a multiplier bound per term, and the two labelled
consequences differ **only in which multiplier bound is used**:

* `lem:P08-vSeps-norm` uses `eq:P08-sigma-deriv`'s `ε`-**uniform** bound `|∂^β_η σ_ε| ≤ Σ^{(|β|)}`
  (`abs_euclidCoordDerivFamily_sepsSymbol_le_one`) and pays `Γ_m` of `eq:P08-Gamma`, with **no `ε`
  anywhere**. That `Γ_m` is already *defined* as `max_{|γ| ≤ m} ∑_{β ≤ γ} C(γ,β)Σ^{(|β|)}` is what
  makes the last step a single `Finset.le_fold_max`.
* `lem:P08-H1` carries one extra `⟨k,η⟩` on the left and pays for it with one `ε^{−1}`, using the
  Gaussian form of `eq:P08-sigma-deriv`
  (`abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian`) together with
  `sup_{u ≥ 0} u e^{−u²/2} = μ_1`. **Its constant blows up as `ε ↓ 0`, and that is legitimate**:
  `rem:P08-eps-dep` — `lem:P08-H1` licenses an identity (`v^γ S_ε f` lands in the right space) and
  appears in no constant of `eq:P08-Csharp`.

Both are instances of one lemma, `memLp_summable_and_mixedL2_velocityField_mul_le`, whose
only inputs are a real factor `Θ` on the left and a per-`β` bound on `|Θ·∂^β_η σ_ε|`.

## Both conclusions carry the membership, not just the bound

`lem:P08-H1`'s conclusion in the source is a **membership** — `B v^γ S_ε f_ε(t)` lies in the space —
and the `C·𝖤(t)` estimate is a step in its proof. That distinction is not cosmetic here, because
`mixedL2` is `√(∑' k, (eLpNorm ·).toReal ^ 2)` and returns `0` on **either** of two junk branches: a
fibre outside `L²`, or a non-summable family of fibres. So `mixedL2 X ≤ C·𝖤` is satisfiable with `X`
outside the space entirely, and an inequality-only statement would not deliver what slices 6 and 10
cite `lem:P08-H1` for. Blueprint item 36 states the rule in so many words — *do not state the
inequality alone* — and `memLp_and_fiberL2_weightMul_le` / `summable_and_mixedL2_weightMul_le` in
`Nonlinear/VelocityWeight.lean` already obey it.

Every estimate below therefore concludes a triple: `MemLp` of each fibre, `Summable` of the squared
fibre norms, and the bound. The two finiteness clauses cost nothing — they are two of the three
components `Base/MixedL2Sum.lean`'s `memLp_summable_and_mixedL2_sum_le` already returns, and the
pointwise expansion identifies the left-hand field with the sum they are about.

## Why `M` is a parameter of `lem:P08-vSeps-norm`

`eq:P08-vSeps-norm` is used twice downstream at two different `M`: at `M = 1` in the commutator
assembly (item 65) and at `M = ⟨k,η⟩^{s/2}` in the dissipation term. The two are one statement, so
`M` stays free.

(The blueprint's item 37 attributes the second instance to "item 67". That cross-reference is
wrong as a matter of record: item 67 landed 2026-08-07 as `lem:P08-leibniz` in
`Gevrey/Nonlinear/Decomposition.lean`, carries `deps: []`, and consumes nothing from this module.
The `M = ⟨k,η⟩^{s/2}` instance therefore belongs to a later item of §8.5, none of which is in the
tree.)

## The finiteness is also a hypothesis, on the input family

The same two junk branches make the triangle inequality over the `β`-sum false without finiteness of
the *summands*, so the `MemLp`/`Summable` data for the family `β ↦ W·v^β f` is hypothesized.
Together these are `ass:P08-R`(Rb)'s finiteness and nothing more. Finiteness in, finiteness out —
which is what lets several of these compose.

## `ψ` is universally quantified, and `hSeps` is now dischargeable

`hSeps` is `def:P08-Seps` read on one fiber. The statements below are *more* general than the
source, which has a determined `S_ε h`, and they quantify over `ψ`.

⚠️ **Updated 2026-08-07.** This section used to say `hSeps` is "not dischargeable from anything in
this repository", giving as reasons that `FieldTrace.Seps` is coefficient-side only, that there is
no physical-space `S_ε` and that there is no velocity-side inverse transform. The last two were not
needed: `Nonlinear.srcFourier_fiberCoeff_of_srcRealizes` (`Gevrey/Nonlinear/SepsWitness.lean`)
discharges `hSeps` from the `L²` element the bounded-multiplier theorem produces at the dilated
symbol, using only `σ_ε ≤ 1`. Two hypotheses remain between that and an instance at `f_ε`:
`Integrable (fiberCoeff h k)` and `Integrable (fiberCoeff Ψ k)`, the second not provable from the
construction. So the consumer obligation is now *instantiation*, not construction. Same note on
`Nonlinear/VelocityExpansion.lean`.

## Source

`IntakeTex/P08_energy_nonlinear_commutator_pedantic.tex`: `lem:P08-vSeps-norm`
(`eq:P08-vSeps-norm`), `lem:P08-H1`, `rem:P08-eps-dep`.
-/

namespace LandauDamping.Nonlinear

open CylinderFourier CoordSobolev FieldTrace MeasureTheory MultiIndex Hermite GaussianSymbol
open scoped ContDiff ENNReal

variable {d : ℕ}

/-! ## The weighted velocity-moment family -/

/-- **The weighted coefficient field `W · \widehat{v^β h}`**, one member of the family that
`eq:P08-Efunctional` and `eq:P08-Dfunctional` sum over: at `W = B` it is `B v^β f_ε` and at
`W = ⟨∇⟩^{s/2}B` it is the `𝖣₁` family.

Spelled through `weightMul` so that `def:P08-mult`'s multiplier bound applies to it verbatim, and
through `srcFourierVelocityMul` so that `eq:P08-vSeps` applies fibrewise. -/
noncomputable def weightedVelocityField
    (W : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ) (β : Fin d → ℕ)
    (φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) :
    (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
  weightMul W (fun k η => srcFourierVelocityMul β (φ k) η)

theorem weightedVelocityField_apply
    (W : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ) (β : Fin d → ℕ)
    (φ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ) (k : Fin d → ℤ)
    (η : EuclideanSpace ℝ (Fin d)) :
    weightedVelocityField W β φ k η
      = ((W k η : ℝ) : ℂ) * srcFourierVelocityMul β (φ k) η :=
  rfl

/-! ## The `β`-th term of the expansion, as a multiplier applied to a member of the family -/

/-- The symbol of the `β`-th term of `eq:P08-vSeps` after the left-hand weight has been split as
`Θ·W`: the combinatorial factor, the extra left factor `Θ`, and the symbol derivative,

    C(γ,β) · Θ(k,η) · ∂^β_η σ_ε(k,η).

Real-valued, because that is the side `eq:P08-sigma-deriv` bounds. `Θ = 1` gives
`lem:P08-vSeps-norm`, `Θ = ⟨k,η⟩` gives `lem:P08-H1`. -/
noncomputable def vSepsTermSymbol (ε : ℝ)
    (Θ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ) (γ β : Fin d → ℕ) :
    (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ :=
  fun k η => (multiChoose γ β : ℝ)
    * (Θ k η
      * euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η)

/-- A bound on `|Θ·∂^βσ_ε|` becomes a bound on the whole term symbol, with the combinatorial
factor multiplied through. -/
theorem abs_vSepsTermSymbol_le (ε : ℝ)
    (Θ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ) (γ β : Fin d → ℕ) {K : ℝ}
    (hK : ∀ (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      |Θ k η
        * euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ K)
    (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    |vSepsTermSymbol ε Θ γ β k η| ≤ (multiChoose γ β : ℝ) * K := by
  rw [vSepsTermSymbol, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (multiChoose γ β : ℝ))]
  exact mul_le_mul_of_nonneg_left (hK k η) (by positivity)

theorem aestronglyMeasurable_vSepsTermSymbol (ε : ℝ)
    {Θ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΘ : ∀ k, AEStronglyMeasurable (Θ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (γ β : Fin d → ℕ) (k : Fin d → ℤ) :
    AEStronglyMeasurable (vSepsTermSymbol ε Θ γ β k)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hc : Continuous (euclidCoordDerivFamily
      (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β) :=
    (contDiff_euclidCoordDerivFamily β (contDiff_sepsSymbol (n := d) ε k)).continuous
  exact aestronglyMeasurable_const.mul ((hΘ k).mul hc.aestronglyMeasurable)

/-! ## The shared estimate -/

/-- **The mixed-norm estimate `eq:P08-vSeps` becomes, once a multiplier bound is supplied**, with
the *membership* of the left-hand field in the mixed `L²` space in **conclusion** position beside
the bound:

    Θ·W·v^γ S_ε f ∈ ℓ²_k L²_η   and
    ‖Θ·W·v^γ S_ε f‖ ≤ (∑_{β ≤ γ} C(γ,β)·K_β) · ∑_{|β| ≤ m} ‖W·v^β f‖,

for any real left factor `Θ` and any per-`β` bound `|Θ·∂^β_η σ_ε| ≤ K_β`. Both labelled
consequences below are instances; nothing about `σ_ε` beyond the supplied bound is used here.

⚠️ **The two finiteness clauses are the load-bearing half, not decoration.** `mixedL2` is
`√(∑' k, (eLpNorm ·).toReal ^ 2)`, so it returns `0` on *both* of its junk branches — a fibre
outside `L²` and a non-summable family of fibres. An inequality `mixedL2 X ≤ C·𝖤` is therefore
satisfiable with `X` outside the space entirely, which is exactly what `lem:P08-H1` exists to rule
out. Blueprint item 36 states the rule in so many words ("do not state the inequality alone"), and
`memLp_and_fiberL2_weightMul_le` / `summable_and_mixedL2_weightMul_le` in
`Nonlinear/VelocityWeight.lean` already follow it. The clauses cost nothing here: they are two of
the three components `memLp_summable_and_mixedL2_sum_le` returns, and `hexpand` identifies the
left-hand field with the sum they are about.

`φ` and `ψ` are the mode-`k` fibers of `f_ε` and of `S_ε f_ε`, and `hSeps` is `def:P08-Seps` on
each fiber; see `Nonlinear/VelocityExpansion.lean` for why `eq:P08-vSeps` is said fibrewise, why
that costs nothing here (`fiberL2` depends only on `F k`), and for the note that `ψ` is universally
quantified because nothing in the repository constructs it from `f_ε`. -/
theorem memLp_summable_and_mixedL2_velocityField_mul_le
    {m : ℕ} (ε : ℝ) (γ : Fin d → ℕ) (hγ : (∑ j, γ j) ≤ m)
    (Θ W : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ) (K : (Fin d → ℕ) → ℝ)
    (hK : ∀ (β : Fin d → ℕ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      |Θ k η
        * euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ K β)
    (hΘm : ∀ k, AEStronglyMeasurable (Θ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (φ ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (φ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖ψ k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (ψ k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (φ k) ζ)
    (hmem : ∀ β ∈ multiIndexLeDeg d m, ∀ k,
      MemLp (weightedVelocityField W β φ k) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ β ∈ multiIndexLeDeg d m,
      Summable fun k => fiberL2 (weightedVelocityField W β φ) k ^ 2) :
    (∀ k, MemLp (weightedVelocityField (fun k η => Θ k η * W k η) γ ψ k) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k =>
          fiberL2 (weightedVelocityField (fun k η => Θ k η * W k η) γ ψ) k ^ 2)
      ∧ mixedL2 (weightedVelocityField (fun k η => Θ k η * W k η) γ ψ)
          ≤ (∑ β ∈ Finset.Iic γ, (multiChoose γ β : ℝ) * K β)
            * sumMixedL2 m (fun β => weightedVelocityField W β φ) := by
  classical
  set S : ℝ := sumMixedL2 m (fun β => weightedVelocityField W β φ) with hSdef
  have hK0 : ∀ β : Fin d → ℕ, 0 ≤ K β := fun β => le_trans (abs_nonneg _) (hK β 0 0)
  -- Every `γ - β` is a legitimate member of the summed family.
  have hmemdeg : ∀ β : Fin d → ℕ, (γ - β) ∈ multiIndexLeDeg d m := by
    intro β
    refine mem_multiIndexLeDeg.mpr (le_trans ?_ hγ)
    exact Finset.sum_le_sum fun j _ => Nat.sub_le _ _
  have hSle : ∀ β : Fin d → ℕ, mixedL2 (weightedVelocityField W (γ - β) φ) ≤ S := by
    intro β
    rw [hSdef, sumMixedL2]
    exact Finset.single_le_sum
      (f := fun δ => mixedL2 (weightedVelocityField W δ φ))
      (fun δ _ => mixedL2_nonneg _) (hmemdeg β)
  have hS0 : 0 ≤ S := by
    rw [hSdef]
    exact sumMixedL2_nonneg m _
  -- The `β`-th term of the expansion, weighted.
  set G : (Fin d → ℕ) → (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ :=
    fun β k η => Complex.I ^ (∑ j, β j)
      * weightMul (vSepsTermSymbol ε Θ γ β) (weightedVelocityField W (γ - β) φ) k η with hGdef
  -- Step 1: `def:P08-mult`'s multiplier bound on each term, with its finiteness.
  have hmult : ∀ β : Fin d → ℕ,
      (∀ k, MemLp (weightMul (vSepsTermSymbol ε Θ γ β)
          (weightedVelocityField W (γ - β) φ) k) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k => fiberL2 (weightMul (vSepsTermSymbol ε Θ γ β)
          (weightedVelocityField W (γ - β) φ)) k ^ 2)
      ∧ mixedL2 (weightMul (vSepsTermSymbol ε Θ γ β) (weightedVelocityField W (γ - β) φ))
          ≤ ((multiChoose γ β : ℝ) * K β)
            * mixedL2 (weightedVelocityField W (γ - β) φ) := by
    intro β
    have hfib : ∀ k, MemLp (weightMul (vSepsTermSymbol ε Θ γ β)
        (weightedVelocityField W (γ - β) φ) k) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      intro k
      exact (memLp_and_fiberL2_weightMul_le (vSepsTermSymbol ε Θ γ β)
        (abs_vSepsTermSymbol_le ε Θ γ β (hK β))
        (aestronglyMeasurable_vSepsTermSymbol ε hΘm γ β)
        (weightedVelocityField W (γ - β) φ) k (hmem (γ - β) (hmemdeg β) k)).1
    obtain ⟨hsum, hle⟩ := summable_and_mixedL2_weightMul_le (vSepsTermSymbol ε Θ γ β)
      (abs_vSepsTermSymbol_le ε Θ γ β (hK β))
      (aestronglyMeasurable_vSepsTermSymbol ε hΘm γ β)
      (weightedVelocityField W (γ - β) φ) (hmem (γ - β) (hmemdeg β))
      (hsumf (γ - β) (hmemdeg β))
    exact ⟨hfib, hsum, hle⟩
  -- Step 2: the unimodular constant `i^{|β|}` changes neither membership nor norm.
  have hInorm : ∀ n : ℕ, ‖(Complex.I : ℂ) ^ n‖ = 1 := by
    intro n
    rw [norm_pow, Complex.norm_I, one_pow]
  have hGmem : ∀ β ∈ Finset.Iic γ, ∀ k,
      MemLp (G β k) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro β _ k
    exact ((hmult β).1 k).const_mul _
  have hGsum : ∀ β ∈ Finset.Iic γ, Summable fun k => fiberL2 (G β) k ^ 2 := by
    intro β _
    have hpt : ∀ k : Fin d → ℤ, fiberL2 (G β) k ^ 2
        = fiberL2 (weightMul (vSepsTermSymbol ε Θ γ β)
            (weightedVelocityField W (γ - β) φ)) k ^ 2 := by
      intro k
      rw [hGdef, fiberL2_const_mul, hInorm, one_mul]
    exact Summable.congr (hmult β).2.1 fun k => (hpt k).symm
  have hGnorm : ∀ β : Fin d → ℕ, mixedL2 (G β)
      ≤ ((multiChoose γ β : ℝ) * K β) * S := by
    intro β
    have hc : mixedL2 (G β)
        = mixedL2 (weightMul (vSepsTermSymbol ε Θ γ β)
            (weightedVelocityField W (γ - β) φ)) := by
      rw [hGdef, mixedL2_const_mul, hInorm, one_mul]
    have hnn : (0 : ℝ) ≤ (multiChoose γ β : ℝ) * K β := by
      have := hK0 β
      positivity
    calc mixedL2 (G β)
        = mixedL2 (weightMul (vSepsTermSymbol ε Θ γ β)
            (weightedVelocityField W (γ - β) φ)) := hc
      _ ≤ ((multiChoose γ β : ℝ) * K β)
            * mixedL2 (weightedVelocityField W (γ - β) φ) := (hmult β).2.2
      _ ≤ ((multiChoose γ β : ℝ) * K β) * S :=
            mul_le_mul_of_nonneg_left (hSle β) hnn
  -- Step 3: `eq:P08-vSeps`, weighted, as a pointwise identity of coefficient fields.
  have hexpand : weightedVelocityField (fun k η => Θ k η * W k η) γ ψ
      = fun k η => ∑ β ∈ Finset.Iic γ, G β k η := by
    funext k η
    rw [weightedVelocityField_apply,
      srcFourierVelocityMul_sepsSymbol_expand ε k γ
        (fun p hp => hφ k p (le_trans hp hγ)) (hφm k)
        (fun p hp => hψ k p (le_trans hp hγ)) (hψm k) (hSeps k) η,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hGdef]
    simp only [weightMul_apply, weightedVelocityField_apply, vSepsTermSymbol,
      Complex.ofReal_mul]
    push_cast
    ring
  -- Step 4: triangle inequality over the finite `β`-sum. The same call supplies the two
  -- finiteness clauses, which `hexpand` transports to the left-hand field.
  obtain ⟨hmemsum, hsumsum, htri⟩ :=
    memLp_summable_and_mixedL2_sum_le (Finset.Iic γ) G hGmem hGsum
  have hsumbound : (∑ β ∈ Finset.Iic γ, mixedL2 (G β))
      ≤ ∑ β ∈ Finset.Iic γ, ((multiChoose γ β : ℝ) * K β) * S :=
    Finset.sum_le_sum fun β _ => hGnorm β
  refine ⟨fun k => ?_, ?_, ?_⟩
  · rw [congrFun hexpand k]
    exact hmemsum k
  · rw [hexpand]
    exact hsumsum
  · calc mixedL2 (weightedVelocityField (fun k η => Θ k η * W k η) γ ψ)
        = mixedL2 (fun k η => ∑ β ∈ Finset.Iic γ, G β k η) := by rw [hexpand]
      _ ≤ ∑ β ∈ Finset.Iic γ, mixedL2 (G β) := htri
      _ ≤ ∑ β ∈ Finset.Iic γ, ((multiChoose γ β : ℝ) * K β) * S := hsumbound
      _ = (∑ β ∈ Finset.Iic γ, (multiChoose γ β : ℝ) * K β) * S := by
          rw [Finset.sum_mul]

/-! ## `eq:P08-Gamma` is already the shape the bookkeeping needs -/

/-- **`Γ_m` dominates each of its own brackets.** For `|γ| ≤ m`,
`∑_{β ≤ γ} C(γ,β)Σ^{(|β|)} ≤ Γ_m`, which is one `Finset.le_fold_max` because `eq:P08-Gamma`
*defines* `Γ_m` as the maximum of exactly these sums. -/
theorem sum_multiChoose_mul_SigmaConst_le_GammaConst {m : ℕ} (γ : Fin d → ℕ)
    (hγ : (∑ j, γ j) ≤ m) :
    (∑ β ∈ Finset.Iic γ, (multiChoose γ β : ℝ) * SigmaConst d (∑ j, β j))
      ≤ GammaConst d m :=
  (Finset.le_fold_max _).mpr (Or.inr ⟨γ, mem_multiIndexLeDeg.mpr hγ, le_rfl⟩)

/-! ## `eq:P08-vSeps-norm` -/

/-- **`lem:P08-vSeps-norm` / `eq:P08-vSeps-norm`.** For `|γ| ≤ m`,

    M·B·v^γ S_ε f ∈ ℓ²_k L²_η   and
    ‖M·B·v^γ S_ε f‖_{ℓ²_k L²_η} ≤ Γ_m ∑_{|β| ≤ m} ‖M·B·v^β f‖_{ℓ²_k L²_η},

with `B = sobolevGevreyWeight (σ+1) lam s` and `Γ_m` the constant of `eq:P08-Gamma`. **No `ε` on
the right**: the whole point of `eq:P08-sigma-deriv` is that `Σ^{(n)}` does not see `ε`, and
`Γ_m`'s signature `(d m : ℕ)` is the mechanical certificate.

The two finiteness clauses come free from the same `memLp_summable_and_mixedL2_sum_le` call that
gives the triangle inequality, and they are in conclusion position for blueprint item 36's stated
reason: `mixedL2` returns `0` on either junk branch, so the inequality alone would be satisfiable
with the field outside the space. See `memLp_summable_and_mixedL2_velocityField_mul_le`.

**Regime.** Every `d`, every `m`, every `ε > 0` (needed only by `eq:P08-sigma-deriv`), every `γ`
with `|γ| ≤ m`, every real `M`, `σ`, `lam`, `s`. The velocity moments are required at every order
`p ≤ m`, and the `MemLp`/`Summable` data for the family `β ↦ M·B·v^β f` is `ass:P08-R`(Rb)'s
finiteness; without it `mixedL2` reads `0` through one of its junk branches and the inequality is
false.

**`0 ≤ M` is deliberately absent.** The blueprint lists it, and the proof does not use it: `M`
enters only inside the field being multiplied, never as the multiplier whose modulus is bounded, so
the statement holds for every real `M`. Nothing downstream is weakened — both instances used
(`M = 1`, `M = ⟨k,η⟩^{s/2}`) are nonnegative anyway. -/
theorem memLp_summable_and_mixedL2_velocityField_sepsSymbol_le
    {m : ℕ} {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ) (hγ : (∑ j, γ j) ≤ m)
    (M : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ) (σ lam s : ℝ)
    (φ ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ)
    (hφ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ k v‖))
    (hφm : ∀ k, AEStronglyMeasurable (φ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hψ : ∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
      Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖ψ k v‖))
    (hψm : ∀ k, AEStronglyMeasurable (ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hSeps : ∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
      Background.srcFourier (ψ k) ζ
        = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (φ k) ζ)
    (hmem : ∀ β ∈ multiIndexLeDeg d m, ∀ k,
      MemLp (weightedVelocityField
          (fun k η => M k η * sobolevGevreyWeight (σ + 1) lam s k η) β φ k) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hsumf : ∀ β ∈ multiIndexLeDeg d m, Summable fun k =>
      fiberL2 (weightedVelocityField
        (fun k η => M k η * sobolevGevreyWeight (σ + 1) lam s k η) β φ) k ^ 2) :
    (∀ k, MemLp (weightedVelocityField
        (fun k η => M k η * sobolevGevreyWeight (σ + 1) lam s k η) γ ψ k) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))))
      ∧ (Summable fun k => fiberL2 (weightedVelocityField
          (fun k η => M k η * sobolevGevreyWeight (σ + 1) lam s k η) γ ψ) k ^ 2)
      ∧ mixedL2 (weightedVelocityField
          (fun k η => M k η * sobolevGevreyWeight (σ + 1) lam s k η) γ ψ)
        ≤ GammaConst d m * sumMixedL2 m (fun β => weightedVelocityField
            (fun k η => M k η * sobolevGevreyWeight (σ + 1) lam s k η) β φ) := by
  classical
  set W : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun k η => M k η * sobolevGevreyWeight (σ + 1) lam s k η with hWdef
  have hone : (fun (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) => (1 : ℝ) * W k η) = W := by
    funext k η
    rw [one_mul]
  have hK : ∀ (β : Fin d → ℕ) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)),
      |(1 : ℝ)
        * euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ SigmaConst d (∑ j, β j) := by
    intro β k η
    rw [one_mul]
    exact abs_euclidCoordDerivFamily_sepsSymbol_le_one β hε k η
  have hbase := memLp_summable_and_mixedL2_velocityField_mul_le (m := m) ε γ hγ
    (fun _ _ => (1 : ℝ)) W (fun β => SigmaConst d (∑ j, β j)) hK
    (fun k => aestronglyMeasurable_const) φ ψ hφ hφm hψ hψm hSeps hmem hsumf
  rw [hone] at hbase
  obtain ⟨hmemL, hsumL, hleL⟩ := hbase
  refine ⟨hmemL, hsumL, hleL.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (sum_multiChoose_mul_SigmaConst_le_GammaConst γ hγ)
    (sumMixedL2_nonneg m _)

/-! ## `lem:P08-H1` -/

/-- The per-`β` constant of `lem:P08-H1`: `κ_β ε^{|β|} μ_1 / ε`.

Written as `ε^{|β|}/ε` rather than `ε^{|β|−1}` on purpose — truncated `ℕ` subtraction would read
`ε^0 = 1` at `|β| = 0`, which is a *different and false* constant. **It blows up as `ε ↓ 0`
whenever `|β| = 0`**, which is exactly `rem:P08-eps-dep`'s statement and is legitimate: the bracket
`⟨k,η⟩` on the left of `lem:P08-H1` is unbounded and `σ_ε` itself does not decay in `(k,η)` at
fixed `ε`, so no `ε`-uniform bound of this shape can exist. `lem:P08-H1` is used to license an
identity, and appears in no constant of `eq:P08-Csharp`. -/
noncomputable def H1Const (ε : ℝ) (β : Fin d → ℕ) : ℝ :=
  hermiteSupConst β * ε ^ (∑ j, β j) * muConst 1 / ε

theorem H1Const_nonneg {ε : ℝ} (hε : 0 < ε) (β : Fin d → ℕ) : 0 ≤ H1Const ε β := by
  have hκ : (0 : ℝ) ≤ hermiteSupConst β := hermiteSupConst_nonneg β
  have hμ : (0 : ℝ) ≤ muConst 1 := by
    have h := pow_mul_gaussian_le_muConst 1 (le_refl (0 : ℝ))
    simpa using h
  rw [H1Const]
  positivity

/-- **The bracket-weighted multiplier bound of `lem:P08-H1`**:

    ⟨k,η⟩ · |∂^β_η σ_ε(k,η)| ≤ κ_β ε^{|β|} μ_1 / ε ,

`ε`-uniformly in `(k,η)` but **not** in `ε`. The Gaussian form of `eq:P08-sigma-deriv`
(`abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian`) supplies `κ_β ε^{|β|}e^{−ε²⟨k,η⟩²/2}`, and
the extra bracket is absorbed by rescaling to `u = ε⟨k,η⟩` and applying
`μ_1 = sup_{u ≥ 0} u e^{−u²/2}` — which costs exactly the one factor of `ε^{−1}`. -/
theorem abs_mixedBracket_mul_euclidCoordDerivFamily_sepsSymbol_le (β : Fin d → ℕ) {ε : ℝ}
    (hε : 0 < ε) (k : Fin d → ℤ) (η : EuclideanSpace ℝ (Fin d)) :
    |mixedBracket k η
      * euclidCoordDerivFamily (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ H1Const ε β := by
  set n : ℕ := ∑ j, β j with hn
  set R : ℝ := mixedBracket k η with hR
  have hR1 : 1 ≤ R := one_le_mixedBracket k η
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hκ : (0 : ℝ) ≤ hermiteSupConst β := hermiteSupConst_nonneg β
  have hu : (0 : ℝ) ≤ ε * R := by positivity
  have hmu : (ε * R) ^ 1 * Real.exp (-(ε * R) ^ 2 / 2) ≤ muConst 1 :=
    pow_mul_gaussian_le_muConst 1 hu
  have hgauss : |euclidCoordDerivFamily
      (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      ≤ hermiteSupConst β * ε ^ n * Real.exp (-(ε ^ 2) * R ^ 2 / 2) :=
    abs_euclidCoordDerivFamily_sepsSymbol_le_gaussian β hε k η
  have hexp : Real.exp (-(ε ^ 2) * R ^ 2 / 2) = Real.exp (-(ε * R) ^ 2 / 2) := by
    congr 1
    ring
  have habs : |R * euclidCoordDerivFamily
      (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      = R * |euclidCoordDerivFamily
        (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η| := by
    rw [abs_mul, abs_of_pos hR0]
  have hrescale : R * (hermiteSupConst β * ε ^ n * Real.exp (-(ε * R) ^ 2 / 2))
      = (hermiteSupConst β * ε ^ n / ε) * ((ε * R) ^ 1 * Real.exp (-(ε * R) ^ 2 / 2)) := by
    field_simp
  have hfac : (0 : ℝ) ≤ hermiteSupConst β * ε ^ n / ε := by positivity
  calc |R * euclidCoordDerivFamily
        (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η|
      = R * |euclidCoordDerivFamily
          (fun ζ : EuclideanSpace ℝ (Fin d) => sepsSymbol ε k ζ) β η| := habs
    _ ≤ R * (hermiteSupConst β * ε ^ n * Real.exp (-(ε ^ 2) * R ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left hgauss hR0.le
    _ = (hermiteSupConst β * ε ^ n / ε) * ((ε * R) ^ 1 * Real.exp (-(ε * R) ^ 2 / 2)) := by
        rw [hexp]; exact hrescale
    _ ≤ (hermiteSupConst β * ε ^ n / ε) * muConst 1 :=
        mul_le_mul_of_nonneg_left hmu hfac
    _ = H1Const ε β := by
        rw [H1Const]
        ring

/-- **`lem:P08-H1`.** The source's conclusion is a **membership** — `B w_γ = B v^γ S_ε f_ε(t)` lies
in the space — and the `C·𝖤(t)` bound is a step in its proof. Both are stated:

    ⟨k,η⟩·B·v^γ S_ε f ∈ ℓ²_k L²_η   and   ‖⟨k,η⟩·B·v^γ S_ε f‖ ≤ C · 𝖤(t),

`𝖤(t) = ∑_{|β| ≤ m} ‖B v^β f‖`, `B = sobolevGevreyWeight (σ+1) lam s`. The constant is bound
**outside** `φ`, `ψ`, `k` and `η`, and depends only on `(d, m, γ, ε)`.

⚠️ **The membership is the point, and the inequality alone would not be it.** `mixedL2` is
`√(∑' k, (eLpNorm ·).toReal ^ 2)` and returns `0` on either of two junk branches — a fibre outside
`L²`, or a non-summable family of fibres — so `mixedL2 X ≤ C·𝖤` is satisfiable with `X` outside the
space entirely. Since slices 6 and 10 cite `lem:P08-H1` precisely for the membership, the two
finiteness clauses are the load-bearing half of the conclusion, not decoration. Blueprint item 36
states the rule ("do not state the inequality alone") and this is its fifth site.

⚠️ **`C` depends on `ε` and blows up as `ε ↓ 0`** — `H1Const ε β = κ_β ε^{|β|}μ_1/ε` carries a
factor `ε^{−1}`. That is **not** an `ε`-uniformity failure of `thm:P08-main`: `rem:P08-eps-dep`
records that `lem:P08-H1` exists only to license an identity — that the bracket-weighted field is in
the space at all, at fixed `ε` — and it appears in **no** constant of `eq:P08-Csharp`, both of whose
constants come from `eq:P08-sigma-deriv`'s `ε`-free `Σ^{(n)}` through `Γ_m`. No `ε`-uniform bound of
this shape can exist, because `⟨k,η⟩` is unbounded while `σ_ε` does not decay in `(k,η)` at fixed
`ε`. -/
theorem exists_memLp_summable_and_mixedL2_bracket_velocityField_le
    {m : ℕ} {ε : ℝ} (hε : 0 < ε) (γ : Fin d → ℕ) (hγ : (∑ j, γ j) ≤ m) (σ lam s : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ ψ : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) → ℂ,
        (∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
          Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖φ k v‖)) →
        (∀ k, AEStronglyMeasurable (φ k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) →
        (∀ (k : Fin d → ℤ) (p : ℕ), p ≤ m →
          Integrable (fun v : EuclideanSpace ℝ (Fin d) => ‖v‖ ^ p * ‖ψ k v‖)) →
        (∀ k, AEStronglyMeasurable (ψ k) (volume : Measure (EuclideanSpace ℝ (Fin d)))) →
        (∀ (k : Fin d → ℤ) (ζ : EuclideanSpace ℝ (Fin d)),
          Background.srcFourier (ψ k) ζ
            = ((sepsSymbol ε k ζ : ℝ) : ℂ) * Background.srcFourier (φ k) ζ) →
        (∀ β ∈ multiIndexLeDeg d m, ∀ k,
          MemLp (weightedVelocityField (sobolevGevreyWeight (σ + 1) lam s) β φ k) 2
            (volume : Measure (EuclideanSpace ℝ (Fin d)))) →
        (∀ β ∈ multiIndexLeDeg d m, Summable fun k =>
          fiberL2 (weightedVelocityField (sobolevGevreyWeight (σ + 1) lam s) β φ) k ^ 2) →
        (∀ k, MemLp (weightedVelocityField
            (fun k η => mixedBracket k η * sobolevGevreyWeight (σ + 1) lam s k η) γ ψ k) 2
            (volume : Measure (EuclideanSpace ℝ (Fin d))))
          ∧ (Summable fun k => fiberL2 (weightedVelocityField
              (fun k η => mixedBracket k η * sobolevGevreyWeight (σ + 1) lam s k η) γ ψ) k ^ 2)
          ∧ mixedL2 (weightedVelocityField
              (fun k η => mixedBracket k η * sobolevGevreyWeight (σ + 1) lam s k η) γ ψ)
            ≤ C * sumMixedL2 m
                (fun β => weightedVelocityField (sobolevGevreyWeight (σ + 1) lam s) β φ) := by
  classical
  refine ⟨∑ β ∈ Finset.Iic γ, (multiChoose γ β : ℝ) * H1Const ε β, ?_, ?_⟩
  · refine Finset.sum_nonneg fun β _ => ?_
    have := H1Const_nonneg (d := d) hε β
    positivity
  · intro φ ψ hφ hφm hψ hψm hSeps hmem hsumf
    exact memLp_summable_and_mixedL2_velocityField_mul_le (m := m) ε γ hγ
      (fun k η => mixedBracket k η) (sobolevGevreyWeight (σ + 1) lam s)
      (fun β => H1Const ε β)
      (fun β k η => abs_mixedBracket_mul_euclidCoordDerivFamily_sepsSymbol_le β hε k η)
      (fun k => (continuous_mixedBracket k).aestronglyMeasurable)
      φ ψ hφ hφm hψ hψm hSeps hmem hsumf

end LandauDamping.Nonlinear
