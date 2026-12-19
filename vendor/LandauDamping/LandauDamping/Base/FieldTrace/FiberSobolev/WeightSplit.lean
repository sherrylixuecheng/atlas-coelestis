import Mathlib
import LandauDamping.Base.MultiIndex
import LandauDamping.Base.FieldTrace.FiberSobolev.BracketWeight

/-!
# The Japanese-bracket aggregate and the Cauchy-Schwarz `L¹` control -- P00A `M007.c`/`M007.d`

The middle two steps of the S3 sup-embedding, both on `E := EuclideanSpace ℝ (Fin d)`:

* **`M007.c`** the pointwise weight aggregate

      (1 + ‖ξ‖²)^q  ≤  C_{d,q} · ∑_{|α|≤q} (2π)^{2|α|} (ξ^α)²,     C_{d,q} := (d+1)^q,

  integrated against `‖𝓖‖²` to give `∫ (1+‖ξ‖²)^q ‖𝓖‖² ≤ C_{d,q} ∑_{|α|≤q} ∫ ‖∂^α g‖²`.
* **`M007.d`** the Cauchy-Schwarz weight split, giving `𝓖 := 𝓕 g ∈ L¹` and

      ∫ ‖𝓖‖  ≤  √Mq · √(C_{d,q} · ∑_{|α|≤q} ∫ ‖∂^α g‖²).

Together these convert "the derivatives are `L²`" into "the transform is `L¹`", which is what
`M007.e`'s Fourier inversion needs.

## The shape of the argument

**`M007.c` is pure algebra plus one domination.** With `t := ‖ξ‖² = ∑ⱼ ξⱼ²`, the power-mean
(Jensen) bound `pow_sum_le_card_mul_sum_pow` gives
`(1 + ∑ⱼ ξⱼ²)^q ≤ (d+1)^{q-1}(1 + ∑ⱼ ξⱼ^{2q})`, and both `1` and each `ξⱼ^{2q}` are *single
nonnegative summands* of `∑_{|α|≤q} (ξ^α)²` -- the `α = 0` and `α = q·eⱼ` terms. The
`(2π)^{2|α|} ≥ 1` factors only enlarge the right-hand side, which is why the constant is clean.
The integral step is `integral_mono_of_nonneg` against `(d+1)^q ∑_α ‖𝓕(∂^α g)‖²`, then `M007.b`
converts each `∫‖𝓕(∂^α g)‖²` back to `∫‖∂^α g‖²`.

**`M007.d` is the half-weight split.** Write `‖𝓖 ξ‖ = (1+‖ξ‖²)^{-q/2} · (1+‖ξ‖²)^{q/2}‖𝓖 ξ‖` and
apply Hölder at `p = q = 2`. Both factors are genuinely `L²`: the first by `M007.a`'s
`bracketHalfWeight_memLp`, **which is where `d < 2q` enters**; the second because its squared
`L²` norm is the `M007.c` integrand. The product of two `L²` functions is `L¹`, which is
`integrable_fourier`.

`d < 2q` appears here for the first time in the chain and it is not cosmetic: it is exactly the
condition making `∫ (1+‖ξ‖²)^{-q}` finite, i.e. `q > d/2`, the Sobolev threshold.

## A deviation from the blueprint's seam table

The Stage-5 blueprint put `M007.c`-`M007.g` in a **single** 674-line module,
`FiberSobolev/SupEmbedding.lean`. That was measured on source lines; with this project's
docstring density it would land near 1,000 and trip the 800-line soft cap. **Split in two on the
`M007.d`/`M007.e` boundary** -- this module is `M007.c`+`M007.d`, and `SupEmbedding.lean` is
`M007.e`+`M007.f`+`M007.g`. The cut is still contiguous on the source's own milestone
boundaries, so the blueprint's bisection property is preserved.

## Provenance

Migrated from `PDE/HarmonicAnalysis/FieldTrace/FiberSobolev.lean` lines 690-1071 (milestones
`M007.c`, `M007.d`) at TestProject tag `phase4-reference` (`d806e17`). Statements and proofs
verbatim; `multiIndexLeDeg` is `MultiIndex.multiIndexLeDeg` from Stage 4 and the two `show`
steps became `change` per this project's linter.
-/

open MeasureTheory
open MultiIndex
open FourierTransform Complex
open scoped BigOperators ENNReal NNReal FourierTransform RealInnerProductSpace Real
open scoped ContDiff

namespace FieldTrace

variable {d : ℕ}

/-! ## `M007.c` -- the Japanese-bracket aggregate -/

/-- The explicit Japanese-bracket aggregation constant `C_{d,q} := (d+1)^q`, kept named and
opaque-positive. Its value is never read; only `bracketAggConst_pos` is. -/
noncomputable def bracketAggConst (d q : ℕ) : ℝ := (d + 1 : ℝ) ^ q

theorem bracketAggConst_pos (d q : ℕ) : 0 < bracketAggConst d q := by
  unfold bracketAggConst; positivity

/-- **The combinatorial core** (power-mean / multinomial): for nonnegative `y`,

    (1 + ∑ⱼ yⱼ)^q  ≤  (d+1)^q · ∑_{|α|≤q} ∏ⱼ yⱼ^{α j}.

The two facts doing the work are that `1` is the `α = 0` summand and `y_k^q` is the `α = q·e_k`
summand, so both sides of the power-mean bound are dominated by the monomial sum. -/
theorem one_add_sum_pow_le_sum_monomials (q : ℕ) {y : Fin d → ℝ} (hy : ∀ j, 0 ≤ y j) :
    (1 + ∑ j, y j) ^ q
      ≤ (d + 1 : ℝ) ^ q * ∑ α ∈ multiIndexLeDeg d q, ∏ j, y j ^ α j := by
  have hterm_nonneg : ∀ α ∈ multiIndexLeDeg d q, (0 : ℝ) ≤ ∏ j, y j ^ α j :=
    fun α _ => Finset.prod_nonneg (fun j _ => pow_nonneg (hy j) _)
  have h0mem : (0 : Fin d → ℕ) ∈ multiIndexLeDeg d q := mem_multiIndexLeDeg.mpr (by simp)
  have hone_le : (1 : ℝ) ≤ ∑ α ∈ multiIndexLeDeg d q, ∏ j, y j ^ α j := by
    simpa using Finset.single_le_sum hterm_nonneg h0mem
  have hyq_le : ∀ k : Fin d, y k ^ q ≤ ∑ α ∈ multiIndexLeDeg d q, ∏ j, y j ^ α j := by
    intro k
    have hkmem : Function.update (0 : Fin d → ℕ) k q ∈ multiIndexLeDeg d q := by
      refine mem_multiIndexLeDeg.mpr ?_
      have hsum : ∑ i, (Function.update (0 : Fin d → ℕ) k q) i = q := by
        rw [Fintype.sum_eq_single k (fun i hik => by simp [Function.update_of_ne hik]),
            Function.update_self]
      exact hsum.le
    have hsingle := Finset.single_le_sum hterm_nonneg hkmem
    have hprod : (∏ j, y j ^ (Function.update (0 : Fin d → ℕ) k q) j) = y k ^ q := by
      rw [Fintype.prod_eq_single k (fun i hik => by simp [Function.update_of_ne hik]),
          Function.update_self]
    rwa [hprod] at hsingle
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using hone_le
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    have hznn : ∀ i ∈ (Finset.univ : Finset (Fin (d + 1))),
        0 ≤ (@Fin.cons d (fun _ => ℝ) (1 : ℝ) y) i := by
      intro i _
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hy j
    have hpm := pow_sum_le_card_mul_sum_pow hznn n
    have hsumz : ∑ i, (@Fin.cons d (fun _ => ℝ) (1 : ℝ) y) i = 1 + ∑ j, y j := by
      rw [Fin.sum_univ_succ]; simp
    have hsumzpow :
        ∑ i, ((@Fin.cons d (fun _ => ℝ) (1 : ℝ) y) i) ^ (n + 1)
          = 1 + ∑ j, (y j) ^ (n + 1) := by
      rw [Fin.sum_univ_succ]; simp
    rw [hsumz, hsumzpow, Finset.card_univ, Fintype.card_fin] at hpm
    have hbound : 1 + ∑ j, (y j) ^ (n + 1)
        ≤ ((d : ℝ) + 1) * ∑ α ∈ multiIndexLeDeg d (n + 1), ∏ j, y j ^ α j := by
      have h2 : ∑ j : Fin d, (y j) ^ (n + 1)
          ≤ ∑ _j : Fin d, ∑ α ∈ multiIndexLeDeg d (n + 1), ∏ j, y j ^ α j :=
        Finset.sum_le_sum (fun j _ => hyq_le j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      calc 1 + ∑ j, (y j) ^ (n + 1)
          ≤ (∑ α ∈ multiIndexLeDeg d (n + 1), ∏ j, y j ^ α j)
              + (d : ℝ) * ∑ α ∈ multiIndexLeDeg d (n + 1), ∏ j, y j ^ α j :=
            add_le_add hone_le h2
        _ = ((d : ℝ) + 1) * ∑ α ∈ multiIndexLeDeg d (n + 1), ∏ j, y j ^ α j := by ring
    calc (1 + ∑ j, y j) ^ (n + 1)
        ≤ ((d + 1 : ℕ) : ℝ) ^ n * (1 + ∑ j, (y j) ^ (n + 1)) := hpm
      _ ≤ ((d + 1 : ℕ) : ℝ) ^ n
            * (((d : ℝ) + 1) * ∑ α ∈ multiIndexLeDeg d (n + 1), ∏ j, y j ^ α j) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = (d + 1 : ℝ) ^ (n + 1) * ∑ α ∈ multiIndexLeDeg d (n + 1), ∏ j, y j ^ α j := by
          push_cast; ring

/-- **`M007.c`, pointwise.** `(1 + ‖ξ‖²)^q ≤ (d+1)^q ∑_{|α|≤q} (2π)^{2|α|} (ξ^α)²`.

The `(2π)^{2|α|}` factors are `≥ 1` (using `π > 3`), so inserting them only enlarges the right
side -- which is what makes the constant independent of `q`'s interaction with `2π`. -/
theorem one_add_normSq_pow_le (q : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖ξ‖ ^ 2) ^ q
      ≤ (d + 1 : ℝ) ^ q
        * ∑ α ∈ multiIndexLeDeg d q,
            (2 * π) ^ (2 * ∑ i, α i) * (∏ j, (ξ j : ℝ) ^ α j) ^ 2 := by
  have hnorm_sq : ‖ξ‖ ^ 2 = ∑ j, (ξ j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    exact Finset.sum_congr rfl (fun i _ => by rw [Real.norm_eq_abs, sq_abs])
  rw [hnorm_sq]
  calc (1 + ∑ j, (ξ j) ^ 2) ^ q
      ≤ (d + 1 : ℝ) ^ q * ∑ α ∈ multiIndexLeDeg d q, ∏ j, ((ξ j) ^ 2) ^ α j :=
        one_add_sum_pow_le_sum_monomials q (fun j => sq_nonneg (ξ j))
    _ ≤ (d + 1 : ℝ) ^ q
          * ∑ α ∈ multiIndexLeDeg d q,
              (2 * π) ^ (2 * ∑ i, α i) * (∏ j, (ξ j : ℝ) ^ α j) ^ 2 := by
        gcongr with α hα
        have hpm : (∏ j, ((ξ j) ^ 2) ^ α j) = (∏ j, (ξ j) ^ α j) ^ 2 := by
          rw [← Finset.prod_pow]
          exact Finset.prod_congr rfl
            (fun j _ => by rw [← pow_mul, ← pow_mul, Nat.mul_comm])
        rw [hpm]
        exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith [Real.pi_gt_three]))

/-- The Fourier transform of an `L¹ ∩ L²` function has integrable squared norm: `𝓕 f ∈ L²` by
the `L¹ ∩ L²` Plancherel coincidence. -/
theorem integrable_normSq_fourier (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (hint : Integrable f) (hL2 : MemLp f 2) :
    Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) := by
  have hae := FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hint hL2
  have hmem : MemLp (𝓕 f) 2 := MemLp.ae_eq hae (Lp.memLp (𝓕 (hL2.toLp f)))
  exact hmem.integrable_norm_pow (by simp)

/-- **The `M007.c` deliverable.** Integrating the pointwise aggregate against `‖𝓖‖²` and
converting each monomial integral back to a derivative integral by `M007.b`:

    ∫ (1+‖ξ‖²)^q ‖𝓖 ξ‖²  ≤  C_{d,q} ∑_{|α|≤q} ∫ ‖∂^α g‖².

The `EuclideanSpace` analogue of `C_{d,q} · etaSobolevNormSq`. -/
theorem weighted_integral_normSq_le (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : S3RegE q g) :
    ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2
      ≤ bracketAggConst d q
        * ∑ α ∈ multiIndexLeDeg d q, ∫ ξ, ‖iteratedCoordDerivE α g ξ‖ ^ 2 := by
  rw [show bracketAggConst d q = (d + 1 : ℝ) ^ q from rfl]
  have hid : ∀ α ∈ multiIndexLeDeg d q, ∀ ξ,
      ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2
        = (2 * π) ^ (2 * ∑ i, α i) * (∏ j, (ξ j : ℝ) ^ α j) ^ 2 * ‖𝓕 g ξ‖ ^ 2 := by
    intro α hα' ξ
    have hα := mem_multiIndexLeDeg.mp hα'
    rw [fourier_iteratedCoordDerivE q hg α hα ξ, norm_mul, mul_pow,
      norm_prod_multiplier_sq α ξ]
  have hint_term : ∀ α ∈ multiIndexLeDeg d q,
      Integrable (fun ξ => ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2) := by
    intro α hα'
    have hα := mem_multiIndexLeDeg.mp hα'
    exact integrable_normSq_fourier _ (hg.2.1 α hα) (hg.2.2 α hα)
  have hdom_int : Integrable
      (fun ξ => (d + 1 : ℝ) ^ q
        * ∑ α ∈ multiIndexLeDeg d q, ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2) :=
    (integrable_finsetSum _ hint_term).const_mul _
  have hle : ∀ ξ, (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2
      ≤ (d + 1 : ℝ) ^ q
        * ∑ α ∈ multiIndexLeDeg d q, ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2 := by
    intro ξ
    calc (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2
        ≤ ((d + 1 : ℝ) ^ q
            * ∑ α ∈ multiIndexLeDeg d q,
                (2 * π) ^ (2 * ∑ i, α i) * (∏ j, (ξ j : ℝ) ^ α j) ^ 2) * ‖𝓕 g ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (one_add_normSq_pow_le q ξ) (sq_nonneg _)
      _ = (d + 1 : ℝ) ^ q
            * ∑ α ∈ multiIndexLeDeg d q, ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2 := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun α hα' => ?_)
          rw [hid α hα' ξ]
  have hnn : 0 ≤ᵐ[volume] fun ξ => (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2 :=
    Filter.Eventually.of_forall (fun ξ => by positivity)
  have hcompute : ∫ ξ, (d + 1 : ℝ) ^ q
        * ∑ α ∈ multiIndexLeDeg d q, ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2
      = (d + 1 : ℝ) ^ q
        * ∑ α ∈ multiIndexLeDeg d q, ∫ ξ, ‖iteratedCoordDerivE α g ξ‖ ^ 2 := by
    rw [integral_const_mul, integral_finsetSum _ hint_term]
    congr 1
    refine Finset.sum_congr rfl (fun α hα' => ?_)
    have hα := mem_multiIndexLeDeg.mp hα'
    rw [← integral_normSq_eq_fourier (hg.2.1 α hα) (hg.2.2 α hα)]
  calc ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2
      ≤ ∫ ξ, (d + 1 : ℝ) ^ q
          * ∑ α ∈ multiIndexLeDeg d q, ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2 :=
        integral_mono_of_nonneg hnn hdom_int (Filter.Eventually.of_forall hle)
    _ = (d + 1 : ℝ) ^ q
          * ∑ α ∈ multiIndexLeDeg d q, ∫ ξ, ‖iteratedCoordDerivE α g ξ‖ ^ 2 := hcompute

/-! ## `M007.d` -- `L¹` control of `𝓖 := 𝓕 g` by the Cauchy-Schwarz weight split -/

theorem bracketHalfWeight_nonneg (d q : ℕ) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ bracketHalfWeight d q ξ :=
  Real.rpow_nonneg (by positivity) _

/-- `𝓕 g ∈ L²` for `g` in the S3 bundle. Only the `α = 0` clause is used: it says `g` itself is
`L¹ ∩ L²`, and then the `L¹ ∩ L²` coincidence puts `𝓕 g` in `L²`. -/
theorem memLp_fourier (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : S3RegE q g) :
    MemLp (𝓕 g) 2 := by
  have hg_int : Integrable g := by
    have h := hg.2.1 (fun _ => 0) (by simp)
    rwa [iteratedCoordDerivE_zero] at h
  have hg_L2 : MemLp g 2 := by
    have h := hg.2.2 (fun _ => 0) (by simp)
    rwa [iteratedCoordDerivE_zero] at h
  have hae := FourierPlancherelL1L2.lpFourier_coeFn_ae_eq_fourierIntegral hg_int hg_L2
  exact MemLp.ae_eq hae (Lp.memLp (𝓕 (hg_L2.toLp g)))

/-- The weighted squared transform `(1+‖ξ‖²)^q ‖𝓖 ξ‖²` is integrable, by domination against the
`M007.c` bound. **Note this is the `M007.c` domination re-run, not a corollary of
`weighted_integral_normSq_le`**: that gives a bound on the integral, whereas here integrability
itself is wanted, and the two need the same estimate at different stages. -/
theorem integrable_weighted_normSq_fourier (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : S3RegE q g) :
    Integrable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2) := by
  have hint_term : ∀ α ∈ multiIndexLeDeg d q,
      Integrable (fun ξ => ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2) := by
    intro α hα'
    have hα := mem_multiIndexLeDeg.mp hα'
    exact integrable_normSq_fourier _ (hg.2.1 α hα) (hg.2.2 α hα)
  have hdom_int : Integrable (fun ξ => (d + 1 : ℝ) ^ q
      * ∑ α ∈ multiIndexLeDeg d q, ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2) :=
    (integrable_finsetSum _ hint_term).const_mul _
  have hid : ∀ α ∈ multiIndexLeDeg d q, ∀ ξ,
      ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2
        = (2 * π) ^ (2 * ∑ i, α i) * (∏ j, (ξ j : ℝ) ^ α j) ^ 2 * ‖𝓕 g ξ‖ ^ 2 := by
    intro α hα' ξ
    have hα := mem_multiIndexLeDeg.mp hα'
    rw [fourier_iteratedCoordDerivE q hg α hα ξ, norm_mul, mul_pow,
      norm_prod_multiplier_sq α ξ]
  have hle : ∀ ξ, (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2
      ≤ (d + 1 : ℝ) ^ q
        * ∑ α ∈ multiIndexLeDeg d q, ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2 := by
    intro ξ
    calc (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2
        ≤ ((d + 1 : ℝ) ^ q
            * ∑ α ∈ multiIndexLeDeg d q,
                (2 * π) ^ (2 * ∑ i, α i) * (∏ j, (ξ j : ℝ) ^ α j) ^ 2) * ‖𝓕 g ξ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (one_add_normSq_pow_le q ξ) (sq_nonneg _)
      _ = (d + 1 : ℝ) ^ q
            * ∑ α ∈ multiIndexLeDeg d q, ‖𝓕 (iteratedCoordDerivE α g) ξ‖ ^ 2 := by
          rw [mul_assoc, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl (fun α hα' => ?_)
          rw [hid α hα' ξ]
  have hmeas : AEStronglyMeasurable (fun ξ => (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) => (1 + ‖ξ‖ ^ 2) ^ q) :=
      (continuous_const.add (continuous_norm.pow 2)).pow q
    exact hcont.aestronglyMeasurable.mul ((memLp_fourier q hg).aestronglyMeasurable.norm.pow 2)
  refine hdom_int.mono' hmeas (Filter.Eventually.of_forall (fun ξ => ?_))
  rw [Real.norm_of_nonneg (by positivity)]
  exact hle ξ

/-- The weighted transform `(1+‖ξ‖²)^{q/2} ‖𝓖 ξ‖` -- the `L²` **second** factor of the
Cauchy-Schwarz split. -/
noncomputable def weightedFourier (d q : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ ((q : ℝ) / 2) * ‖𝓕 g ξ‖

theorem weightedFourier_nonneg (d q : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : 0 ≤ weightedFourier d q g ξ :=
  mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _)

/-- **The split telescopes**: `(1+‖ξ‖²)^{-q/2} · weightedFourier = ‖𝓖 ξ‖`. The exponents cancel,
which is the whole content of "weight split". -/
theorem bracketHalfWeight_mul_weightedFourier (d q : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    bracketHalfWeight d q ξ * weightedFourier d q g ξ = ‖𝓕 g ξ‖ := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [bracketHalfWeight, weightedFourier, ← mul_assoc, ← Real.rpow_add hpos,
      show -(q : ℝ) / 2 + (q : ℝ) / 2 = 0 by ring, Real.rpow_zero, one_mul]

/-- The square of `weightedFourier` is the `M007.c` integrand. This is what routes the second
Cauchy-Schwarz factor to the `M007.c` bound. -/
theorem weightedFourier_sq (d q : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    weightedFourier d q g ξ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2 := by
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [weightedFourier, mul_pow]
  congr 1
  rw [pow_two, ← Real.rpow_add hpos, show (q : ℝ) / 2 + (q : ℝ) / 2 = (q : ℝ) by ring,
      Real.rpow_natCast]

theorem memLp_weightedFourier (q : ℕ) {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : S3RegE q g) :
    MemLp (weightedFourier d q g) 2 := by
  have hcont : Continuous
      (fun ξ : EuclideanSpace ℝ (Fin d) => (1 + ‖ξ‖ ^ 2) ^ ((q : ℝ) / 2)) := by
    apply Continuous.rpow_const
    · exact continuous_const.add (continuous_norm.pow 2)
    · intro x; exact Or.inl (by positivity)
  have hmeas : AEStronglyMeasurable (weightedFourier d q g)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    unfold weightedFourier
    exact hcont.aestronglyMeasurable.mul ((memLp_fourier q hg).aestronglyMeasurable.norm)
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine (integrable_weighted_normSq_fourier q hg).congr
    (Filter.Eventually.of_forall (fun ξ => ?_))
  change (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2 = ‖weightedFourier d q g ξ‖ ^ 2
  rw [Real.norm_eq_abs, sq_abs, weightedFourier_sq]

/-- **`M007.d` (integrability).** `𝓖 := 𝓕 g ∈ L¹`, as the pointwise product of two `L²`
functions (Hölder `L² · L² → L¹`).

**`d < 2q` enters here**, through `bracketHalfWeight_memLp`: it is exactly what makes the
half-weight square-integrable, i.e. `q > d/2`. -/
theorem integrable_fourier (q : ℕ) (hq : d < 2 * q) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : S3RegE q g) : Integrable (𝓕 g) := by
  have hmem := memLp_fourier q hg
  rw [← integrable_norm_iff hmem.aestronglyMeasurable]
  have hprod : Integrable (bracketHalfWeight d q * weightedFourier d q g) :=
    MemLp.integrable_mul (bracketHalfWeight_memLp d q hq) (memLp_weightedFourier q hg)
  refine hprod.congr (Filter.Eventually.of_forall (fun ξ => ?_))
  rw [Pi.mul_apply, bracketHalfWeight_mul_weightedFourier]

/-- **The `M007.d` deliverable.** Cauchy-Schwarz `L¹` control of `𝓖 := 𝓕 g`:

    ∫ ‖𝓖‖  ≤  √Mq · √(C_{d,q} · ∑_{|α|≤q} ∫ ‖∂^α g‖²).

Hölder at `p = q = 2` on the split; the first factor's square is `Mq` (`M007.a`), the second
factor's square is bounded by `M007.c`. -/
theorem fourier_L1_bound (q : ℕ) (hq : d < 2 * q) {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : S3RegE q g) :
    ∫ ξ, ‖𝓕 g ξ‖
      ≤ Real.sqrt (Mq d q)
        * Real.sqrt (bracketAggConst d q
            * ∑ α ∈ multiIndexLeDeg d q, ∫ ξ, ‖iteratedCoordDerivE α g ξ‖ ^ 2) := by
  have h2 : (ENNReal.ofReal 2 : ℝ≥0∞) = 2 := by norm_num
  have hf2 : MemLp (bracketHalfWeight d q) (ENNReal.ofReal 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [h2]; exact bracketHalfWeight_memLp d q hq
  have hg2 : MemLp (weightedFourier d q g) (ENNReal.ofReal 2)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    rw [h2]; exact memLp_weightedFourier q hg
  have hCS := integral_mul_norm_le_Lp_mul_Lq
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    Real.HolderConjugate.two_two hf2 hg2
  simp only [Real.rpow_two] at hCS
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  have hLHS : ∫ ξ, ‖bracketHalfWeight d q ξ‖ * ‖weightedFourier d q g ξ‖
      = ∫ ξ, ‖𝓕 g ξ‖ := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    change ‖bracketHalfWeight d q ξ‖ * ‖weightedFourier d q g ξ‖ = ‖𝓕 g ξ‖
    rw [Real.norm_of_nonneg (bracketHalfWeight_nonneg d q ξ),
        Real.norm_of_nonneg (weightedFourier_nonneg d q g ξ),
        bracketHalfWeight_mul_weightedFourier]
  have hwf_int : ∫ ξ, ‖weightedFourier d q g ξ‖ ^ 2
      = ∫ ξ, (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2 := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    change ‖weightedFourier d q g ξ‖ ^ 2 = (1 + ‖ξ‖ ^ 2) ^ q * ‖𝓕 g ξ‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, weightedFourier_sq]
  calc ∫ ξ, ‖𝓕 g ξ‖
      = ∫ ξ, ‖bracketHalfWeight d q ξ‖ * ‖weightedFourier d q g ξ‖ := hLHS.symm
    _ ≤ Real.sqrt (∫ ξ, ‖bracketHalfWeight d q ξ‖ ^ 2)
          * Real.sqrt (∫ ξ, ‖weightedFourier d q g ξ‖ ^ 2) := hCS
    _ = Real.sqrt (Mq d q) * Real.sqrt (∫ ξ, ‖weightedFourier d q g ξ‖ ^ 2) := by
          rw [← Mq_eq_integral_normSq]
    _ ≤ Real.sqrt (Mq d q)
          * Real.sqrt (bracketAggConst d q
              * ∑ α ∈ multiIndexLeDeg d q, ∫ ξ, ‖iteratedCoordDerivE α g ξ‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
          refine Real.sqrt_le_sqrt ?_
          rw [hwf_int]
          exact weighted_integral_normSq_le q hg

end FieldTrace
