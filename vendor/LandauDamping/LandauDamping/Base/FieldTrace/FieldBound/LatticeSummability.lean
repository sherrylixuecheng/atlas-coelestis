import Mathlib
import AnalysisBase.Geometry.PeriodicBox
import AnalysisBase.HarmonicAnalysis.Cylinder.Multiplier.Bracket

/-!
# Polynomial-Gaussian summability over the punctured lattice -- P00A `L4`/`M004`

The single analytic fact the whole field-bound chain rests on:

    ∑_{0 ≠ k ∈ ℤ^d} (1+|k|)^a |k|^b e^{-cε²|k|²}  <  ∞

for every `a ≥ 0`, every real `b`, and every `ε, c > 0` (**`lem:P00A-poly-gaussian-sum`** /
**`eq:P00A-poly-gaussian-sum`**). Everything downstream -- the field series, its termwise
derivatives, the `W^{N,∞}_x` assembly -- converges because of this lemma and nothing else.

## Route

The core is `summable_exp_neg_mul_sumSq`: the Gaussian `k ↦ e^{-c'∑ⱼkⱼ²}` is summable on `ℤ^d`.
Because the exponent is a *sum* of squares the summand is a *product*, so the statement factors
across `(Fin (d+1) → ℤ) ≃ ℤ × (Fin d → ℤ)` and reduces by induction on `d` to the one-dimensional
`∑_{n∈ℤ} e^{-c'n²} < ∞`, itself a comparison with the geometric series through `n ≤ n²`.

The headline lemma is then pure comparison. Off the origin `|k| ≥ 1`, so the polynomial weight
collapses to a single power, `(1+|k|)^a|k|^b ≤ (1+|k|)^A` with `A = a + |b|`, and `1 + r ≤ e^r`
gives `(1+|k|)^A ≤ e^{A|k|}`. The completed square `(A - cε²|k|)² ≥ 0` then yields

    A|k| - cε²|k|²  ≤  A²/(2cε²) - (cε²/2)|k|²,

so every summand is a fixed multiple of the **half-strength** Gaussian, which is summable by the
core. The exclusion of `k = 0` is what makes `|k|^b` harmless for negative `b`.

## Coverage: this is genuinely absent, and it was checked twice

Per the standing rule, the check was run on the deliverable *and* on its ingredients.

* **Mathlib has no `Summable (fun n : ℤ => Real.exp (-c * n^2))`.** It has the Poisson-summation
  *identity* `Real.tsum_exp_neg_mul_int_sq` and the Jacobi-theta bounds, neither of which yields
  the bare summability statement, and `ZLattice.summable_norm_rpow` is polynomial, not Gaussian.
* **`AnalysisBase` has the polynomial lattice sum, not the Gaussian one.**
  `CylinderFourier.summable_latticeBracket_rpow_neg` is `∑_k ⟨k⟩^{-2q} < ∞` for `d/2 < q`
  (`Multiplier/LatticeSum.lean`), and its bare-norm companion `summable_latticeNorm_rpow` is
  `private` there.

An alternative route was therefore available and was **rejected on purpose**: one can dominate the
Gaussian summand by `⟨k⟩^{-(d+1)}` and cite the base's `p`-series, which would delete the two
Gaussian lemmas below. It costs about as much comparison work, it needs the *private* bare-norm
version or an extra bracket-to-norm step, and it would throw away the two lemmas in this file that
have **no Landau-damping content at all** and are the file's promotion value. Recorded so the
choice is not silently revisited.

## Deviations from the source

* **The two Gaussian lemmas are not `private`.** The source keeps them private; they are the
  promotion candidates here, and a `private` in a dependency has already cost this project one
  verbatim duplicate (ledger entry `E3`). Making them public costs nothing.
* **`√(latticeFreqSq k)` is `latticeNorm k`.** The Stage-4 re-typing again: the source's magnitude
  is `Real.sqrt (latticeFreqSq k)` with `latticeFreqSq k = ∑ⱼkⱼ²`, which is exactly `latticeNorm k`
  (`latticeNorm_sq`). The source needed a `have hrsq : r ^ 2 = latticeFreqSq k` to move between the
  two; here `latticeNorm k ^ 2` *is* the exponent, so that step disappears.
* **The Gaussian exponent is spelled `-(c * ε ^ 2) * latticeNorm k ^ 2`**, matching
  `densityTrace_bound` and `coeffMajorant`. The source alternates between this and
  `-(c * ε ^ 2 * r ^ 2)` and pays for it with a shape-conversion `have` in every consumer. Same
  real number; `ring`-equal.

## Faithfulness of the headline statement

The packet quantifies `a ≥ 0`, `b ∈ ℝ`, `ε > 0` and leaves `c` implicit -- it is the positive
Gaussian rate produced by the density-trace bound earlier in the packet. Lean binds it explicitly
with `0 < c`, which is the only reading under which the statement is true. `< ∞` for a nonnegative
summand is `Summable`.

## Provenance

`PDE/HarmonicAnalysis/FieldTrace/FieldBound.lean` lines 1-186 at TestProject tag
`phase4-reference` (`d806e17`). Statements verbatim modulo the `latticeNorm` re-typing and the
exponent spelling above.
-/

open CylinderFourier
open PeriodicBox
open scoped BigOperators

namespace FieldTrace

/-! ## One-dimensional Gaussian summability over `ℤ` -/

/-- The one-dimensional Gaussian `n ↦ e^{-c'n²}` is summable over `ℤ` for `c' > 0`.

`summable_int_iff_summable_nat_and_neg` splits the lattice into its two halves, each of which is
the natural-number Gaussian; that one is dominated by the geometric series `e^{-c'n}` because
`n ≤ n²`.

**No Landau-damping content** -- see the module docstring on coverage. -/
theorem summable_exp_neg_mul_sq_int {c' : ℝ} (hc' : 0 < c') :
    Summable (fun n : ℤ => Real.exp (-c' * (n : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c' * (n : ℝ) ^ 2)) := by
    have hge : ∀ i : ℕ, (i : ℝ) ≤ (i : ℝ) ^ 2 := by
      intro i
      have hi : i ≤ i ^ 2 := Nat.le_self_pow (by norm_num) i
      calc (i : ℝ) ≤ ((i ^ 2 : ℕ) : ℝ) := by exact_mod_cast hi
        _ = (i : ℝ) ^ 2 := by push_cast; ring
    exact Real.summable_exp_nat_mul_of_ge (by linarith : -c' < 0) hge
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine hnat.congr (fun n => ?_)
    rw [Int.cast_natCast]
  · refine hnat.congr (fun n => ?_)
    congr 1
    push_cast
    ring

/-! ## Multidimensional Gaussian lattice summability -/

/-- The Gaussian `k ↦ e^{-c'∑ⱼkⱼ²}` is summable over `Fin d → ℤ` for `c' > 0`.

Induction on `d`. The base case is a subsingleton type; the step reindexes along
`(Fin (d+1) → ℤ) ≃ ℤ × (Fin d → ℤ)` -- legitimate because the exponent is a sum, hence the
summand a product -- and applies `Summable.mul_of_nonneg` to the one-dimensional Gaussian and the
inductive hypothesis.

**No Landau-damping content**, and absent from both Mathlib and `AnalysisBase`. -/
theorem summable_exp_neg_mul_sumSq {c' : ℝ} (hc' : 0 < c') (d : ℕ) :
    Summable (fun k : Fin d → ℤ => Real.exp (-c' * ∑ j : Fin d, (k j : ℝ) ^ 2)) := by
  induction d with
  | zero =>
    haveI : Subsingleton (Fin 0 → ℤ) := ⟨fun a b => funext fun i => i.elim0⟩
    exact Summable.of_finite
  | succ d ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => ℤ)).summable_iff]
    refine (Summable.mul_of_nonneg (summable_exp_neg_mul_sq_int hc') ih
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)).congr (fun p => ?_)
    simp only [Function.comp_apply, Fin.consEquiv_apply]
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [mul_add, Real.exp_add]

/-- The Gaussian `k ↦ e^{-c'|k|²}` is summable over the full lattice `ℤ^d` for `c' > 0`, with
`|k| = latticeNorm k`. `latticeNorm_sq` identifies `|k|²` with `∑ⱼkⱼ²`, which is
`summable_exp_neg_mul_sumSq`. -/
theorem summable_exp_neg_mul_latticeNormSq {d : ℕ} {c' : ℝ} (hc' : 0 < c') :
    Summable (fun k : LatticeVec d => Real.exp (-c' * latticeNorm k ^ 2)) := by
  refine (summable_exp_neg_mul_sumSq hc' d).congr (fun k => ?_)
  rw [latticeNorm_sq]

/-! ## `L4` -- polynomial-Gaussian lattice summability -/

/-- **`lem:P00A-poly-gaussian-sum` / `eq:P00A-poly-gaussian-sum`, the `L4`/`M004` deliverable.**

    ∑_{0 ≠ k ∈ ℤ^d} (1+|k|)^a |k|^b e^{-cε²|k|²}  <  ∞

for `a ≥ 0`, `b ∈ ℝ`, `ε > 0`, `c > 0`. No constant appears in the statement.

Comparison with the half-strength Gaussian, in three steps: the polynomial collapse
`(1+r)^a r^b ≤ (1+r)^A` with `A = a + |b|` (valid because `r ≥ 1` off the origin), the elementary
`(1+r)^A ≤ e^{Ar}`, and the completed square `Ar ≤ A²/(2cε²) + (cε²/2)r²`. **Excluding `k = 0` is
what makes `|k|^b` harmless for `b < 0`**, and it is the only role the exclusion plays. -/
theorem poly_gaussian_lattice_summable {d : ℕ} {a : ℝ} (ha : 0 ≤ a) (b : ℝ)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    Summable (fun k : {k : LatticeVec d // k ≠ 0} =>
      (1 + latticeNorm k.1) ^ a * latticeNorm k.1 ^ b
        * Real.exp (-(c * ε ^ 2) * latticeNorm k.1 ^ 2)) := by
  set cfull := c * ε ^ 2 with hcfulldef
  have hcfull : 0 < cfull := by rw [hcfulldef]; positivity
  set A := a + |b| with hAdef
  have hA0 : 0 ≤ A := by rw [hAdef]; exact add_nonneg ha (abs_nonneg b)
  -- The half-strength Gaussian over the punctured lattice, scaled by the completed-square constant.
  have hmaster : Summable (fun k : LatticeVec d => Real.exp (-(cfull / 2) * latticeNorm k ^ 2)) :=
    summable_exp_neg_mul_latticeNormSq (by positivity)
  have hGsum : Summable (fun k : {k : LatticeVec d // k ≠ 0} =>
      Real.exp (A ^ 2 / (2 * cfull)) * Real.exp (-(cfull / 2) * latticeNorm k.1 ^ 2)) :=
    (hmaster.comp_injective Subtype.val_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hGsum
  · -- `positivity` cannot see that `latticeNorm` is a norm, so the two `rpow` bases are supplied
    have h0 : (0 : ℝ) ≤ latticeNorm k.1 := latticeNorm_nonneg k.1
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) a) (Real.rpow_nonneg h0 b))
      (Real.exp_pos _).le
  · -- per-mode comparison
    set r := latticeNorm k.1 with hr
    have hr1 : 1 ≤ r := by rw [hr]; exact one_le_latticeNorm k.2
    have hr0 : 0 ≤ r := by linarith
    have hr1r : (0 : ℝ) < 1 + r := by linarith
    have h2cpos : (0 : ℝ) < 2 * cfull := by positivity
    -- Completed square: `Ar ≤ A²/(2cfull) + (cfull/2)r²`.
    have hAMGM : A * r ≤ A ^ 2 / (2 * cfull) + (cfull / 2) * r ^ 2 := by
      rw [← sub_nonneg]
      have heq : A ^ 2 / (2 * cfull) + (cfull / 2) * r ^ 2 - A * r
          = (A - cfull * r) ^ 2 / (2 * cfull) := by
        field_simp
        ring
      rw [heq]
      positivity
    -- Polynomial collapse: `(1+r)^a r^b ≤ (1+r)^A`.
    have hpoly : (1 + r) ^ a * r ^ b ≤ (1 + r) ^ A := by
      have h1 : r ^ b ≤ r ^ |b| := Real.rpow_le_rpow_of_exponent_le hr1 (le_abs_self b)
      have h2 : r ^ |b| ≤ (1 + r) ^ |b| := Real.rpow_le_rpow hr0 (by linarith) (abs_nonneg b)
      calc (1 + r) ^ a * r ^ b
          ≤ (1 + r) ^ a * (1 + r) ^ |b| :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) (Real.rpow_nonneg hr1r.le a)
        _ = (1 + r) ^ A := by rw [hAdef, ← Real.rpow_add hr1r]
    -- `(1+r)^A ≤ e^{Ar}`.
    have hexpb : (1 + r) ^ A ≤ Real.exp (A * r) := by
      have hle : (1 : ℝ) + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
      calc (1 + r) ^ A ≤ (Real.exp r) ^ A := Real.rpow_le_rpow hr1r.le hle hA0
        _ = Real.exp (r * A) := (Real.exp_mul r A).symm
        _ = Real.exp (A * r) := by rw [mul_comm]
    calc (1 + r) ^ a * r ^ b * Real.exp (-cfull * r ^ 2)
        ≤ (1 + r) ^ A * Real.exp (-cfull * r ^ 2) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ ≤ Real.exp (A * r) * Real.exp (-cfull * r ^ 2) :=
          mul_le_mul_of_nonneg_right hexpb (Real.exp_pos _).le
      _ = Real.exp (A * r + -cfull * r ^ 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (A ^ 2 / (2 * cfull)) * Real.exp (-(cfull / 2) * r ^ 2) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hAMGM])

end FieldTrace
