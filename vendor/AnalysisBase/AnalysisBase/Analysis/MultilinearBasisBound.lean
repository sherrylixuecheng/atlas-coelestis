import Mathlib

/-!
# A continuous multilinear map on a Euclidean space is controlled by its basis-tuple values

`f : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) G` is determined by
its values on the `dⁿ` tuples of standard basis vectors, at the cost of one factor `d` per
argument slot:

    ‖f‖ ≤ dⁿ · (a bound on every value `f (basis tuple)`) .

**Mathlib does not have this.** `Mathlib/Analysis/Normed/Module/Multilinear/Basic.lean` has
`ContinuousMultilinearMap.opNorm_le_bound` (bound the operator norm from a bound on *every*
argument, i.e. the definition unwound) and `mkContinuous_norm_le` (the converse direction, an
operator norm from a multilinear-map norm bound), but nothing that specializes the domain to a
finite-dimensional space and exploits a basis to reduce the bound to finitely many values.
`Mathlib/Analysis/Normed/Module/FiniteDimension.lean` has no multilinear content either.

## Proof idea

Expand each argument in the standard basis, `v k = ∑ i, v k i • e i`, and push the sum through
`f` with `MultilinearMap.map_sum`: the result is a sum of `dⁿ` terms, one per tuple
`p : Fin n → Fin d` of basis indices, each of which `map_smul_univ` factors as
`(∏ k, v k (p k)) • f (e_{p 1}, …, e_{p n})`. Every coordinate is dominated by the norm
(`PiLp.norm_apply_le`, which is where the `ℓ²` norm of `EuclideanSpace` is used — a sup-normed
domain would give the same bound by the analogous coordinate estimate), so each term is at most
`M · ∏ k ‖v k‖`, and there are `dⁿ` of them.

The factor `dⁿ` is sharp in the sense that it cannot be replaced by anything independent of `n`:
a bound of the form `‖f‖ ≤ C · M` with `C` not growing in `n` is false in general, since the
number of basis tuples itself grows like `dⁿ`.

## Main declaration

* `MultilinearBasisBound.norm_le_of_norm_apply_single_le`.

Promoted 2026-08-28 from `LandauDamping/Base/CoordSobolev/FrechetFromCoord.lean` (register entry
`PROM-P20-frechet-from-coord`), where it was proved to state exactly this and nothing else — no
`iteratedCoordDerivX`, no `Geometry.X`, no Landau-damping object of any kind. It was originally
in that repository's `CoordSobolev` namespace; the promotion renames it to `MultilinearBasisBound`
(matching this module's own name, the convention `AnalysisBase/Analysis/` otherwise follows —
`LinearClosure.lean`, `QuadraticClosure.lean`, `RunningSup.lean`), since nothing here depends on
`CoordSobolev` and no other declaration shares that name in this repository. Its two companions in
the source file (`norm_iteratedFDeriv_le_of_iteratedCoordDerivX_le`,
`contDiff_tsum_of_iteratedCoordDerivX_le`) stay behind: they are stated in terms of those
repo-local objects and import this lemma from here.
-/

namespace MultilinearBasisBound

/-- **A multilinear map on `EuclideanSpace ℝ (Fin d)` is controlled by its values on basis
tuples**, at the cost of one factor `d` per argument slot.

Expand each argument in the standard basis, `v k = ∑ i, v k i • e i`, and push the sum through
with `MultilinearMap.map_sum`: the result is a sum of `dⁿ` terms, each of which `map_smul_univ`
factors as `(∏ k, v k (p k)) • f (e_{p 1}, …, e_{p n})`. Every coordinate is dominated by the norm
(`PiLp.norm_apply_le`, which is where the `ℓ²` norm is used and where a sup-normed carrier would
give the same bound), so each term is at most `M · ∏ k ‖v k‖`, and there are `dⁿ` of them. -/
theorem norm_le_of_norm_apply_single_le {d n : ℕ} {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G]
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanSpace ℝ (Fin d)) G)
    {M : ℝ} (hM : 0 ≤ M)
    (hbd : ∀ jw : Fin n → Fin d,
      ‖f (fun k => EuclideanSpace.single (jw k) (1 : ℝ))‖ ≤ M) :
    ‖f‖ ≤ (d : ℝ) ^ n * M := by
  classical
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
  intro v
  -- each argument, expanded in the standard basis
  have hdec : ∀ k : Fin n,
      v k = ∑ i : Fin d, v k i • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)) := by
    intro k
    have h := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v k)
    refine h.symm.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply]
  -- push the sum through the multilinear map
  have hsum : f v
      = ∑ p : Fin n → Fin d,
          f (fun k => v k (p k) • (EuclideanSpace.single (p k) (1 : ℝ) :
            EuclideanSpace ℝ (Fin d))) := by
    have h1 : f v = f (fun k => ∑ i : Fin d,
        v k i • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d))) := by
      congr 1
      funext k
      exact hdec k
    rw [h1]
    exact f.toMultilinearMap.map_sum
      (g := fun (k : Fin n) (i : Fin d) =>
        v k i • (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin d)))
  -- each term factors, and is bounded
  have hterm : ∀ p : Fin n → Fin d,
      ‖f (fun k => v k (p k) • (EuclideanSpace.single (p k) (1 : ℝ) :
          EuclideanSpace ℝ (Fin d)))‖ ≤ M * ∏ k : Fin n, ‖v k‖ := by
    intro p
    have hfac : f (fun k => v k (p k) • (EuclideanSpace.single (p k) (1 : ℝ) :
        EuclideanSpace ℝ (Fin d)))
        = (∏ k : Fin n, v k (p k)) •
            f (fun k => (EuclideanSpace.single (p k) (1 : ℝ) : EuclideanSpace ℝ (Fin d))) :=
      f.toMultilinearMap.map_smul_univ (fun k => v k (p k)) _
    rw [hfac, norm_smul]
    have hcoord : ∀ k : Fin n, ‖v k (p k)‖ ≤ ‖v k‖ := fun k => PiLp.norm_apply_le (v k) (p k)
    have hprod : ‖∏ k : Fin n, v k (p k)‖ ≤ ∏ k : Fin n, ‖v k‖ := by
      rw [norm_prod]
      exact Finset.prod_le_prod₀ (fun k _ => norm_nonneg _) (fun k _ => hcoord k)
    have hpn : (0 : ℝ) ≤ ∏ k : Fin n, ‖v k‖ :=
      Finset.prod_nonneg fun k _ => norm_nonneg _
    calc ‖∏ k : Fin n, v k (p k)‖ *
            ‖f (fun k => (EuclideanSpace.single (p k) (1 : ℝ) : EuclideanSpace ℝ (Fin d)))‖
        ≤ (∏ k : Fin n, ‖v k‖) * M := by
          refine mul_le_mul hprod (hbd p) (norm_nonneg _) hpn
      _ = M * ∏ k : Fin n, ‖v k‖ := by ring
  -- and there are `dⁿ` of them
  have hcard : (Finset.univ : Finset (Fin n → Fin d)).card = d ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  calc ‖f v‖ = ‖∑ p : Fin n → Fin d,
        f (fun k => v k (p k) • (EuclideanSpace.single (p k) (1 : ℝ) :
          EuclideanSpace ℝ (Fin d)))‖ := by rw [hsum]
    _ ≤ ∑ _p : Fin n → Fin d, M * ∏ k : Fin n, ‖v k‖ :=
        norm_sum_le_of_le _ fun p _ => hterm p
    _ = (d : ℝ) ^ n * M * ∏ k : Fin n, ‖v k‖ := by
        rw [Finset.sum_const, hcard]
        ring

end MultilinearBasisBound
