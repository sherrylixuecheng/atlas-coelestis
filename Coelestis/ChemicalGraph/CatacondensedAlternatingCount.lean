import Conjectures.ZZUnimodality.BlockGraph.BlockGraphIdentity
import Conjectures.ZZUnimodality.DarrochAndPinned.Consequences
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# CG-08 (extension draft) · Alternating Clar-cover counts of catacondensed benzenoids

**Theory and setting.** Clar covers of a finite hexagonal system `H` counted by their number of
sextets (`ZZUnimodality.zzPoly`), with `H` catacondensed (`IsCatacondensedTree`).

**Result.** Evaluated over the integers at `−1`, the ZZ polynomial of a catacondensed system is `1`
and its derivative is the number of hexagons: covers with an even number of sextets outnumber
those with an odd number by exactly one. For the pericondensed pinned family with `2n + 6` hexagons
the value is still `1` but the derivative is `n + 4`, so the catacondensed hypothesis cannot be
dropped from the second identity.

**Proof sketch.** The vendored identity `zzPoly H = (indepPoly B).comp (X + 1)` turns the value and
derivative at `−1` into the constant and linear coefficients of an independence polynomial with
one vertex per hexagon. Those coefficients count the empty set and the singletons.

Catalogue id: CG-08. Proof by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open Polynomial ZZUnimodality ZZPericondensedPoset

/-- For a catacondensed system the signed count of Clar covers by number of sextets is `1`, and the
derivative of the ZZ polynomial at `−1` is the number of hexagons. -/
theorem catacondensed_alternating_clar_counts {H : Finset Cell} (hTree : IsCatacondensedTree H) :
    ((zzPoly H).map (Nat.castRingHom ℤ)).eval (-1) = 1 ∧
      (derivative ((zzPoly H).map (Nat.castRingHom ℤ))).eval (-1) = H.card := by
  classical
  obtain ⟨V, _, B, hCard, _, hPoly⟩ := ZZBlockGraph.catacondensed_zzPoly_eq_blockGraph_indepPoly_shift hTree
  have hZero : (indepPoly B).coeff 0 = 1 := by
    simp only [indepPoly, Polynomial.finsetSum_coeff, coeff_X_pow, eq_comm (a := 0), Finset.card_eq_zero]
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro s _ hs
      simp [hs]
    · simp [independentSets]
  let singletons := (independentSets B).filter (fun s => s.card = 1)
  have hOne : (indepPoly B).coeff 1 = Fintype.card V := by
    have hSingletons : (Finset.univ : Finset V).card = singletons.card := by
      refine Finset.card_bij (fun v _ => {v}) ?_ ?_ ?_
      · intro v _
        simp [singletons, independentSets, Set.pairwise_singleton]
      · intro u _ v _ huv
        simpa using huv
      · intro s hs
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp ((Finset.mem_filter.mp hs).2)
        exact ⟨v, Finset.mem_univ v, rfl⟩
    simp only [indepPoly, Polynomial.finsetSum_coeff, coeff_X_pow, eq_comm (a := 1),
      ← Finset.sum_filter, Finset.sum_const, nsmul_one]
    change (singletons.card : ℕ) = Fintype.card V
    rw [← hSingletons, Finset.card_univ]
  rw [hPoly, Polynomial.map_comp]
  constructor
  · simp [Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map, hZero]
  · simp [Polynomial.derivative_comp, Polynomial.eval_comp, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
      Polynomial.coeff_map, hOne, hCard]

/-- The pinned pericondensed systems have value `1` and derivative `n + 4` at `−1`, while the
number of hexagons is `2n + 6`. -/
theorem pinnedSystem_alternating_clar_counts (n : ℕ) :
    ((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℤ)).eval (-1) = 1 ∧
      (derivative ((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℤ))).eval (-1) = n + 4 ∧
      (n + 4 : ℤ) ≠ (pinnedSystem n).card := by
  let p := (zzPoly (pinnedSystem n)).map (Nat.castRingHom ℤ)
  have hShift := ZZDarrochAndPinned.pinnedSystem_reverse_shift ℤ n
  change p.comp (X - 1) = (1 + 2 * X) ^ 2 * (1 + X) ^ n at hShift
  have hValue := congrArg (Polynomial.eval 0) hShift
  have hDerivative := congrArg (fun q : ℤ[X] => q.derivative.eval 0) hShift
  refine ⟨?_, ?_, ?_⟩
  · simpa [p, Polynomial.eval_comp] using hValue
  · simpa [p, Polynomial.derivative_comp, Polynomial.eval_comp, Polynomial.derivative_mul,
      Polynomial.derivative_pow, Polynomial.eval_C, add_comm] using hDerivative
  · rw [pinnedSystem_card]
    push_cast
    omega

end Coelestis.ChemicalGraph
