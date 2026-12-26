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

Catalogue id: CG-08. Draft author: Claude Opus 5.6. Unbuilt.
-/

set_option autoImplicit false

namespace Coelestis.ChemicalGraph

open Polynomial ZZUnimodality ZZPericondensedPoset

private lemma indepPoly_coeff_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (indepPoly G).coeff 0 = 1 := by
  classical
  rw [indepPoly, finsetSum_coeff, Finset.sum_eq_single (∅ : Finset V)]
  · simp
  · intro s _ hs
    have hCard : s.card ≠ 0 := fun h => hs (Finset.card_eq_zero.mp h)
    rw [coeff_X_pow, if_neg (Ne.symm hCard)]
  · intro h
    exact absurd (by simp [independentSets]) h

private lemma indepPoly_coeff_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (indepPoly G).coeff 1 = Fintype.card V := by
  classical
  let e : V ↪ Finset V := ⟨fun v => {v}, Finset.singleton_injective⟩
  have hSub : (Finset.univ.map e) ⊆ independentSets G := by
    intro s hs
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hs
    simp [independentSets, e]
  have hZero : ∀ s ∈ independentSets G, s ∉ Finset.univ.map e →
      ((X : ℕ[X]) ^ s.card).coeff 1 = 0 := by
    intro s _ hs
    rw [coeff_X_pow]
    refine if_neg fun h => hs ?_
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h.symm
    exact Finset.mem_map.mpr ⟨v, Finset.mem_univ v, hv.symm⟩
  rw [indepPoly, finsetSum_coeff, ← Finset.sum_subset hSub hZero, Finset.sum_map]
  simp [e]

/-- For a catacondensed system the signed count of Clar covers by number of sextets is `1`, and the
derivative of the ZZ polynomial at `−1` is the number of hexagons. -/
theorem catacondensed_alternating_clar_counts {H : Finset Cell} (hTree : IsCatacondensedTree H) :
    ((zzPoly H).map (Nat.castRingHom ℤ)).eval (-1) = 1 ∧
      (derivative ((zzPoly H).map (Nat.castRingHom ℤ))).eval (-1) = H.card := by
  obtain ⟨V, hV, B, hCard, _, hPoly⟩ :=
    ZZBlockGraph.catacondensed_zzPoly_eq_blockGraph_indepPoly_shift hTree
  let P : ℤ[X] := (indepPoly B).map (Nat.castRingHom ℤ)
  have hMap : (zzPoly H).map (Nat.castRingHom ℤ) = P.comp (X + 1) := by
    rw [hPoly, Polynomial.map_comp]
    simp [P]
  have h0 : P.coeff 0 = 1 := by
    simp [P, Polynomial.coeff_map, indepPoly_coeff_zero]
  have h1 : P.coeff 1 = H.card := by
    simp [P, Polynomial.coeff_map, indepPoly_coeff_one, hCard]
  have hShift : (X + 1 : ℤ[X]).eval (-1) = 0 := by simp
  constructor
  · rw [hMap, Polynomial.eval_comp, hShift, ← Polynomial.coeff_zero_eq_eval_zero, h0]
  · rw [hMap, Polynomial.derivative_comp, Polynomial.eval_mul, Polynomial.eval_comp, hShift,
      ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
    simp [h1]

/-- The pinned pericondensed systems have value `1` and derivative `n + 4` at `−1`, while the
number of hexagons is `2n + 6`. -/
theorem pinnedSystem_alternating_clar_counts (n : ℕ) :
    ((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℤ)).eval (-1) = 1 ∧
      (derivative ((zzPoly (pinnedSystem n)).map (Nat.castRingHom ℤ))).eval (-1) = n + 4 ∧
      (n + 4 : ℤ) ≠ (pinnedSystem n).card := by
  obtain ⟨_, _, hCard, _, hPoly, _⟩ := ZZDarrochAndPinned.pinnedSystem_first_principles n
  have hMap : (zzPoly (pinnedSystem n)).map (Nat.castRingHom ℤ) =
      (3 + 2 * X) ^ 2 * (2 + X) ^ n := by
    rw [hPoly]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hMap]
    simp
    norm_num
  · rw [hMap]
    simp [derivative_mul, derivative_pow]
    norm_num
    ring
  · rw [hCard]
    push_cast
    omega

end Coelestis.ChemicalGraph
