import CoelestisStatements.GeneralRelativity.LovelockNormalFiberAffine

/-!
# GR-15 · Repeated-index vanishing from pair symmetries and the cyclic identity

**Theory.** In Lovelock's classification of symmetric divergence-free natural
(0,2)-tensors, the derivative of order `m` of such a tensor with respect to the
second metric derivatives is a tensor with `2m+1` index pairs: the free pair
`ij` and one pair `ab` per derivative variable `g_{ab,cd}`. Navarro–Navarro,
*Lovelock's theorem revisited* (arXiv:1005.2386, Lemma 2.1), list its algebraic
symmetries: (1) symmetry in each pair, (2) symmetry under interchanging any two
pairs, (3) the cyclic sum over three consecutive indices vanishes. The proof of
their Lemma 2.2 then notes that a component with an index repeated three times
is zero, so the tensor vanishes once it has more than `2n` indices.

**This module.** Coefficients are functions `C : (Fin m → ι × ι) → ℝ` of an
array of `m` index pairs. From

* `hSwap`: symmetry within each pair (item 1),
* `hPerm`: invariance under every permutation of the pairs (item 2),
* `hCycle`: the cyclic identity `C(a b|c d) + C(a c|d b) + C(a d|b c) = 0`
  across one chosen pair of distinct pair positions (item 3),

we derive the cyclic identity across every pair of positions, the vanishing of
every component with an index occurring three times, and the dimension cutoff
`C = 0` whenever `n < m` for indices in `Fin n`. This removes the explicit
repeated-index hypothesis `hRepeat` from the coefficient cutoff (GR-43 style)
and from the four-dimensional normal-fiber affineness theorem (GR-54.1).

**Not covered.** The derivation of items (1)–(3) from naturality and the
divergence condition (Navarro–Navarro Lemma 1.9 and Lemma 2.1), the
representation of the Hessian by these coefficients, and the classification of
the surviving affine part.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- The index in slot `p = (r, e)` of an array of index pairs. -/
def lovelockPairSlot {m : ℕ} {ι : Type*} (x : Fin m → ι × ι) (p : Fin m × Fin 2) : ι :=
  if p.2 = 0 then (x p.1).1 else (x p.1).2

/-- The cyclic identity `C(a b|c d) + C(a c|d b) + C(a d|b c) = 0` across the
pair positions `r` and `s`, cycling the last index of pair `r` with pair `s`. -/
def LovelockPairCyclic {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ) (r s : Fin m) : Prop :=
  ∀ x : Fin m → ι × ι,
    C x + C (Function.update (Function.update x r ((x r).1, (x s).1)) s ((x s).2, (x r).2)) +
      C (Function.update (Function.update x r ((x r).1, (x s).2)) s ((x r).2, (x s).1)) = 0

/-- Pair-permutation invariance transports one cyclic identity to every pair
of distinct positions. -/
theorem lovelockPair_cyclic_of_perm {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hPerm : ∀ (x : Fin m → ι × ι) (σ : Equiv.Perm (Fin m)), C (x ∘ σ) = C x)
    (i0 i1 : Fin m) (h01 : i0 ≠ i1) (hCycle : LovelockPairCyclic C i0 i1)
    (r s : Fin m) (hrs : r ≠ s) : LovelockPairCyclic C r s := by
  sorry

/-- Repeated-index vanishing (the step in Navarro–Navarro, proof of Lemma 2.2):
from within-pair symmetry and the cyclic identity across every two pair
positions, any component in which an index occupies three distinct slots
vanishes. -/
theorem lovelockPair_repeat_zero {m : ℕ} {ι : Type*} (C : (Fin m → ι × ι) → ℝ)
    (hSwap : ∀ (x : Fin m → ι × ι) (r : Fin m), C (Function.update x r (x r).swap) = C x)
    (hCycle : ∀ r s : Fin m, r ≠ s → LovelockPairCyclic C r s)
    (x : Fin m → ι × ι) (p q t : Fin m × Fin 2) (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (v : ι) (hp : lovelockPairSlot x p = v) (hq : lovelockPairSlot x q = v)
    (ht : lovelockPairSlot x t = v) : C x = 0 := by
  sorry

/-- Dimension cutoff: with within-pair symmetry, pair-permutation invariance and
one cyclic identity, a coefficient with more pairs than coordinates vanishes.
For the order-`k` Lovelock coefficient, `m = 2k+1`. -/
theorem lovelockPair_dimension_cutoff {m n : ℕ} (hDim : n < m)
    (C : (Fin m → Fin n × Fin n) → ℝ)
    (hSwap : ∀ (x : Fin m → Fin n × Fin n) (r : Fin m),
      C (Function.update x r (x r).swap) = C x)
    (hPerm : ∀ (x : Fin m → Fin n × Fin n) (σ : Equiv.Perm (Fin m)), C (x ∘ σ) = C x)
    (i0 i1 : Fin m) (h01 : i0 ≠ i1) (hCycle : LovelockPairCyclic C i0 i1)
    (x : Fin m → Fin n × Fin n) : C x = 0 := by
  sorry

/-- GR-54.1 without its repeated-index hypothesis: if the Hessian of `f` is
assembled from five-pair coefficients in four coordinates that satisfy the
pair symmetries and one cyclic identity, `f` is affine. -/
theorem lovelock_normal_fiber_affine_of_pair_symmetries {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (D : E → E →L[ℝ] ℝ)
    (H : E → E →L[ℝ] E →L[ℝ] ℝ)
    (hD : ∀ x, HasFDerivAt f (D x) x)
    (hH : ∀ x, HasFDerivAt D (H x) x)
    (C : E → (Fin 5 → Fin 4 × Fin 4) → ℝ)
    (hSwap : ∀ x (a : Fin 5 → Fin 4 × Fin 4) (r : Fin 5),
      C x (Function.update a r (a r).swap) = C x a)
    (hPerm : ∀ x (a : Fin 5 → Fin 4 × Fin 4) (σ : Equiv.Perm (Fin 5)), C x (a ∘ σ) = C x a)
    (hCycle : ∀ x, LovelockPairCyclic (C x) 0 1)
    (hCoordinates : ∀ x u v, ∃ w : (Fin 5 → Fin 4 × Fin 4) → ℝ,
      H x u v = ∑ a, w a * C x a) :
    ∀ x, f x = f 0 + D 0 x := by
  sorry

end Coelestis.GeneralRelativity
