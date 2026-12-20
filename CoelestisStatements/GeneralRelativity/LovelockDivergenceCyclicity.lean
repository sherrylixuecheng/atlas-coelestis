import Mathlib

/-!
# GR-15 · Cyclic coefficient identity from third-jet divergence tests

This is the coordinate-algebra step of Lemma 1.9 in Navarro and Navarro,
"Lovelock's theorem revisited" (arXiv:1005.2386). With the free output index
and metric component fixed, the highest-order divergence term pairs a
three-slot coefficient with the symmetric third-derivative array. The
coefficient is symmetric in its last two indices. Testing against the
sum of the six permutations of a coordinate probe gives twice the
cyclic sum, including cases with repeated indices.

The third-jet divergence condition is supplied as a hypothesis. Its
derivation for general natural tensors, including realization of arbitrary
third jets at fixed lower jets, and the classification of the resulting
tensors remain separate. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.GeneralRelativity

/-- Zero principal divergence against every symmetric third jet forces
the cyclic identity in the three contracted indices. -/
theorem lovelock_cyclic_of_third_jet_divergence {ι : Type*} [Fintype ι]
    (C : ι → ι → ι → ℝ)
    (hLast : ∀ i j k, C i j k = C i k j)
    (hDiv : ∀ V : ι → ι → ι → ℝ,
      (∀ i j k, V i j k = V j i k ∧ V i j k = V i k j) →
        (∑ i, ∑ j, ∑ k, C i j k * V i j k) = 0)
    (a b c : ι) : C a b c + C b c a + C c a b = 0 := by
  sorry

end Coelestis.GeneralRelativity
