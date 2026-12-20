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

private noncomputable def thirdJetCoordinateProbe {ι : Type*} [DecidableEq ι]
    (a b c i j k : ι) : ℝ :=
  (if i = a then 1 else 0) *
    (if j = b then 1 else 0) *
    (if k = c then 1 else 0)

private theorem contract_thirdJetCoordinateProbe {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : ι → ι → ι → ℝ) (a b c : ι) :
    (∑ i, ∑ j, ∑ k, C i j k * thirdJetCoordinateProbe a b c i j k) = C a b c := by
  simp only [thirdJetCoordinateProbe, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Zero principal divergence against every symmetric third jet forces
the cyclic identity in the three contracted indices. -/
theorem lovelock_cyclic_of_third_jet_divergence {ι : Type*} [Fintype ι]
    (C : ι → ι → ι → ℝ)
    (hLast : ∀ i j k, C i j k = C i k j)
    (hDiv : ∀ V : ι → ι → ι → ℝ,
      (∀ i j k, V i j k = V j i k ∧ V i j k = V i k j) →
        (∑ i, ∑ j, ∑ k, C i j k * V i j k) = 0)
    (a b c : ι) : C a b c + C b c a + C c a b = 0 := by
  classical
  let V (i j k : ι) : ℝ :=
    thirdJetCoordinateProbe a b c i j k + thirdJetCoordinateProbe a c b i j k +
    thirdJetCoordinateProbe b a c i j k + thirdJetCoordinateProbe b c a i j k +
    thirdJetCoordinateProbe c a b i j k + thirdJetCoordinateProbe c b a i j k
  have hSym (i j k : ι) : V i j k = V j i k ∧ V i j k = V i k j := by
    constructor <;> simp only [V, thirdJetCoordinateProbe] <;> ring
  have h := hDiv V hSym
  simp only [V, mul_add, Finset.sum_add_distrib, contract_thirdJetCoordinateProbe] at h
  rw [← hLast a b c, ← hLast b c a, ← hLast c a b] at h
  linarith only [h]

end Coelestis.GeneralRelativity
