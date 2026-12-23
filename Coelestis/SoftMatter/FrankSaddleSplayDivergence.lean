import Mathlib

/-!
# PS-61 · The saddle-splay term is a divergence (part of PS-15)

Use Cartesian coordinates and let Aᵢⱼ = ∂ⱼnᵢ. The saddle-splay
current has component nⱼ tr A − ∑ᵢ nᵢ Aⱼᵢ. Differentiate this
current along each coordinate and use equality of mixed partials
to cancel second derivatives. The resulting density is
(tr A)² − tr(A²). At a point with director e₃ and zero third
row of the gradient, it reduces to twice the transverse determinant.
Mixed partial commutation is explicit; surface regularity and boundary
integrals are outside the statement.
-/

set_option autoImplicit false
namespace Coelestis.SoftMatter

open scoped BigOperators

/-- The local Frank saddle-splay current in Cartesian components. -/
def frankSaddleSplayCurrent (n : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ) (j : Fin 3) : ℝ :=
  n j * (∑ i, A i i) - ∑ i, n i * A j i

/-- Compute the divergence of the saddle-splay current from its coordinate derivatives. -/
theorem frank_saddleSplay_divergence (n : Fin 3 → ℝ) (A : Fin 3 → Fin 3 → ℝ)
    (B : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (along : Fin 3 → Fin 3 → ℝ → ℝ)
    (alongGrad : Fin 3 → Fin 3 → Fin 3 → ℝ → ℝ)
    (hn0 : ∀ i j, along j i 0 = n i)
    (hA0 : ∀ i j k, alongGrad k i j 0 = A i j)
    (hn : ∀ i j, HasDerivAt (along j i) (A i j) 0)
    (hA : ∀ i j k, HasDerivAt (alongGrad k i j) (B i j k) 0)
    (hMixed : ∀ i j k, B i j k = B i k j) :
    (∑ j, deriv (fun t => frankSaddleSplayCurrent
      (fun i => along j i t) (fun i k => alongGrad j i k t) j) 0) =
        (∑ i, A i i) ^ 2 - ∑ j, ∑ i, A i j * A j i := by
  have hd (j : Fin 3) : HasDerivAt
      (fun t => frankSaddleSplayCurrent
        (fun i => along j i t) (fun i k => alongGrad j i k t) j)
      (A j j * (∑ i, A i i) + n j * (∑ i, B i i j) -
        ∑ i, (A i j * A j i + n i * B j i j)) 0 := by
    have hTr := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hA i i j)
    have hProd := HasDerivAt.fun_sum (u := Finset.univ)
      (fun i _ => (hn i j).mul (hA j i j))
    simpa only [frankSaddleSplayCurrent, hn0, hA0, Pi.sub_apply, Pi.mul_apply] using!
      ((hn j j).mul hTr).sub hProd
  simp_rw [(hd _).deriv, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, ← sq]
  have hCancel :
      (∑ j, n j * (∑ i, B i i j)) = ∑ j, ∑ i, n i * B j i j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    rw [hMixed j j i]
  rw [hCancel]
  ring

/-- The transverse determinant in the director-aligned frame. -/
theorem frank_saddleSplay_transverse (A : Fin 3 → Fin 3 → ℝ) (h : ∀ j, A 2 j = 0) :
    (∑ i, A i i) ^ 2 - ∑ j, ∑ i, A i j * A j i =
      2 * (A 0 0 * A 1 1 - A 0 1 * A 1 0) := by
  simp only [Fin.sum_univ_three, h, zero_add, add_zero, mul_zero, zero_mul]
  ring

end Coelestis.SoftMatter
