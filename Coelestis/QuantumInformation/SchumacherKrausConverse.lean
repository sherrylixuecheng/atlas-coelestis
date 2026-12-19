import Mathlib

/-!
# QI-29 · Dimension converse for arbitrary finite quantum codes

In an eigenbasis of the source state, let E and D be arbitrary
trace-preserving Kraus families. For the classical success probabilities
of their composite each lies in [0,1] and their sum cannot exceed the
intermediate Hilbert dimension. Weighted Cauchy–Schwarz transfers this
budget to entanglement fidelity. Neither register has to be a subspace
of the other. The finite statement is independent of typicality.
-/

set_option autoImplicit false
open Set Filter Topology
open Matrix
open scoped Matrix
namespace Coelestis.QuantumInformation

private theorem schumacher_mul_sum_bound {J : Type*} [Fintype J] (f g : J → ℂ) :
    ‖∑ j, f j * g j‖ ^ 2 ≤ (∑ j, ‖f j‖ ^ 2) * (∑ j, ‖g j‖ ^ 2) := by
  let x : EuclideanSpace ℂ J := WithLp.toLp 2 (fun j => star (f j))
  let y : EuclideanSpace ℂ J := WithLp.toLp 2 g
  have hinner : inner ℂ x y = ∑ j, f j * g j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    change inner ℂ (star (f j)) (g j) = f j * g j
    rw [RCLike.inner_apply', ← RCLike.star_def, star_star]
  calc
    _ = ‖inner ℂ x y‖ ^ 2 := by rw [hinner]
    _ ≤ (‖x‖ * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm x y) 2
    _ = _ := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      change (∑ j, ‖star (f j)‖ ^ 2) * (∑ j, ‖g j‖ ^ 2) = _
      simp only [RCLike.star_def, Complex.norm_conj]

/-- Each input column of a trace-preserving Kraus family has total weight one. -/
theorem schumacher_column_mass {I J A : Type*} [Fintype I] [Fintype J]
    [Fintype A] [DecidableEq I] (K : A → Matrix J I ℂ)
    (hk : ∑ a, (K a)ᴴ * K a = 1) (i : I) :
    ∑ a, ∑ j, ‖K a j i‖ ^ 2 = 1 := by
  have hEntry (a : A) : (((K a)ᴴ * K a) i i).re = ∑ j, ‖K a j i‖ ^ 2 := by
    rw [Matrix.mul_apply, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  calc
    _ = ∑ a, (((K a)ᴴ * K a) i i).re := Finset.sum_congr rfl (fun a _ => (hEntry a).symm)
    _ = ((∑ a, (K a)ᴴ * K a) i i).re := by rw [Matrix.sum_apply, Complex.re_sum]
    _ = 1 := by rw [hk]; simp

/-- Success on orthogonal inputs sums to at most the dimension of the
transmitted system, even for noisy encoders and decoders. -/
theorem schumacher_kraus_budget {I J A B : Type*} [Fintype I] [Fintype J]
    [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]
    (E : A → Matrix J I ℂ) (D : B → Matrix I J ℂ)
    (he : ∑ a, (E a)ᴴ * E a = 1) (hd : ∑ b, (D b)ᴴ * D b = 1) :
    let q := fun i => ∑ a, ∑ b, ‖(D b * E a) i i‖ ^ 2
    (∀ i, q i ≤ 1) ∧ ∑ i, q i ≤ (Fintype.card J : ℝ) := by
  let q (i : I) := ∑ a, ∑ b, ‖(D b * E a) i i‖ ^ 2
  let enc (i : I) (a : A) := ∑ j, ‖E a j i‖ ^ 2
  let dec (i : I) (b : B) := ∑ j, ‖D b i j‖ ^ 2
  let K (ab : A × B) := D ab.2 * E ab.1
  have hCompose (a : A) : (∑ b, (K (a, b))ᴴ * K (a, b)) = (E a)ᴴ * E a := by
    calc
      _ = ∑ b, (E a)ᴴ * ((D b)ᴴ * D b) * E a := by
        simp only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = (E a)ᴴ * (∑ b, (D b)ᴴ * D b) * E a := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
      _ = _ := by rw [hd, Matrix.mul_one]
  have hK : (∑ ab, (K ab)ᴴ * K ab) = 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [hCompose] using he
  have hBudget (i : I) : q i ≤ ∑ b, dec i b := by
    calc
      _ ≤ ∑ a, ∑ b, enc i a * dec i b := by
        apply Finset.sum_le_sum
        intro a _
        apply Finset.sum_le_sum
        intro b _
        rw [Matrix.mul_apply, mul_comm]
        exact schumacher_mul_sum_bound (fun j => D b i j) (fun j => E a j i)
      _ = (∑ a, enc i a) * (∑ b, dec i b) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl (fun a _ => (Finset.mul_sum ..).symm)
      _ = _ := by
        rw [show (∑ a, enc i a) = 1 from schumacher_column_mass E he i, one_mul]
  have hDecoder : (∑ i, ∑ b, dec i b) = (Fintype.card J : ℝ) := by
    have hCommute (i : I) :
        (∑ b, dec i b) = ∑ j, ∑ b, ‖D b i j‖ ^ 2 := by
      exact Finset.sum_comm
    calc
      _ = ∑ j, ∑ i, ∑ b, ‖D b i j‖ ^ 2 := by simp only [hCommute]; exact Finset.sum_comm
      _ = ∑ j : J, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.sum_comm]
        exact schumacher_column_mass D hd j
      _ = _ := by simp
  change (∀ i, q i ≤ 1) ∧ ∑ i, q i ≤ (Fintype.card J : ℝ)
  refine ⟨?_, hDecoder ▸ Finset.sum_le_sum (fun i _ => hBudget i)⟩
  intro i
  calc
    q i = ∑ ab : A × B, ‖K ab i i‖ ^ 2 := by rw [Fintype.sum_prod_type]
    _ ≤ ∑ ab, ∑ j, ‖K ab j i‖ ^ 2 := by
      exact Finset.sum_le_sum (fun ab _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg ‖K ab j i‖) (Finset.mem_univ i))
    _ = 1 := schumacher_column_mass K hK i

/-- Entanglement fidelity for a diagonal source is bounded by its
large-eigenvalue tail plus a dimension penalty, without restricting the code
to a spectral projector. -/
theorem schumacher_arbitrary_code_converse {I J A B : Type*} [Fintype I] [Fintype J]
    [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]
    (E : A → Matrix J I ℂ) (D : B → Matrix I J ℂ)
    (he : ∑ a, (E a)ᴴ * E a = 1) (hd : ∑ b, (D b)ᴴ * D b = 1)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (u : ℝ) (hu : 0 ≤ u) :
    (∑ a, ∑ b, ‖∑ i, (p i : ℂ) * (D b * E a) i i‖ ^ 2) ≤
      (∑ i, if u < p i then p i else 0) + u * Fintype.card J := by
  let q (i : I) := ∑ a, ∑ b, ‖(D b * E a) i i‖ ^ 2
  let heavy (i : I) := if u < p i then p i else 0
  let weight (i : I) : ℂ := ↑(Real.sqrt (p i))
  have hNorm (i : I) : ‖weight i‖ ^ 2 = p i := by
    dsimp only [weight]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hp i)]
  have hWeighted (z : I → ℂ) :
      ‖∑ i, (p i : ℂ) * z i‖ ^ 2 ≤ ∑ i, p i * ‖z i‖ ^ 2 := by
    have hfactor (i : I) : weight i * (weight i * z i) = (p i : ℂ) * z i := by
      dsimp only [weight]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (hp i)]
    simpa only [hfactor, norm_mul, mul_pow, hNorm, hs, one_mul] using
      schumacher_mul_sum_bound weight (fun i => weight i * z i)
  obtain ⟨hq, hdim⟩ := schumacher_kraus_budget E D he hd
  have hLight (i : I) : p i ≤ heavy i + u := by
    by_cases hi : u < p i
    · simpa [heavy, hi] using hu
    · simpa [heavy, hi] using le_of_not_gt hi
  have hHeavy (i : I) : 0 ≤ heavy i := by
    dsimp only [heavy]
    split_ifs
    · exact hp i
    · exact le_rfl
  have hPoint (i : I) : p i * q i ≤ heavy i + u * q i := by
    have hNonneg : 0 ≤ q i := by dsimp only [q]; positivity
    calc
      _ ≤ (heavy i + u) * q i := mul_le_mul_of_nonneg_right (hLight i) hNonneg
      _ = heavy i * q i + u * q i := add_mul _ _ _
      _ ≤ _ := add_le_add (mul_le_of_le_one_right (hHeavy i) (hq i)) le_rfl
  calc
    _ ≤ ∑ a, ∑ b, ∑ i, p i * ‖(D b * E a) i i‖ ^ 2 := by
      exact Finset.sum_le_sum (fun a _ => Finset.sum_le_sum
        (fun b _ => hWeighted (fun i => (D b * E a) i i)))
    _ = ∑ i, p i * q i := by
      simp only [q, Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset I))]
    _ ≤ ∑ i, (heavy i + u * q i) := Finset.sum_le_sum (fun i _ => hPoint i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hdim hu)

end Coelestis.QuantumInformation
