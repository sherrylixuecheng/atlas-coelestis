import Coelestis.QuantumFieldTheory.GoldstoneSoftExcitations

/-!
# QF-11 · Boundary estimate for the finite-volume charge sum rule

In a finite energy eigenbasis with ground energy shifted to zero, the
ground-state expectation of the charge double commutator is twice the
energy-weighted charge strength. In a local decomposition, only terms not
commuting with the cutoff charge contribute. A bound per boundary term
therefore gives a quantitative soft-excitation criterion. The commuting
interior terms and the boundary term bound are Hamiltonian hypotheses.
-/

set_option autoImplicit false
open scoped ComplexConjugate

namespace Coelestis.QuantumFieldTheory

/-- The double commutator is linear in its Hamiltonian argument. -/
def goldstoneDoubleComm {ι : Type*} [Fintype ι]
    (Q H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Q * (H * Q - Q * H) - (H * Q - Q * H) * Q

/-- The spectral first moment is determined by the double commutator. -/
theorem goldstone_double_comm_spectral {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : ι → ℝ) (o : ι) (ho : E o = 0) (Q : Matrix ι ι ℂ)
    (hQ : ∀ i, Q o i = conj (Q i o)) :
    (goldstoneDoubleComm Q (Matrix.diagonal (fun i => (E i : ℂ))) o o).re =
      2 * ∑ i, E i * ‖Q i o‖ ^ 2 := by
  unfold goldstoneDoubleComm
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Complex.sub_re, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    ho, Complex.ofReal_zero, zero_mul, mul_zero, sub_zero, zero_sub, mul_neg, hQ,
    Complex.re_sum, Complex.neg_re]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₁ : conj (Q i o) * ((E i : ℂ) * Q i o) =
      (E i : ℂ) * ((‖Q i o‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]
  have h₂ : (conj (Q i o) * (E i : ℂ)) * Q i o =
      (E i : ℂ) * ((‖Q i o‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, h₁]
  simp only [neg_mul, Complex.neg_re, h₁, h₂, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Only the terms failing to commute with the cutoff charge can contribute.
The boundary set need only contain these terms. -/
theorem goldstone_boundary_charge_moment {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (E : ι → ℝ) (o : ι) (ho : E o = 0) (Q : Matrix ι ι ℂ)
    (hQ : ∀ i, Q o i = conj (Q i o))
    (sites boundary : Finset X) (H : X → Matrix ι ι ℂ) (K : ℝ)
    (hH : (∑ x ∈ sites, H x) = Matrix.diagonal (fun i => (E i : ℂ)))
    (hLocal : ∀ x ∈ sites, x ∉ boundary → H x * Q = Q * H x)
    (hBound : ∀ x ∈ sites, x ∈ boundary →
      (goldstoneDoubleComm Q (H x) o o).re ≤ K) :
    2 * (∑ i, E i * ‖Q i o‖ ^ 2) ≤ ((sites.filter (· ∈ boundary)).card : ℝ) * K := by
  classical
  have hsum : goldstoneDoubleComm Q (∑ x ∈ sites, H x) =
      ∑ x ∈ sites, goldstoneDoubleComm Q (H x) := by
    clear hH hLocal hBound
    induction sites using Finset.induction_on with
    | empty => simp [goldstoneDoubleComm]
    | @insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ← ih]
      unfold goldstoneDoubleComm
      noncomm_ring
  rw [← goldstone_double_comm_spectral E o ho Q hQ, ← hH, hsum]
  simp only [Matrix.sum_apply, Complex.re_sum]
  have hfilter : (∑ x ∈ sites.filter (· ∈ boundary), (goldstoneDoubleComm Q (H x) o o).re) =
      ∑ x ∈ sites, (goldstoneDoubleComm Q (H x) o o).re := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxb
    have hn : x ∉ boundary := fun hb => hxb (Finset.mem_filter.mpr ⟨hx, hb⟩)
    simp [goldstoneDoubleComm, hLocal x hx hn]
  rw [← hfilter]
  calc
    _ ≤ ∑ _x ∈ sites.filter (· ∈ boundary), K := by
      apply Finset.sum_le_sum
      intro x hx
      exact hBound x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    _ = _ := by simp [nsmul_eq_mul]

/-- A boundary budget small compared with the observed pairing rules out
a joint spectral gap at the specified energy threshold. -/
theorem goldstone_soft_of_boundary_budget {ι X : Type*}
    [Fintype ι] [DecidableEq ι] [DecidableEq X]
    (E : ι → ℝ) (o : ι) (ho : E o = 0) (Q : Matrix ι ι ℂ)
    (hQ : ∀ i, Q o i = conj (Q i o)) (hCenter : Q o o = 0)
    (hE : ∀ i, i ≠ o → 0 < E i)
    (sites boundary : Finset X) (H : X → Matrix ι ι ℂ) (K : ℝ)
    (hH : (∑ x ∈ sites, H x) = Matrix.diagonal (fun i => (E i : ℂ)))
    (hLocal : ∀ x ∈ sites, x ∉ boundary → H x * Q = Q * H x)
    (hBound : ∀ x ∈ sites, x ∈ boundary →
      (goldstoneDoubleComm Q (H x) o o).re ≤ K)
    (a : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsmall : (((sites.filter (· ∈ boundary)).card : ℝ) * K) * (∑ i, ‖a i‖ ^ 2) <
      2 * (δ * ‖∑ i, Q i o * a i‖ ^ 2)) :
    ∃ i, 0 < E i ∧ E i < δ ∧ Q i o * a i ≠ 0 := by
  by_contra hn
  have h0 (i : ι) : 0 ≤ E i := by
    by_cases hi : i = o
    · simpa [hi, ho]
    · exact (hE i hi).le
  have hgap (i : ι) (hi : Q i o * a i ≠ 0) : δ ≤ E i := by
    have hio : i ≠ o := by
      intro he
      subst i
      simp [hCenter] at hi
    exact le_of_not_gt fun hl => hn ⟨i, hE i hio, hl, hi⟩
  have hs := goldstone_joint_gap_bound E (fun i => Q i o) a hδ h0 hgap
  have hb := goldstone_boundary_charge_moment E o ho Q hQ sites boundary H K hH hLocal hBound
  have hweight : 0 ≤ ∑ i, ‖a i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 := mul_le_mul_of_nonneg_right hb hweight
  apply (not_lt_of_ge (h1.trans ?_)) hsmall
  simpa only [mul_assoc] using h2

end Coelestis.QuantumFieldTheory
