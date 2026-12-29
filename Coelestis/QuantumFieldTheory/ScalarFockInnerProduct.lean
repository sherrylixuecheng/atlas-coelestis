import Coelestis.QuantumFieldTheory.ScalarPolynomialFock

/-!
# QF-01 · Fock inner product and symmetry of the algebraic scalar field

Version: the algebraic (finite-particle) symmetric Fock space over a complex one-particle
inner-product space `E` with an orthonormal algebraic basis `b`, realized as polynomials in the
basis modes as in `ScalarPolynomialFock`. The Fock (Bargmann–Segal) inner product makes the
monomials orthogonal with `⟨X^α, X^α⟩ = α! = ∏ᵢ αᵢ!`. It is Hermitian and positive definite.
For an orthonormal basis the annihilation operator `a(v)` (the derivation extending `⟨v, ·⟩`)
is the adjoint of the creation operator `a*(v)` (multiplication by the linear polynomial of
`v`), so the field `φ(v) = a(v) + a*(v)` is a symmetric operator on the finite-particle domain,
and the one-particle vectors `φ(v)Ω` have the one-particle inner product. Together with the
exact CCR of `ScalarPolynomialFock` this is the algebraic Fock representation of the CCR.

Not covered: the Hilbert completion and essential self-adjointness of `φ(v)`, a concrete
one-particle space `L²(mass shell)` with the positive-frequency map from test functions, and
the identification of `2 Im ⟨Kf, Kg⟩` with the Klein–Gordon causal pairing.
-/

set_option autoImplicit false
open scoped InnerProductSpace

namespace Coelestis.QuantumFieldTheory

open MvPolynomial

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Fock weight `α! = ∏ᵢ αᵢ!` of an occupation multi-index. -/
def scalarFockWeight (α : ι →₀ ℕ) : ℕ :=
  α.prod fun _ k => k.factorial

/-- The Fock inner product `⟨P, Q⟩ = ∑_α conj(P_α) Q_α α!` on the polynomial model,
conjugate-linear in the first argument. -/
noncomputable def scalarFockInner (P Q : MvPolynomial ι ℂ) : ℂ :=
  ∑ α ∈ P.support, star (P.coeff α) * Q.coeff α * (scalarFockWeight α : ℂ)

/-! Proof-only lemmas. -/

private theorem fock_inner_eq_sum (P Q : MvPolynomial ι ℂ) {s : Finset (ι →₀ ℕ)}
    (hs : P.support ⊆ s) :
    scalarFockInner P Q = ∑ α ∈ s, star (P.coeff α) * Q.coeff α * (scalarFockWeight α : ℂ) := by
  unfold scalarFockInner
  refine Finset.sum_subset hs fun α _ hα => ?_
  rw [MvPolynomial.notMem_support_iff.mp hα, star_zero, zero_mul, zero_mul]

private theorem fock_inner_add_left (P P' Q : MvPolynomial ι ℂ) :
    scalarFockInner (P + P') Q = scalarFockInner P Q + scalarFockInner P' Q := by
  classical
  have h1 : P.support ⊆ P.support ∪ P'.support := Finset.subset_union_left
  have h2 : P'.support ⊆ P.support ∪ P'.support := Finset.subset_union_right
  rw [fock_inner_eq_sum _ _ (MvPolynomial.support_add (p := P) (q := P')),
    fock_inner_eq_sum _ _ h1, fock_inner_eq_sum _ _ h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, star_add]
  ring

private theorem fock_inner_smul_left (c : ℂ) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner (c • P) Q = star c * scalarFockInner P Q := by
  classical
  rw [fock_inner_eq_sum _ _ (MvPolynomial.support_smul (a := c) (f := P)), scalarFockInner,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, star_mul']
  ring

private theorem fock_inner_monomial_left (α : ι →₀ ℕ) (a : ℂ) (Q : MvPolynomial ι ℂ) :
    scalarFockInner (monomial α a) Q = star a * Q.coeff α * (scalarFockWeight α : ℂ) := by
  classical
  rw [fock_inner_eq_sum _ _ (MvPolynomial.support_monomial_subset (s := α) (a := a)),
    Finset.sum_singleton, coeff_monomial, ite_eq_left_of_eq_true _ _ (eq_self α)]

private theorem fock_inner_conj_symm (P Q : MvPolynomial ι ℂ) :
    star (scalarFockInner P Q) = scalarFockInner Q P := by
  classical
  have h1 : P.support ⊆ P.support ∪ Q.support := Finset.subset_union_left
  have h2 : Q.support ⊆ P.support ∪ Q.support := Finset.subset_union_right
  rw [fock_inner_eq_sum _ _ h1, fock_inner_eq_sum _ _ h2, star_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [star_mul', star_mul', star_star, Complex.star_def, Complex.conj_natCast]
  ring

private theorem fock_inner_add_right (P Q Q' : MvPolynomial ι ℂ) :
    scalarFockInner P (Q + Q') = scalarFockInner P Q + scalarFockInner P Q' := by
  rw [← fock_inner_conj_symm, fock_inner_add_left, star_add, fock_inner_conj_symm,
    fock_inner_conj_symm]

private theorem fock_inner_smul_right (c : ℂ) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner P (c • Q) = c * scalarFockInner P Q := by
  rw [← fock_inner_conj_symm, fock_inner_smul_left, star_mul', star_star, fock_inner_conj_symm]

private theorem fock_weight_succ (α : ι →₀ ℕ) (i : ι) (hi : α i ≠ 0) :
    α i * scalarFockWeight (α - Finsupp.single i 1) = scalarFockWeight α := by
  classical
  have hmem : i ∈ α.support := Finsupp.mem_support_iff.mpr hi
  have hsub : (α - Finsupp.single i 1).support ⊆ α.support := Finsupp.support_tsub
  unfold scalarFockWeight
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => Nat.factorial_zero),
    Finsupp.prod_of_support_subset _ subset_rfl _ (fun _ _ => Nat.factorial_zero),
    ← Finset.mul_prod_erase _ _ hmem, ← Finset.mul_prod_erase _ _ hmem, ← mul_assoc]
  congr 1
  · rw [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.mul_factorial_pred hi]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj), tsub_zero]

private theorem fock_pderiv_adjoint (i : ι) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner (pderiv i P) Q = scalarFockInner P (X i * Q) := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial α a =>
    rw [pderiv_monomial, fock_inner_monomial_left, fock_inner_monomial_left, coeff_X_mul']
    by_cases hi : α i = 0
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simpa [Finsupp.mem_support_iff] using hi)), hi]
      simp
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (Finsupp.mem_support_iff.mpr hi)), star_mul', Complex.star_def,
        Complex.conj_natCast, ← fock_weight_succ α i hi]
      push_cast
      ring
  | add P P' hP hP' =>
    rw [map_add, fock_inner_add_left, fock_inner_add_left, hP, hP']

private theorem fock_annihilation_basis (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (i : ι) : scalarFockAnnihilation b (b i) = pderiv i := by
  classical
  apply MvPolynomial.derivation_ext
  intro j
  rw [scalarFockAnnihilation, mkDerivation_X, pderiv_X, orthonormal_iff_ite.mp hOrtho i j]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij, Ne.symm hij]

private theorem fock_linear_polynomial_basis (b : Module.Basis ι ℂ E) (i : ι) :
    scalarFockLinearPolynomial b (b i) = X i := by
  simp [scalarFockLinearPolynomial, b.repr_self, Finsupp.linearCombination_single]

private theorem fock_annihilation_add (b : Module.Basis ι ℂ E) (v w : E) (P : MvPolynomial ι ℂ) :
    scalarFockAnnihilation b (v + w) P = scalarFockAnnihilation b v P + scalarFockAnnihilation b w P := by
  have h : scalarFockAnnihilation b (v + w) = scalarFockAnnihilation b v + scalarFockAnnihilation b w := by
    apply MvPolynomial.derivation_ext
    intro j
    simp [scalarFockAnnihilation, inner_add_left]
  rw [h]
  rfl

private theorem fock_annihilation_smul (b : Module.Basis ι ℂ E) (c : ℂ) (v : E)
    (P : MvPolynomial ι ℂ) :
    scalarFockAnnihilation b (c • v) P = star c • scalarFockAnnihilation b v P := by
  have h : scalarFockAnnihilation b (c • v) = star c • scalarFockAnnihilation b v := by
    apply MvPolynomial.derivation_ext
    intro j
    simp [scalarFockAnnihilation, inner_smul_left, MvPolynomial.smul_eq_C_mul]
  rw [h]
  rfl

/-! Public results. -/

/-- The Fock norm square is the weighted sum of squared coefficient moduli. -/
theorem scalar_fock_inner_self (P : MvPolynomial ι ℂ) :
    scalarFockInner P P =
      ((∑ α ∈ P.support, ‖P.coeff α‖ ^ 2 * (scalarFockWeight α : ℝ) : ℝ) : ℂ) := by
  unfold scalarFockInner
  push_cast
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- The Fock inner product is positive definite. -/
theorem scalar_fock_inner_self_pos (P : MvPolynomial ι ℂ) (hP : P ≠ 0) :
    0 < (scalarFockInner P P).re := by
  rw [scalar_fock_inner_self, Complex.ofReal_re]
  have hne : P.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (fun h => hP (MvPolynomial.support_eq_empty.mp h))
  refine Finset.sum_pos (fun α hα => ?_) hne
  have hc : P.coeff α ≠ 0 := MvPolynomial.mem_support_iff.mp hα
  have hw : (0 : ℝ) < scalarFockWeight α := by
    unfold scalarFockWeight
    exact_mod_cast Finset.prod_pos fun i _ => Nat.factorial_pos _
  positivity

/-- The Fock inner product is Hermitian. -/
theorem scalar_fock_inner_conj_symm (P Q : MvPolynomial ι ℂ) :
    star (scalarFockInner P Q) = scalarFockInner Q P :=
  fock_inner_conj_symm P Q

/-- For an orthonormal basis, annihilation is the Fock adjoint of creation. -/
theorem scalar_fock_annihilation_adjoint (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (v : E) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner (scalarFockAnnihilation b v P) Q =
      scalarFockInner P (scalarFockLinearPolynomial b v * Q) := by
  let F : E →ₗ[ℂ] ℂ :=
    { toFun := fun v => scalarFockInner (scalarFockAnnihilation b v P) Q
      map_add' := fun v w => by
        simp only [fock_annihilation_add, fock_inner_add_left]
      map_smul' := fun c v => by
        simp only [fock_annihilation_smul, fock_inner_smul_left, star_star, RingHom.id_apply,
          smul_eq_mul] }
  let G : E →ₗ[ℂ] ℂ :=
    { toFun := fun v => scalarFockInner P (scalarFockLinearPolynomial b v * Q)
      map_add' := fun v w => by
        simp only [map_add, add_mul, fock_inner_add_right]
      map_smul' := fun c v => by
        simp only [map_smul, smul_mul_assoc, fock_inner_smul_right, RingHom.id_apply,
          smul_eq_mul] }
  have hFG : F = G := by
    apply b.ext
    intro i
    change scalarFockInner (scalarFockAnnihilation b (b i) P) Q =
      scalarFockInner P (scalarFockLinearPolynomial b (b i) * Q)
    rw [fock_annihilation_basis b hOrtho, fock_linear_polynomial_basis, fock_pderiv_adjoint]
  exact LinearMap.congr_fun hFG v

/-- Creation is the Fock adjoint of annihilation. -/
theorem scalar_fock_creation_adjoint (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (v : E) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner (scalarFockLinearPolynomial b v * P) Q =
      scalarFockInner P (scalarFockAnnihilation b v Q) := by
  rw [← fock_inner_conj_symm, ← scalar_fock_annihilation_adjoint b hOrtho, fock_inner_conj_symm]

/-- The algebraic field `φ(v) = a(v) + a*(v)` is symmetric for the Fock inner product. -/
theorem scalar_polynomial_field_symmetric (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (v : E) (P Q : MvPolynomial ι ℂ) :
    scalarFockInner (scalarPolynomialField b v P) Q =
      scalarFockInner P (scalarPolynomialField b v Q) := by
  change scalarFockInner (scalarFockAnnihilation b v P + scalarFockLinearPolynomial b v * P) Q =
    scalarFockInner P (scalarFockAnnihilation b v Q + scalarFockLinearPolynomial b v * Q)
  rw [fock_inner_add_left, fock_inner_add_right, scalar_fock_annihilation_adjoint b hOrtho,
    scalar_fock_creation_adjoint b hOrtho, add_comm]

/-- One-particle vectors `φ(v)Ω` carry the one-particle inner product. -/
theorem scalar_polynomial_field_vacuum_inner (b : Module.Basis ι ℂ E) (hOrtho : Orthonormal ℂ b)
    (v w : E) :
    scalarFockInner (scalarPolynomialField b v 1) (scalarPolynomialField b w 1) = ⟪v, w⟫_ℂ := by
  classical
  have hvac (u : E) : scalarPolynomialField b u 1 = scalarFockLinearPolynomial b u := by
    simp [scalarPolynomialField, LinearMap.mulLeft_apply]
  rw [hvac, hvac, ← mul_one (scalarFockLinearPolynomial b v), scalar_fock_creation_adjoint b hOrtho,
    scalar_fock_annihilation_linear_polynomial]
  have h1 : (1 : MvPolynomial ι ℂ) = monomial 0 1 := by rw [← C_apply, map_one]
  rw [h1, fock_inner_monomial_left, coeff_C]
  simp [scalarFockWeight]

end Coelestis.QuantumFieldTheory
