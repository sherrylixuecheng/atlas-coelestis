import Mathlib

/-!
# QF-21 · Spin-independent scattering channels

For a nonzero scalar channel in fixed spin bases, conservation of the
additive two-body charge implies that the first one-body spin matrix
changes only by a scalar identity. This persists along any finite chain
of such channels. The partner may change at every step. No irreducibility,
existence of enough channels, or general spin-dependent S-matrix
classification is inferred.
-/

section

set_option autoImplicit false
namespace Coelestis.QuantumFieldTheory

/-- Extract the scalar shift by fixing a single partner polarization. -/
theorem scattering_spin_scalar_shift {α β : Type*} [DecidableEq α]
    (A B : Matrix α α ℂ) (C D : Matrix β β ℂ) (k : β)
    (z : ℂ) (hz : z ≠ 0)
    (h : ∀ i j, z * (A i j + (if i = j then C k k else 0)) =
      (B i j + (if i = j then D k k else 0)) * z) :
    B = A + (C k k - D k k) • (1 : Matrix α α ℂ) := by
  ext i j
  have he := h i j
  rw [mul_comm _ z] at he
  have eq := mul_left_cancel₀ hz he
  by_cases hij : i = j
  · subst j
    simp at eq
    simp
    linear_combination -eq
  · simp [Matrix.one_apply, hij] at eq ⊢
    exact eq.symm

/-- The scalar shifts telescope along connected scattering paths.
The momentum-independent matrix can include off-diagonal spin mixing. -/
theorem scattering_spin_connected {α P : Type*} [DecidableEq α]
    (Q : P → Matrix α α ℂ) (R : P → P → Prop) (p₀ : P)
    (hc : ∀ p, Relation.ReflTransGen R p₀ p)
    (hstep : ∀ p q, R p q → ∃ c : ℂ, Q q = Q p + c • (1 : Matrix α α ℂ)) :
    ∃ f : P → ℂ, ∀ p, Q p = Q p₀ + f p • (1 : Matrix α α ℂ) := by
  have h (p : P) : ∃ c : ℂ, Q p = Q p₀ + c • (1 : Matrix α α ℂ) := by
    have hp := hc p
    clear hc
    induction hp with
    | refl => exact ⟨0, by simp⟩
    | tail _ edge ih =>
      obtain ⟨b, hb⟩ := hstep _ _ edge
      obtain ⟨a, ha⟩ := ih
      exact ⟨a + b, by rw [hb, ha, add_smul, add_assoc]⟩
  choose f hf using h
  exact ⟨f, hf⟩

end Coelestis.QuantumFieldTheory

end

/-!
# QF-21 · Spin transport in factorized spin-dependent scattering channels

A nonzero two-body channel can rotate the two spins independently. For an
additive conserved charge, the outgoing one-body charge is the transported
incoming charge, up to a scalar. Its traceless part is transported exactly.
The channel is assumed to factor as a product of invertible spin matrices.
Entangling scattering matrices and the existence of such channels are outside
this result.
-/

section

set_option autoImplicit false
open scoped Kronecker

namespace Coelestis.QuantumFieldTheory

/-- The spin-dependent part of an operator after removing its mean diagonal. -/
noncomputable def scatteringTraceless {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) : Matrix α α ℂ :=
  A - (Matrix.trace A / (Fintype.card α : ℂ)) • (1 : Matrix α α ℂ)

/-- Right-multiplication by the inverse product channel reduces conservation
to the scalar-channel calculation in the transported incoming bases. -/
theorem scattering_product_spin_shift {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (A B U U' : Matrix α α ℂ) (C D V V' : Matrix β β ℂ)
    (k : β) (hU : U * U' = 1) (hV : V * V' = 1)
    (z : ℂ) (hz : z ≠ 0)
    (h : (z • (U ⊗ₖ V)) * (A ⊗ₖ 1 + 1 ⊗ₖ C) =
      (B ⊗ₖ 1 + 1 ⊗ₖ D) * (z • (U ⊗ₖ V))) :
    B = U * A * U' + ((V * C * V') k k - D k k) • (1 : Matrix α α ℂ) := by
  have he := congrArg (fun M : Matrix (α × β) (α × β) ℂ => M * (U' ⊗ₖ V')) h
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_assoc (B ⊗ₖ 1 + 1 ⊗ₖ D),
    ← Matrix.mul_kronecker_mul, hU, hV, Matrix.one_kronecker_one, mul_one] at he
  rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one, hU, hV] at he
  apply scattering_spin_scalar_shift (U * A * U') B (V * C * V') D k z hz
  intro i j
  have hij := congrArg (fun M : Matrix (α × β) (α × β) ℂ => M (i, k) (j, k)) he
  by_cases hd : i = j <;>
    simpa [Matrix.kronecker_apply, Matrix.one_apply, hd, mul_comm z] using hij

/-- Scalar shifts disappear upon centering. The trace is invariant under
the incoming conjugation, so centering also commutes with its transport. -/
theorem scattering_product_traceless_transport {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (A B U U' : Matrix α α ℂ) (hU : U * U' = 1) (hU' : U' * U = 1)
    (c : ℂ) (hB : B = U * A * U' + c • (1 : Matrix α α ℂ)) :
    scatteringTraceless B = U * scatteringTraceless A * U' := by
  have hn : (Fintype.card α : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card α ≠ 0)
  have htrace : Matrix.trace (U * A * U') = Matrix.trace A := by
    rw [Matrix.trace_mul_comm, ← mul_assoc, hU', one_mul]
  have hcoef : (Matrix.trace A + c * (Fintype.card α : ℂ)) / (Fintype.card α : ℂ) =
      Matrix.trace A / (Fintype.card α : ℂ) + c := by
    rw [add_div, mul_div_cancel_right₀ _ hn]
  rw [scatteringTraceless, hB, Matrix.trace_add, htrace, Matrix.trace_smul, Matrix.trace_one,
    smul_eq_mul, hcoef, add_smul, scatteringTraceless, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, mul_one, hU]
  abel

end Coelestis.QuantumFieldTheory

end
