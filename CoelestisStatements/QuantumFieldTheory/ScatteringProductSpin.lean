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
  sorry

/-- The scalar shifts telescope along connected scattering paths.
The momentum-independent matrix can include off-diagonal spin mixing. -/
theorem scattering_spin_connected {α P : Type*} [DecidableEq α]
    (Q : P → Matrix α α ℂ) (R : P → P → Prop) (p₀ : P)
    (hc : ∀ p, Relation.ReflTransGen R p₀ p)
    (hstep : ∀ p q, R p q → ∃ c : ℂ, Q q = Q p + c • (1 : Matrix α α ℂ)) :
    ∃ f : P → ℂ, ∀ p, Q p = Q p₀ + f p • (1 : Matrix α α ℂ) := by
  sorry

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
  sorry

/-- Scalar shifts disappear upon centering. The trace is invariant under
the incoming conjugation, so centering also commutes with its transport. -/
theorem scattering_product_traceless_transport {α : Type*}
    [Fintype α] [Nonempty α] [DecidableEq α]
    (A B U U' : Matrix α α ℂ) (hU : U * U' = 1) (hU' : U' * U = 1)
    (c : ℂ) (hB : B = U * A * U' + c • (1 : Matrix α α ℂ)) :
    scatteringTraceless B = U * scatteringTraceless A * U' := by
  sorry

end Coelestis.QuantumFieldTheory

end
