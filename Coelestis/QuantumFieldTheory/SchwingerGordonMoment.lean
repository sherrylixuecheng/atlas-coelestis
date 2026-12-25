import Coelestis.QuantumFieldTheory.SchwingerVertexNumerator
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# QF-03 · Gordon identity and the spin-coupling coefficient of the vertex

For on-shell matrix elements `f` (the outgoing Dirac equation `ū(p') p̸' = m ū(p')`
on the left and the incoming one `p̸ u(p) = m u(p)` on the right), the Gordon
identity reads `m ū γ^μ u = ū [(p+p')^μ/2 + iσ^{μν}q_ν/2] u`. Here `G = γ^μ`
is a slashed vector `k̸`, `u = k·p'`, `v = k·p`, and the Pauli structure
`iσ^{μν}q_ν/2` is `schwingerPauliStructure P Q G`. The identity is derived
from the Clifford anticommutators and the two Dirac equations.

Consequently a vertex `Γ = F₁ γ^μ + F₂ iσ^{μν}q_ν/(2m)` has on-shell matrix
element `F₁ (p+p')^μ/(2m) ū u + (F₁ + F₂) ū iσ^{μν}q_ν u/(2m)`. When the
convective structure `ū u` and the spin structure `ū iσq u` are linearly
independent, the coefficient of the spin structure is uniquely `F₁ + F₂`.
This is the coefficient that defines the magnetic moment `(e/2m) g S` with
`g = 2 (F₁ + F₂)` at zero transfer.

Not covered: the nonrelativistic reduction of `ū iσ^{ij}q_j u A_i` to `-μ·B`
with `μ = g (e/2m) S`, which identifies the spin coupling with the magnetic moment.
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Gordon identity for on-shell matrix elements:
`m ū γ^μ u = (k·(p+p')/2) ū u + ū (iσ^{μν}q_ν/2) u`. -/
theorem schwinger_gordon_identity (f : R →ₗ[ℝ] V) (P Q G : R) (m u v : ℝ)
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R)) :
    m • f G = ((u + v) / 2) • f 1 + f (schwingerPauliStructure P Q G) := by
  have hgP : G * P = (2 * u) • (1 : R) - P * G := eq_sub_of_add_eq hGP
  have hQg : Q * G = (2 * v) • (1 : R) - G * Q := eq_sub_of_add_eq' hGQ
  have hPauli : f (schwingerPauliStructure P Q G) =
      m • f G - ((u + v) / 2) • f 1 := by
    simp only [schwingerPauliStructure, mul_sub, sub_mul, map_smul, map_sub]
    rw [hOnP, hOnQ, hgP, hQg, map_sub, map_smul, map_sub, map_smul, hOnP, hOnQ]
    module
  rw [hPauli]
  module

/-- The on-shell vertex `F₁ γ^μ + F₂ iσq/(2m)` has spin-coupling coefficient
`F₁ + F₂` and convective coefficient `F₁ k·(p+p')/(2m)`, uniquely when the
two structures are independent. -/
theorem schwinger_spin_coupling_coefficient (f : R →ₗ[ℝ] V) (P Q G : R)
    (m u v F₁ F₂ cConv cSpin : ℝ) (hm : m ≠ 0)
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R))
    (hIndep : LinearIndependent ℝ ![f 1, f (schwingerPauliStructure P Q G)])
    (hDecomp : f (F₁ • G + (F₂ / m) • schwingerPauliStructure P Q G) =
      cConv • f 1 + (cSpin / m) • f (schwingerPauliStructure P Q G)) :
    cSpin = F₁ + F₂ ∧ cConv = F₁ * (u + v) / (2 * m) := by
  have hGordon := schwinger_gordon_identity f P Q G m u v hOnP hOnQ hGP hGQ
  have hfG : f G = (m⁻¹ * ((u + v) / 2)) • f 1 + m⁻¹ • f (schwingerPauliStructure P Q G) := by
    have h := congrArg (fun w => m⁻¹ • w) hGordon
    simp only [smul_smul, inv_mul_cancel₀ hm, one_smul, smul_add] at h
    exact h
  rw [map_add, map_smul, map_smul, hfG] at hDecomp
  have hZero : (F₁ * (m⁻¹ * ((u + v) / 2)) - cConv) • f 1 +
      (F₁ * m⁻¹ + F₂ / m - cSpin / m) • f (schwingerPauliStructure P Q G) = 0 := by
    rw [← sub_eq_zero] at hDecomp
    rw [← hDecomp]
    module
  obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.mp hIndep _ _ hZero
  constructor
  · field_simp at h2
    linarith
  · field_simp at h1
    field_simp
    linarith

end Coelestis.QuantumFieldTheory
