import Coelestis.QuantumFieldTheory.SchwingerAnomalousMomentAssembly
import Coelestis.QuantumFieldTheory.SchwingerGordonMoment

/-!
# QF-03 · g-factor of the supplied vertex: `(g-2)/2 → alpha/(2π)`

This module adds two steps to `SchwingerAnomalousMomentAssembly`.

* The supplied Feynman-parameter denominator is derived. With the loop
  momentum shifted by `x p' + y p`, the numerator factors are
  `p̸' - (x p̸' + y p̸) = A` and `p̸ - (x p̸' + y p̸) = B` (QF-71). On shell
  (`p̸'² = p̸² = m²`, `p'·p = d`, `2d = 2m² + t`), the square of the shift is
  `((x+y)² m² + x y t) · 1`. Adding the photon-mass term `(1-x-y) λ²` of the
  photon parameter gives `schwingerVertexDenominator m t λ x y · 1`.
* The spin coupling is derived. The full vertex at transfer `t` and photon
  mass `λ` is `F₁ γ^μ + F₂ iσ^{μν}q_ν/(2m)`, with the Dirac form factor `F₁`
  normalized by `F₁ → 1`. By the Gordon identity its on-shell coefficient
  of `iσ^{μν}q_ν/(2m)` is `F₁ + F₂` (QF-03 Gordon module). With `g` defined as
  twice this spin-coupling coefficient, `(g-2)/2 → alpha/(2π)` as the
  transfer and the photon mass tend jointly to `0⁺`.

Not covered: the nonrelativistic identification of the spin coupling with the
magnetic moment `g (e/2m) S`, which is the standard definition of `g` used here,
together with everything listed as not covered in `SchwingerAnomalousMomentAssembly`.
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The square of the loop-momentum shift `x p̸' + y p̸`, plus the photon-mass
term `(1 - x - y) lam²`, is the supplied Feynman-parameter denominator, and the
shifted numerator factors are `A = p̸' - shift` and `B = p̸ - shift`. -/
theorem schwinger_shift_square (P Q : R) (m d t lam x y : ℝ)
    (hPP : P * P = (m ^ 2) • (1 : R)) (hQQ : Q * Q = (m ^ 2) • (1 : R))
    (hPQ : Q * P + P * Q = (2 * d) • (1 : R))
    (hTransfer : 2 * d = 2 * m ^ 2 + t) :
    (x • P + y • Q) * (x • P + y • Q) + ((1 - x - y) * lam ^ 2) • (1 : R) =
        schwingerVertexDenominator m t lam x y • (1 : R) ∧
      (1 - x) • P - y • Q = P - (x • P + y • Q) ∧
      (1 - y) • Q - x • P = Q - (x • P + y • Q) := by
  refine ⟨?_, by module, by module⟩
  have hExpand : (x • P + y • Q) * (x • P + y • Q) =
      (x ^ 2) • (P * P) + (x * y) • (Q * P + P * Q) + (y ^ 2) • (Q * Q) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    module
  rw [hExpand, hPP, hQQ, hPQ, schwingerVertexDenominator]
  have hd : d = m ^ 2 + t / 2 := by linarith
  rw [hd]
  module

/-- Schwinger's g-factor. Along spacelike transfers `t > 0` and photon masses
`lam > 0`, let `cSpin t lam` be the on-shell coefficient of `iσ^{μν}q_ν/(2m)`
in the full vertex `F₁ γ^μ + F₂ iσ^{μν}q_ν/(2m)`, where `F₂` is the Pauli form
factor of the supplied one-loop vertex and `F₁ → 1`. Then `cSpin = F₁ + F₂`,
and `g = 2 cSpin` satisfies `(g - 2)/2 → alpha/(2π)` as `(t, lam) → (0⁺, 0⁺)`.

Key step assumed: the charge limit `F₁ → 1` is a joint hypothesis on an
unconstrained `F₁`, which is not tied to the loop vertex. For the renormalized
one-loop `F₁` it is expected to fail (standard QED, not proved here): at fixed
`t > 0`, `F₁(t, lam) - 1` has a `log lam` infrared divergence. The renormalized static version is
`schwinger_static_g_factor`; the version with `g` defined by the static current
is `schwinger_magnetic_moment`. -/
theorem schwinger_g_factor (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (m alpha : ℝ) (hm : 0 < m)
    (f : ℝ → R →ₗ[ℝ] V) (P Q G : ℝ → R) (p q g : ℝ → Fin 4 → ℝ) (u v d : ℝ → ℝ)
    (Λ : ℝ → ℝ → V) (F₁loop F₂ F₁ cConv cSpin : ℝ → ℝ → ℝ)
    (hKin : ∀ t, 0 < t →
      SchwingerOnShellKinematics metric gamma (f t) (P t) (Q t) (G t) (p t) (q t) (g t)
        (u t) (v t) (d t) m t)
    (hVertex : ∀ t, 0 < t → ∀ lam, 0 < lam →
      ∃ (E : ℝ → ℝ → MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (s : ℝ → ℝ → ℝ) (J : ℝ → ℝ → V),
        SchwingerSuppliedVertex metric gamma (f t) (P t) (Q t) (G t) m t lam alpha E s J
          (Λ t lam))
    (hIndep : ∀ t, 0 < t →
      LinearIndependent ℝ ![f t (G t), f t (schwingerPauliStructure (P t) (Q t) (G t))])
    (hForm : ∀ t, 0 < t → ∀ lam, 0 < lam → Λ t lam = F₁loop t lam • f t (G t) +
      (F₂ t lam / m) • f t (schwingerPauliStructure (P t) (Q t) (G t)))
    (hSpinIndep : ∀ t, 0 < t →
      LinearIndependent ℝ ![f t 1, f t (schwingerPauliStructure (P t) (Q t) (G t))])
    (hSpin : ∀ t, 0 < t → ∀ lam, 0 < lam →
      f t (F₁ t lam • G t + (F₂ t lam / m) • schwingerPauliStructure (P t) (Q t) (G t)) =
        cConv t lam • f t 1 +
          (cSpin t lam / m) • f t (schwingerPauliStructure (P t) (Q t) (G t)))
    (hCharge : Tendsto (fun p : ℝ × ℝ => F₁ p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 1)) :
    (∀ t, 0 < t → ∀ lam, 0 < lam → cSpin t lam = F₁ t lam + F₂ t lam) ∧
      Tendsto (fun p : ℝ × ℝ => (2 * cSpin p.1 p.2 - 2) / 2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
        (𝓝 (alpha / (2 * Real.pi))) := by
  have hCoeff : ∀ t, 0 < t → ∀ lam, 0 < lam → cSpin t lam = F₁ t lam + F₂ t lam := by
    intro t ht lam hlam
    have hK := hKin t ht
    exact (schwinger_spin_coupling_coefficient (f t) (P t) (Q t) (G t) m (u t) (v t) (F₁ t lam)
      (F₂ t lam) (cConv t lam) (cSpin t lam) hm.ne' hK.hOnP hK.hOnQ hK.hGP hK.hGQ
      (hSpinIndep t ht) (hSpin t ht lam hlam)).1
  refine ⟨hCoeff, ?_⟩
  have hMoment := schwinger_anomalous_magnetic_moment metric gamma m alpha hm f P Q G p q g u v d
    Λ F₁loop F₂ F₁ hKin hVertex hIndep hForm hCharge
  refine hMoment.2.2.2.congr' ?_
  have hEv : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), 0 < p.1 ∧ 0 < p.2 :=
    Filter.Eventually.prod_mk
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  filter_upwards [hEv] with p hp
  rw [hCoeff p.1 hp.1 p.2 hp.2]

end Coelestis.QuantumFieldTheory
