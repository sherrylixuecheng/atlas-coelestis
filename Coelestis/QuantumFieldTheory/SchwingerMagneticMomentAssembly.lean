import Coelestis.QuantumFieldTheory.SchwingerChargeRenormalization
import Coelestis.QuantumFieldTheory.SchwingerBreitMagneticCoupling

/-!
# QF-03 · Schwinger's magnetic moment from the static Breit-frame coupling

This module combines three earlier QF-03 steps:
* the supplied one-loop vertex (`SchwingerAnomalousMomentAssembly`);
* the on-shell charge renormalization in the static order of limits
  (`SchwingerChargeRenormalization`);
* the Breit-frame magnetic coupling (`SchwingerBreitMagneticCoupling`).

Setting. At each spacelike transfer `t > 0` two on-shell kinematic points with
the same transfer and the same pole mass `m` are used.
* The vertex point `(P, Q, G)` carries the supplied one-loop vertex `Λ`. Its
  form factors `F₁loop(t, λ)` and `F₂(t, λ)` are the coefficients of the two
  on-shell structures `ū γ u` and `ū iσq u/2`, which are linearly independent
  there (`hIndep`).
* The Breit point `(P_B, Q_B)` is the Breit frame of a static magnetic field.
  The vertex direction is a spatial vector-potential amplitude
  `a̸ = Σ aᵢ γᵢ` with `a·(p + p') = 0`, and the transfer
  `p̸' - p̸ = Σ qⱼ γⱼ` is spatial. The g-factor `gMag(t, λ)` is defined by the
  static current only: it is the coefficient of `ū' (q × a)·J u / (2m)`, where
  `Jₗ` are the spin-½ rotation generators.

The two points are needed. At the Breit point the Gordon identity gives
`m ū a̸ u = ū iσ^{μν}a_μq_ν u/2`, so the two structures coincide and the form
factors cannot be read off there. The current at the Breit point is written
with the form factors `F₁ = 1 + F₁loop + δ` and `F₂` of the vertex point at
the same transfer; this is the Lorentz covariance of the form-factor
decomposition, taken as given. The counterterm is the on-shell subtraction
`δ(λ) = -lim_{t→0⁺} F₁loop(t, λ)`.

Derived. `gMag = 2(F₁ + F₂)` at every `t, λ > 0`. As `t → 0⁺` at fixed `λ > 0`,
`F₁ → 1` and `gMag(t, λ) → 2(1 + F₂(0, λ))`. Removing the photon mass then
gives `(g(λ) - 2)/2 → alpha/(2π)` for the static g-factor
`g(λ) = lim_{t→0⁺} gMag(t, λ)`.

Not covered: deriving the supplied vertex from the QED Feynman rules (Minkowski
`iε` integral, Wick rotation, regularization of the quadratic loop moment),
computing the forward limit of `F₁loop` (a hypothesis), deriving the Lorentz
covariance that carries the form factors from the vertex point to the Breit
point, the factor `e` and the sign convention relating `q × a` to `B`, and the
two-component Pauli reduction. A joint non-vacuity witness is in
`CoelestisTest.QuantumFieldTheory.SchwingerMagneticMomentAssembly`.
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology Matrix

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Schwinger's anomalous magnetic moment from the static coupling. The form
factors are read off the supplied vertex at a kinematic point where the two
on-shell structures are independent. The g-factor is defined by the static
current at a Breit point with the same transfer. With on-shell charge
renormalization, the static g-factor at photon mass `lam` tends to
`2(1 + F₂(0, lam))`, and `(g(lam) - 2)/2 → alpha/(2π)` as `lam → 0⁺`. -/
theorem schwinger_magnetic_moment (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (m alpha : ℝ) (hm : 0 < m)
    (f : ℝ → R →ₗ[ℝ] V) (P Q G : ℝ → R) (p q g : ℝ → Fin 4 → ℝ) (u v d : ℝ → ℝ)
    (fB : ℝ → R →ₗ[ℝ] V) (PB QB : ℝ → R) (pB qB gB : ℝ → Fin 4 → ℝ) (uB vB dB : ℝ → ℝ)
    (gam : ℝ → Fin 3 → R) (a qv : ℝ → Fin 3 → ℝ)
    (Λ : ℝ → ℝ → V) (F₁loop F₂ F₁ gMag : ℝ → ℝ → ℝ) (δ L : ℝ → ℝ)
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
    (hKinB : ∀ t, 0 < t →
      SchwingerOnShellKinematics metric gamma (fB t) (PB t) (QB t)
        (schwingerSpatialSlash (gam t) (a t)) (pB t) (qB t) (gB t) (uB t) (vB t) (dB t) m t)
    (hAnti : ∀ t, 0 < t → ∀ i j, i ≠ j → gam t i * gam t j + gam t j * gam t i = 0)
    (hStatic : ∀ t, 0 < t → PB t - QB t = schwingerSpatialSlash (gam t) (qv t))
    (hBreit : ∀ t, 0 < t → uB t + vB t = 0)
    (hSpinNonzero : ∀ t, 0 < t → fB t (schwingerSpinField (gam t) (qv t ⨯₃ (a t))) ≠ 0)
    (hMagnetic : ∀ t, 0 < t → ∀ lam, 0 < lam →
      fB t (F₁ t lam • schwingerSpatialSlash (gam t) (a t) + (F₂ t lam / m) •
          schwingerPauliStructure (PB t) (QB t) (schwingerSpatialSlash (gam t) (a t))) =
        (gMag t lam / (2 * m)) • fB t (schwingerSpinField (gam t) (qv t ⨯₃ (a t))))
    (hDirac : ∀ t, 0 < t → ∀ lam, 0 < lam → F₁ t lam = 1 + F₁loop t lam + δ lam)
    (hLoopForward : ∀ lam, 0 < lam →
      Tendsto (fun t => F₁loop t lam) (𝓝[>] 0) (𝓝 (L lam)))
    (hSubtract : ∀ lam, 0 < lam → δ lam = -L lam) :
    (∀ t, 0 < t → ∀ lam, 0 < lam → gMag t lam = 2 * (F₁ t lam + F₂ t lam)) ∧
      (∀ lam, 0 < lam → Tendsto (fun t => gMag t lam) (𝓝[>] 0)
        (𝓝 (2 * (1 + schwingerPauliRegIntegral alpha m 0 lam)))) ∧
      Tendsto (fun lam => (limUnder (𝓝[>] 0) (fun t => gMag t lam) - 2) / 2)
        (𝓝[>] 0) (𝓝 (alpha / (2 * Real.pi))) := by
  have hMag : ∀ t, 0 < t → ∀ lam, 0 < lam → gMag t lam = 2 * (F₁ t lam + F₂ t lam) := by
    intro t ht lam hlam
    have hK := hKinB t ht
    exact (schwinger_breit_magnetic_coupling (fB t) (PB t) (QB t) (gam t) (a t) (qv t) m (uB t)
      (vB t) (F₁ t lam) (F₂ t lam) (gMag t lam) hm.ne' (hAnti t ht) hK.hOnP hK.hOnQ hK.hGP
      hK.hGQ (hStatic t ht) (hBreit t ht) (hSpinNonzero t ht) (hMagnetic t ht lam hlam)).2
  have hCharge : ∀ lam, 0 < lam → Tendsto (fun t => F₁ t lam) (𝓝[>] 0) (𝓝 1) :=
    fun lam hlam => (schwinger_on_shell_counterterm (fun t => F₁loop t lam)
      (fun t => F₁ t lam) (L lam) (δ lam) (fun t ht => hDirac t ht lam hlam)
      (hLoopForward lam hlam)).2 (hSubtract lam hlam)
  have hF : ∀ t, 0 < t → ∀ lam, 0 < lam → F₂ t lam = schwingerPauliRegIntegral alpha m t lam := by
    intro t ht lam hlam
    obtain ⟨E, s, J, hV⟩ := hVertex t ht lam hlam
    exact schwinger_supplied_vertex_pauli_form_factor metric gamma (f t) (P t) (Q t) (G t)
      (p t) (q t) (g t) (u t) (v t) (d t) m t lam alpha E s J (Λ t lam) (F₁loop t lam)
      (F₂ t lam) hm ht.le hlam (hKin t ht) hV (hIndep t ht) (hForm t ht lam hlam)
  have hG : ∀ lam, 0 < lam → Tendsto (fun t => gMag t lam) (𝓝[>] 0)
      (𝓝 (2 * (1 + schwingerPauliRegIntegral alpha m 0 lam))) := by
    intro lam hlam
    have hF₂ : Tendsto (fun t => F₂ t lam) (𝓝[>] 0)
        (𝓝 (schwingerPauliRegIntegral alpha m 0 lam)) := by
      refine ((schwinger_pauli_reg_transfer_continuity alpha m lam hm hlam).mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hF t ht lam hlam).symm
    refine (((hCharge lam hlam).add hF₂).const_mul 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hMag t ht lam hlam]
  refine ⟨hMag, hG, ?_⟩
  refine (schwinger_pauli_reg_static_mass_removal alpha m hm).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  rw [(hG lam hlam).limUnder_eq]
  ring

/-!
## Numbered propositions (registration, 2026-12-24)

QF-03.22 is `schwinger_magnetic_moment` above (headline, two-point form). The wrappers below
re-expose QF-03.1–QF-03.21 unchanged from their component modules; QF-03.18
`schwingerMoment_static_g_factor` is the second headline. QF-03.6 and QF-03.10 take the joint
charge limit on an unconstrained `F₁` as a hypothesis (key step assumed) and are not headlines.
-/

/-- QF-03.1. Symmetric loop integration of the one-loop vertex numerator leaves `E(1)` times the contracted numerator plus a `γ^μ` term. Re-exposes `schwinger_loop_numerator_integral`. -/
theorem schwingerMoment_loop_numerator_integral (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v m x y s : ℝ)
    (E : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (J : V)
    (hMetricSq : ∀ i, metric i * metric i = 1)
    (hUnit : qedGammaSandwich metric gamma 1 = (4 : ℝ) • (1 : R))
    (hP : ∀ i, gamma i * P + P * gamma i = (2 * p i) • (1 : R))
    (hQ : ∀ i, gamma i * Q + Q * gamma i = (2 * q i) • (1 : R))
    (hG : ∀ i, gamma i * G + G * gamma i = (2 * g i) • (1 : R))
    (hPc : ∑ i, (metric i * p i) • gamma i = P)
    (hQc : ∑ i, (metric i * q i) • gamma i = Q)
    (hGc : ∑ i, (metric i * g i) • gamma i = G)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R))
    (hOdd : ∀ i, E (MvPolynomial.X i) = 0)
    (hEven : ∀ i j, E (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * s else 0)
    (hJ : IsSchwingerWeakLoopIntegral E
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m x y k)) J) :
    J = E 1 • f (schwingerContractedNumerator P Q G u v m x y) + (4 * s) • f G := by
  exact schwinger_loop_numerator_integral metric gamma f P Q G p q g u v m x y s E J hMetricSq hUnit hP hQ hG hPc hQc hGc hGP hGQ hOdd hEven hJ

/-- QF-03.2. Loop-momentum terms do not reach the on-shell Pauli coefficient. Re-exposes `schwinger_loop_pauli_coefficient`. -/
theorem schwingerMoment_loop_pauli_coefficient (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v d m x y sxy syx : ℝ)
    (Exy Eyx : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (Jxy Jyx : V)
    (hMetricSq : ∀ i, metric i * metric i = 1)
    (hUnit : qedGammaSandwich metric gamma 1 = (4 : ℝ) • (1 : R))
    (hP : ∀ i, gamma i * P + P * gamma i = (2 * p i) • (1 : R))
    (hQ : ∀ i, gamma i * Q + Q * gamma i = (2 * q i) • (1 : R))
    (hG : ∀ i, gamma i * G + G * gamma i = (2 * g i) • (1 : R))
    (hPc : ∑ i, (metric i * p i) • gamma i = P)
    (hQc : ∑ i, (metric i * q i) • gamma i = Q)
    (hGc : ∑ i, (metric i * g i) • gamma i = G)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R))
    (hPQ : Q * P + P * Q = (2 * d) • (1 : R))
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hOddXY : ∀ i, Exy (MvPolynomial.X i) = 0)
    (hEvenXY : ∀ i j, Exy (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * sxy else 0)
    (hOddYX : ∀ i, Eyx (MvPolynomial.X i) = 0)
    (hEvenYX : ∀ i j, Eyx (MvPolynomial.X i * MvPolynomial.X j) =
      if i = j then metric i * syx else 0)
    (hSameNorm : Eyx 1 = Exy 1)
    (hJxy : IsSchwingerWeakLoopIntegral Exy
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m x y k)) Jxy)
    (hJyx : IsSchwingerWeakLoopIntegral Eyx
      (fun k => f (schwingerLoopNumerator metric gamma P Q G m y x k)) Jyx) :
    let a := x + y
    (1 / 2 : ℝ) • (Jxy + Jyx) =
      (Exy 1 * (4 * d * (1 - x) * (1 - y) - 2 * m ^ 2 * (a ^ 2 + 2 * x * y)) +
          2 * (sxy + syx)) • f G -
        (Exy 1 * (4 * m * a * (1 - a))) • f (schwingerPauliStructure P Q G) := by
  exact schwinger_loop_pauli_coefficient metric gamma f P Q G p q g u v d m x y sxy syx Exy Eyx Jxy Jyx hMetricSq hUnit hP hQ hG hPc hQc hGc hGP hGQ hPQ hOnP hOnQ hOddXY hEvenXY hOddYX hEvenYX hSameNorm hJxy hJyx

/-- QF-03.3. Factorization of the spacelike-transfer Pauli parameter integral. Re-exposes `schwinger_pauli_transfer_integral_eq`. -/
theorem schwingerMoment_pauli_transfer_integral_eq (alpha m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    schwingerPauliTransferIntegral alpha m t =
      alpha / (2 * Real.pi) * ∫ s in (0 : ℝ)..1, m ^ 2 / (m ^ 2 + s * (1 - s) * t) := by
  exact schwinger_pauli_transfer_integral_eq alpha m t hm ht

/-- QF-03.4. Zero-transfer limit of the Pauli parameter integral is `α/(2π)`. Re-exposes `schwinger_pauli_transfer_limit`. -/
theorem schwingerMoment_pauli_transfer_limit (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (schwingerPauliTransferIntegral alpha m) (𝓝[≥] 0) (𝓝 (alpha / (2 * Real.pi))) := by
  exact schwinger_pauli_transfer_limit alpha m hm

/-- QF-03.5. Pauli form factor of the supplied Feynman-parameterized Euclidean vertex with photon mass: `F₂` is the regulated integral. Re-exposes `schwinger_supplied_vertex_pauli_form_factor`. -/
theorem schwingerMoment_supplied_vertex_pauli_form_factor (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v d m t lam alpha : ℝ)
    (E : ℝ → ℝ → MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (s : ℝ → ℝ → ℝ) (J : ℝ → ℝ → V)
    (Λ : V) (F₁ F₂ : ℝ)
    (hm : 0 < m) (ht : 0 ≤ t) (hlam : 0 < lam)
    (hKin : SchwingerOnShellKinematics metric gamma f P Q G p q g u v d m t)
    (hVertex : SchwingerSuppliedVertex metric gamma f P Q G m t lam alpha E s J Λ)
    (hIndep : LinearIndependent ℝ ![f G, f (schwingerPauliStructure P Q G)])
    (hForm : Λ = F₁ • f G + (F₂ / m) • f (schwingerPauliStructure P Q G)) :
    F₂ = schwingerPauliRegIntegral alpha m t lam := by
  exact schwinger_supplied_vertex_pauli_form_factor metric gamma f P Q G p q g u v d m t lam alpha E s J Λ F₁ F₂ hm ht hlam hKin hVertex hIndep hForm

/-- QF-03.6. Iterated and joint limits `(g−2)/2 → α/(2π)` from the supplied vertex (key step assumed: joint charge limit on an unconstrained `F₁`; see `schwingerMoment_static_g_factor` and `schwinger_magnetic_moment` for the renormalized versions). Re-exposes `schwinger_anomalous_magnetic_moment`. -/
theorem schwingerMoment_anomalous_magnetic_moment (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (m alpha : ℝ) (hm : 0 < m)
    (f : ℝ → R →ₗ[ℝ] V) (P Q G : ℝ → R) (p q g : ℝ → Fin 4 → ℝ) (u v d : ℝ → ℝ)
    (Λ : ℝ → ℝ → V) (F₁loop F₂ Fcharge : ℝ → ℝ → ℝ)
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
    (hCharge : Tendsto (fun p : ℝ × ℝ => Fcharge p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 1)) :
    (∀ t, 0 < t → Tendsto (F₂ t) (𝓝[>] 0) (𝓝 (schwingerPauliTransferIntegral alpha m t))) ∧
      Tendsto (schwingerPauliTransferIntegral alpha m) (𝓝[>] 0)
        (𝓝 (alpha / (2 * Real.pi))) ∧
      Tendsto (fun p : ℝ × ℝ => F₂ p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
        (𝓝 (alpha / (2 * Real.pi))) ∧
      Tendsto (fun p : ℝ × ℝ => (2 * (Fcharge p.1 p.2 + F₂ p.1 p.2) - 2) / 2)
        ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (alpha / (2 * Real.pi))) := by
  exact schwinger_anomalous_magnetic_moment metric gamma m alpha hm f P Q G p q g u v d Λ F₁loop F₂ Fcharge hKin hVertex hIndep hForm hCharge

/-- QF-03.7. Gordon identity for on-shell matrix elements. Re-exposes `schwinger_gordon_identity`. -/
theorem schwingerMoment_gordon_identity (f : R →ₗ[ℝ] V) (P Q G : R) (m u v : ℝ)
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R)) :
    m • f G = ((u + v) / 2) • f 1 + f (schwingerPauliStructure P Q G) := by
  exact schwinger_gordon_identity f P Q G m u v hOnP hOnQ hGP hGQ

/-- QF-03.8. Spin-coupling coefficient of the on-shell vertex is `F₁ + F₂`. Re-exposes `schwinger_spin_coupling_coefficient`. -/
theorem schwingerMoment_spin_coupling_coefficient (f : R →ₗ[ℝ] V) (P Q G : R)
    (m u v F₁ F₂ cConv cSpin : ℝ) (hm : m ≠ 0)
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hGP : G * P + P * G = (2 * u) • (1 : R))
    (hGQ : G * Q + Q * G = (2 * v) • (1 : R))
    (hIndep : LinearIndependent ℝ ![f 1, f (schwingerPauliStructure P Q G)])
    (hDecomp : f (F₁ • G + (F₂ / m) • schwingerPauliStructure P Q G) =
      cConv • f 1 + (cSpin / m) • f (schwingerPauliStructure P Q G)) :
    cSpin = F₁ + F₂ ∧ cConv = F₁ * (u + v) / (2 * m) := by
  exact schwinger_spin_coupling_coefficient f P Q G m u v F₁ F₂ cConv cSpin hm hOnP hOnQ hGP hGQ hIndep hDecomp

/-- QF-03.9. The Feynman-parameter denominator `Δ_λ` is the square of the loop shift plus the photon-mass term. Re-exposes `schwinger_shift_square`. -/
theorem schwingerMoment_shift_square (P Q : R) (m d t lam x y : ℝ)
    (hPP : P * P = (m ^ 2) • (1 : R)) (hQQ : Q * Q = (m ^ 2) • (1 : R))
    (hPQ : Q * P + P * Q = (2 * d) • (1 : R))
    (hTransfer : 2 * d = 2 * m ^ 2 + t) :
    (x • P + y • Q) * (x • P + y • Q) + ((1 - x - y) * lam ^ 2) • (1 : R) =
        schwingerVertexDenominator m t lam x y • (1 : R) ∧
      (1 - x) • P - y • Q = P - (x • P + y • Q) ∧
      (1 - y) • Q - x • P = Q - (x • P + y • Q) := by
  exact schwinger_shift_square P Q m d t lam x y hPP hQQ hPQ hTransfer

/-- QF-03.10. Joint g-factor limit `(g−2)/2 → α/(2π)` with `g` twice the spin coupling (key step assumed: joint charge limit on an unconstrained `F₁`; see `schwingerMoment_static_g_factor` and `schwinger_magnetic_moment` for the renormalized versions). Re-exposes `schwinger_g_factor`. -/
theorem schwingerMoment_g_factor (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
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
  exact schwinger_g_factor metric gamma m alpha hm f P Q G p q g u v d Λ F₁loop F₂ F₁ cConv cSpin hKin hVertex hIndep hForm hSpinIndep hSpin hCharge

open MeasureTheory in
/-- QF-03.11. Regulated Pauli integral at zero photon mass is the massless-photon integral. Re-exposes `schwinger_pauli_reg_integral_zero_mass`. -/
theorem schwingerMoment_pauli_reg_integral_zero_mass (alpha m t : ℝ) :
    schwingerPauliRegIntegral alpha m t 0 = schwingerPauliTransferIntegral alpha m t := by
  exact schwinger_pauli_reg_integral_zero_mass alpha m t

open MeasureTheory in
/-- QF-03.12. Regulated Pauli integral at zero transfer is QF-122's double integral. Re-exposes `schwinger_pauli_reg_integral_zero_transfer`. -/
theorem schwingerMoment_pauli_reg_integral_zero_transfer (alpha m lam : ℝ) :
    schwingerPauliRegIntegral alpha m 0 lam =
      alpha / Real.pi * (∫ z in (0 : ℝ)..1, ∫ _ in (0 : ℝ)..(1 - z),
        (m ^ 2 * (1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + z * lam ^ 2)) := by
  exact schwinger_pauli_reg_integral_zero_transfer alpha m lam

open MeasureTheory in
/-- QF-03.13. Photon-mass removal at fixed spacelike transfer (infrared finiteness of `F₂`). Re-exposes `schwinger_pauli_reg_photon_mass_removal`. -/
theorem schwingerMoment_pauli_reg_photon_mass_removal (alpha m t : ℝ) (hm : 0 < m) (ht : 0 ≤ t) :
    Tendsto (schwingerPauliRegIntegral alpha m t) (𝓝[>] 0)
      (𝓝 (schwingerPauliTransferIntegral alpha m t)) := by
  exact schwinger_pauli_reg_photon_mass_removal alpha m t hm ht

open MeasureTheory in
/-- QF-03.14. Joint limit `(t, λ) → (0⁺, 0⁺)` of the regulated Pauli integral is `α/(2π)`. Re-exposes `schwinger_pauli_reg_joint_limit`. -/
theorem schwingerMoment_pauli_reg_joint_limit (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (fun p : ℝ × ℝ => schwingerPauliRegIntegral alpha m p.1 p.2)
      ((𝓝[≥] 0) ×ˢ (𝓝[>] 0)) (𝓝 (alpha / (2 * Real.pi))) := by
  exact schwinger_pauli_reg_joint_limit alpha m hm

open MeasureTheory in
/-- QF-03.15. Regulated Pauli integral is continuous in the transfer at fixed photon mass. Re-exposes `schwinger_pauli_reg_transfer_continuity`. -/
theorem schwingerMoment_pauli_reg_transfer_continuity (alpha m lam : ℝ) (hm : 0 < m)
    (hlam : 0 < lam) :
    Tendsto (fun t => schwingerPauliRegIntegral alpha m t lam) (𝓝[≥] 0)
      (𝓝 (schwingerPauliRegIntegral alpha m 0 lam)) := by
  exact schwinger_pauli_reg_transfer_continuity alpha m lam hm hlam

open MeasureTheory in
/-- QF-03.16. Static order: zero-transfer regulated Pauli integral `→ α/(2π)` as `λ → 0⁺`. Re-exposes `schwinger_pauli_reg_static_mass_removal`. -/
theorem schwingerMoment_pauli_reg_static_mass_removal (alpha m : ℝ) (hm : 0 < m) :
    Tendsto (fun lam => schwingerPauliRegIntegral alpha m 0 lam) (𝓝[>] 0)
      (𝓝 (alpha / (2 * Real.pi))) := by
  exact schwinger_pauli_reg_static_mass_removal alpha m hm

/-- QF-03.17. On-shell subtraction is the unique counterterm giving `F₁(0⁺) = 1`. Re-exposes `schwinger_on_shell_counterterm`. -/
theorem schwingerMoment_on_shell_counterterm (F₁loop F₁ : ℝ → ℝ) (L δ : ℝ)
    (hDirac : ∀ t, 0 < t → F₁ t = 1 + F₁loop t + δ)
    (hLoopForward : Tendsto F₁loop (𝓝[>] 0) (𝓝 L)) :
    Tendsto F₁ (𝓝[>] 0) (𝓝 1) ↔ δ = -L := by
  exact schwinger_on_shell_counterterm F₁loop F₁ L δ hDirac hLoopForward

/-- QF-03.18. Static g-factor with on-shell charge renormalization: `(g(λ)−2)/2 → α/(2π)`, with `g` twice the spin coefficient by definition. Re-exposes `schwinger_static_g_factor`. -/
theorem schwingerMoment_static_g_factor (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (m alpha : ℝ) (hm : 0 < m)
    (f : ℝ → R →ₗ[ℝ] V) (P Q G : ℝ → R) (p q g : ℝ → Fin 4 → ℝ) (u v d : ℝ → ℝ)
    (Λ : ℝ → ℝ → V) (F₁loop F₂ F₁ cConv cSpin : ℝ → ℝ → ℝ) (δ L : ℝ → ℝ)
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
    (hDirac : ∀ t, 0 < t → ∀ lam, 0 < lam → F₁ t lam = 1 + F₁loop t lam + δ lam)
    (hLoopForward : ∀ lam, 0 < lam →
      Tendsto (fun t => F₁loop t lam) (𝓝[>] 0) (𝓝 (L lam)))
    (hSubtract : ∀ lam, 0 < lam → δ lam = -L lam) :
    (∀ lam, 0 < lam → Tendsto (fun t => F₁ t lam) (𝓝[>] 0) (𝓝 1)) ∧
      (∀ lam, 0 < lam → Tendsto (fun t => F₂ t lam) (𝓝[>] 0)
        (𝓝 (schwingerPauliRegIntegral alpha m 0 lam))) ∧
      (∀ lam, 0 < lam → Tendsto (fun t => 2 * cSpin t lam) (𝓝[>] 0)
        (𝓝 (2 * (1 + schwingerPauliRegIntegral alpha m 0 lam)))) ∧
      Tendsto (fun lam => (limUnder (𝓝[>] 0) (fun t => 2 * cSpin t lam) - 2) / 2)
        (𝓝[>] 0) (𝓝 (alpha / (2 * Real.pi))) := by
  exact schwinger_static_g_factor metric gamma m alpha hm f P Q G p q g u v d Λ F₁loop F₂ F₁ cConv cSpin δ L hKin hVertex hIndep hForm hSpinIndep hSpin hDirac hLoopForward hSubtract

/-- QF-03.19. Commutator of spatial slashes is `4 (a×q)·J`. Re-exposes `schwinger_spatial_commutator_cross`. -/
theorem schwingerMoment_spatial_commutator_cross (gam : Fin 3 → R) (a q : Fin 3 → ℝ)
    (hAnti : ∀ i j, i ≠ j → gam i * gam j + gam j * gam i = 0) :
    schwingerSpatialSlash gam a * schwingerSpatialSlash gam q -
        schwingerSpatialSlash gam q * schwingerSpatialSlash gam a =
      (4 : ℝ) • schwingerSpinField gam (a ⨯₃ q) := by
  exact schwinger_spatial_commutator_cross gam a q hAnti

/-- QF-03.20. Rotation generators of a spatial Clifford triple form spin ½. Re-exposes `schwinger_spin_generator_algebra`. -/
theorem schwingerMoment_spin_generator_algebra (gam : Fin 3 → R) (s : ℝ)
    (hAnti : ∀ i j, i ≠ j → gam i * gam j + gam j * gam i = 0)
    (hSq : ∀ i, gam i * gam i = s • (1 : R)) (hs : s * s = 1) :
    let J := schwingerSpinGenerator gam
    J 0 * J 1 - J 1 * J 0 = (-s) • J 2 ∧
      J 1 * J 2 - J 2 * J 1 = (-s) • J 0 ∧
      J 2 * J 0 - J 0 * J 2 = (-s) • J 1 ∧
      J 0 * J 0 + J 1 * J 1 + J 2 * J 2 = (-(3 / 4) : ℝ) • (1 : R) := by
  exact schwinger_spin_generator_algebra gam s hAnti hSq hs

/-- QF-03.21. Breit-frame static magnetic coupling: `g = 2(F₁+F₂)`. Re-exposes `schwinger_breit_magnetic_coupling`. -/
theorem schwingerMoment_breit_magnetic_coupling (f : R →ₗ[ℝ] V) (P Q : R) (gam : Fin 3 → R)
    (a q : Fin 3 → ℝ) (m u v F₁ F₂ gMag : ℝ) (hm : m ≠ 0)
    (hAnti : ∀ i j, i ≠ j → gam i * gam j + gam j * gam i = 0)
    (hOnP : ∀ X : R, f (P * X) = m • f X)
    (hOnQ : ∀ X : R, f (X * Q) = m • f X)
    (hGP : schwingerSpatialSlash gam a * P + P * schwingerSpatialSlash gam a = (2 * u) • (1 : R))
    (hGQ : schwingerSpatialSlash gam a * Q + Q * schwingerSpatialSlash gam a = (2 * v) • (1 : R))
    (hStatic : P - Q = schwingerSpatialSlash gam q)
    (hBreit : u + v = 0)
    (hSpinNonzero : f (schwingerSpinField gam (q ⨯₃ a)) ≠ 0)
    (hMagnetic : f (F₁ • schwingerSpatialSlash gam a +
        (F₂ / m) • schwingerPauliStructure P Q (schwingerSpatialSlash gam a)) =
      (gMag / (2 * m)) • f (schwingerSpinField gam (q ⨯₃ a))) :
    f (F₁ • schwingerSpatialSlash gam a +
        (F₂ / m) • schwingerPauliStructure P Q (schwingerSpatialSlash gam a)) =
      ((F₁ + F₂) / m) • f (schwingerSpinField gam (q ⨯₃ a)) ∧
      gMag = 2 * (F₁ + F₂) := by
  exact schwinger_breit_magnetic_coupling f P Q gam a q m u v F₁ F₂ gMag hm hAnti hOnP hOnQ hGP hGQ hStatic hBreit hSpinNonzero hMagnetic

end Coelestis.QuantumFieldTheory
