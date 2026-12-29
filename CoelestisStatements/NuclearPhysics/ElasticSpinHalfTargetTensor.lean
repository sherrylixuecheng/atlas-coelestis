import CoelestisStatements.NuclearPhysics.ElasticMassiveSpinor
import CoelestisStatements.QuantumFieldTheory.SchwingerGordonMoment

/-!
# NP-21 · The conserved spin-half target tensor from the Dirac–Pauli current

Use future massive external target spinors at both momenta, the real Dirac and
Pauli form factors at a fixed spacelike transfer, and the one-photon vertex.
The Gordon identity rewrites the vertex as
`G_M X̸ − F₂ ⟪p+p′,X⟫ₘ/(2M)` between the spinors. Summing over outgoing
spins and averaging over incoming spins, the physical spin completeness
identities and the Clifford traces give the transverse Sachs tensor.

The longitudinal term has sign `−q⊗q` in signature (+,−,−,−) when
`Q² = −q²`; the metric term is `−Q² g`. The older laboratory contraction
uses `+q⊗q`, which gives the same contraction with the transverse
massless lepton tensor. Form factors remain external data.

Catalogue: NP-21. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Fermion.Dirac Coelestis.ParticlePhysics Coelestis.QuantumFieldTheory
open scoped Lorentz.Vector Matrix

namespace Coelestis.NuclearPhysics

/-- Dirac–Pauli current contracted with a real test vector, as a matrix in outgoing and
incoming target spins. The momentum transfer is `p′ − p`. -/
noncomputable def elasticTargetCurrent (M F₁ F₂ : ℝ) (p p' X : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  Vᴴ * G * (F₁ • partonSlash X + (F₂ / M) •
    schwingerPauliStructure (partonSlash p') (partonSlash p) (partonSlash X)) * U

/-- Target tensor contracted with test vectors `X, Y`, as a complex spin product with
the average over the two incoming states. -/
noncomputable def elasticTargetSpinAverage (M F₁ F₂ : ℝ) (p p' X Y : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ s, ∑ t, elasticTargetCurrent M F₁ F₂ p p' X U V t s *
    star (elasticTargetCurrent M F₁ F₂ p p' Y U V t s)

/-- The on-shell Dirac–Pauli current equals the Gordon current with magnetic coefficient
`F₁+F₂` and scalar coefficient `−F₂ (p+p′)·X/(2M)`. -/
theorem elastic_target_current_gordon (M F₁ F₂ : ℝ) (p p' X : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) (hM : 0 < M)
    (hU : ElasticMassiveSpinPair M p U) (hV : ElasticMassiveSpinPair M p' V) :
    let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
    elasticTargetCurrent M F₁ F₂ p p' X U V =
      Vᴴ * G * ((F₁ + F₂) • partonSlash X -
        (F₂ * ⟪p + p', X⟫ₘ / (2 * M)) • 1) * U := by
  sorry

/-- The physical target spin average is the transverse Sachs tensor for two equal-mass
on-shell momenta. Contraction with arbitrary real `X, Y` determines its components. -/
theorem elastic_target_spin_average_eq_sachs (M F₁ F₂ : ℝ)
    (p p' X Y : Lorentz.Vector) (U V : Matrix (Fin 4) (Fin 2) ℂ) (hM : 0 < M)
    (hp : ⟪p, p⟫ₘ = M ^ 2) (hp' : ⟪p', p'⟫ₘ = M ^ 2)
    (hQ : ⟪p' - p, p' - p⟫ₘ ≤ 0)
    (hU : ElasticMassiveSpinPair M p U) (hV : ElasticMassiveSpinPair M p' V) :
    let J := p + p'
    let q := p' - p
    let Qsq := -⟪q, q⟫ₘ
    let τ := Qsq / (4 * M ^ 2)
    let GE := F₁ - τ * F₂
    let GM := F₁ + F₂
    let A := (GE ^ 2 + τ * GM ^ 2) / (1 + τ)
    elasticTargetSpinAverage M F₁ F₂ p p' X Y U V =
      ((A * ⟪J, X⟫ₘ * ⟪J, Y⟫ₘ -
        GM ^ 2 * (⟪q, X⟫ₘ * ⟪q, Y⟫ₘ + Qsq * ⟪X, Y⟫ₘ) : ℝ) : ℂ) := by
  sorry

/-- The older longitudinal-sign representative and the conserved spin-half tensor have
identical contractions with the massless elastic lepton tensor. -/
theorem elastic_transverse_target_contraction_eq_lab (k k' J : Lorentz.Vector)
    (A GM : ℝ) (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) :
    let q := k - k'
    let Qsq := ((2 * ⟪k, k'⟫ₘ : ℝ) : ℂ)
    (A : ℂ) * elasticLeptonTrace k k' J J -
        (GM : ℂ) ^ 2 * (elasticLeptonTrace k k' q q + Qsq * elasticLeptonMetricTrace k k') =
      (A : ℂ) * elasticLeptonTrace k k' J J +
        (GM : ℂ) ^ 2 * (elasticLeptonTrace k k' q q - Qsq * elasticLeptonMetricTrace k k') := by
  sorry

end Coelestis.NuclearPhysics
