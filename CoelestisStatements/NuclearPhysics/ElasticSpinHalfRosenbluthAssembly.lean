import CoelestisStatements.NuclearPhysics.ElasticSpinHalfTargetTensor

/-!
# NP-21 · The laboratory Rosenbluth limit from actual lepton and target spin sums

The lepton and target spin products are contracted in a Lorentz basis with
one index raised on each target slot. The physical spin-half target uses the
transverse Sachs tensor with longitudinal term `−q⊗q`. Only its contraction
enters the laboratory cross section. The result uses physical spinors at the
elastic momenta and the established radial phase-space shell limit, including
the backward endpoint.

The model supplies the one-photon Born prefactor, real Dirac and Pauli form
factors at the chosen transfer, and the conventional invariant incident flux
`4√((k·p)² − k²p²)`, which reduces to `4ME` in the laboratory. The phase-space
regularization is the existing radial energy box. Catalogue: NP-21.
Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Filter Coelestis.ParticlePhysics
open scoped Lorentz.Vector Topology

namespace Coelestis.NuclearPhysics

/-- Spin average of the contracted one-photon currents, before the propagator and
flux factors. Each incoming spin is averaged, each outgoing spin is summed. -/
noncomputable def elasticSpinHalfBornNumerator (M F₁ F₂ : ℝ)
    (k k' p p' : Lorentz.Vector) (U V S T : Matrix (Fin 4) (Fin 2) ℂ) : ℂ :=
  ∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
    elasticTargetSpinAverage M F₁ F₂ p p'
      (minkowskiMatrix μ μ • Lorentz.Vector.basis μ)
      (minkowskiMatrix ν ν • Lorentz.Vector.basis ν) S T *
    elasticLeptonSpinAverage U V (Lorentz.Vector.basis μ) (Lorentz.Vector.basis ν)

/-- Standard invariant flux in the relativistic plane-wave convention. -/
noncomputable def elasticIncidentFlux (k p : Lorentz.Vector) : ℝ :=
  4 * Real.sqrt (⟪k, p⟫ₘ ^ 2 - ⟪k, k⟫ₘ * ⟪p, p⟫ₘ)

/-- The physical finite spin product has the trace contraction of the transverse
Sachs tensor. Here `p, p′` are the target momenta, and each pair of spin bases is
in the same chiral representation. -/
theorem elastic_spin_half_born_numerator_eq_trace (M F₁ F₂ : ℝ)
    (k k' p p' : Lorentz.Vector) (U V S T : Matrix (Fin 4) (Fin 2) ℂ) (hM : 0 < M)
    (hp : ⟪p, p⟫ₘ = M ^ 2) (hp' : ⟪p', p'⟫ₘ = M ^ 2)
    (hQ : ⟪p' - p, p' - p⟫ₘ ≤ 0)
    (hU : PartonMasslessSpinPair k U) (hV : PartonMasslessSpinPair k' V)
    (hS : ElasticMassiveSpinPair M p S) (hT : ElasticMassiveSpinPair M p' T) :
    let J := p + p'
    let q := p' - p
    let Qsq := -⟪q, q⟫ₘ
    let τ : ℝ := Qsq / (4 * M ^ 2)
    let GE : ℝ := F₁ - τ * F₂
    let GM : ℝ := F₁ + F₂
    let A : ℝ := (GE ^ 2 + τ * GM ^ 2) / (1 + τ)
    elasticSpinHalfBornNumerator M F₁ F₂ k k' p p' U V S T =
      (A : ℂ) * elasticLeptonTrace k k' J J -
        (GM : ℂ) ^ 2 * (elasticLeptonTrace k k' q q +
          (Qsq : ℂ) * elasticLeptonMetricTrace k k') := by
  sorry

/-- The massless laboratory lepton and massive target admit physical spin bases whose
contracted Born numerator and invariant incident flux give the Rosenbluth limit. -/
theorem rosenbluth_spin_half_cross_section_of_spin_sums (α M E s F₁ F₂ : ℝ)
    (hM : 0 < M) (hE : 0 < E) (hs0 : 0 < s) (hs1 : s ≤ 1) :
    let E' := E / (1 + 2 * E * s / M)
    let k := labBeamMomentum E
    let k' := labScatteredMomentum s E'
    let p := labTargetMomentum M
    let p' := k + p - k'
    let τ : ℝ := ⟪k, k'⟫ₘ / (2 * M ^ 2)
    let GE : ℝ := F₁ - τ * F₂
    let GM : ℝ := F₁ + F₂
    let A : ℝ := (GE ^ 2 + τ * GM ^ 2) / (1 + τ)
    let K := α ^ 2 / (4 * E ^ 2 * s ^ 2) * (E' / E)
    ∃ U V S T : Matrix (Fin 4) (Fin 2) ℂ,
      PartonMasslessSpinPair k U ∧ PartonMasslessSpinPair k' V ∧
      ElasticMassiveSpinPair M p S ∧ ElasticMassiveSpinPair M p' T ∧
        Tendsto (fun ε => (4 * Real.pi * α) ^ 2 / (2 * ⟪k, k'⟫ₘ) ^ 2 *
            (elasticSpinHalfBornNumerator M F₁ F₂ k k' p p' U V S T).re /
              elasticIncidentFlux k p * labPhaseSpaceBox M E s ε) (𝓝[>] 0)
          (𝓝 (K * ((1 - s) * A + 2 * τ * s * GM ^ 2))) := by
  sorry

end Coelestis.NuclearPhysics
