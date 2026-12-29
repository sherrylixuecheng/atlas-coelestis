import Coelestis.NuclearPhysics.ElasticSpinHalfTargetTensor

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

private theorem elastic_slash_basis_sum (r : Lorentz.Vector) :
    partonSlash r = ∑ μ, (r μ : ℂ) • partonSlash (Lorentz.Vector.basis μ) := by
  have hRep : ∑ μ, r μ • Lorentz.Vector.basis μ = r := by
    simpa only [Lorentz.Vector.basis_repr_apply] using Lorentz.Vector.basis.sum_repr r
  calc
    _ = partonSlash (∑ μ, r μ • Lorentz.Vector.basis μ) := congrArg partonSlash hRep.symm
    _ = _ := by
      simp only [partonSlash, map_sum, map_smul]
      apply Finset.sum_congr rfl
      intro μ _
      rw [Complex.coe_smul]
      exact (LinearMap.toMatrix Fermion.Dirac.chiralBasis
        Fermion.Dirac.chiralBasis).toLinearMap.map_smul_of_tower _ _

private theorem elastic_lepton_trace_basis_square (k k' r : Lorentz.Vector) :
    (∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
      (r μ : ℂ) * (r ν : ℂ) *
        elasticLeptonTrace k k' (Lorentz.Vector.basis μ) (Lorentz.Vector.basis ν)) =
      elasticLeptonTrace k k' r r := by
  let g (μ : Fin 1 ⊕ Fin 3) := partonSlash (Lorentz.Vector.basis μ)
  have hExpand : partonSlash k' * partonSlash r * partonSlash k * partonSlash r =
      ∑ μ, ∑ ν, (r μ : ℂ) • ((r ν : ℂ) • (partonSlash k' * g μ * partonSlash k * g ν)) := by
    calc
      _ = (∑ μ, partonSlash k' * ((r μ : ℂ) • g μ)) * partonSlash k * partonSlash r := by
        rw [← Finset.mul_sum]
        exact congrArg (fun A => partonSlash k' * A * partonSlash k * partonSlash r)
          (elastic_slash_basis_sum r)
      _ = ∑ μ, (partonSlash k' * ((r μ : ℂ) • g μ) * partonSlash k) * partonSlash r := by
        simp only [Finset.sum_mul]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro μ _
        rw [elastic_slash_basis_sum r, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro ν _
        simp only [g, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm]
  unfold elasticLeptonTrace
  rw [hExpand]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  apply Finset.sum_congr rfl
  intro ν _
  dsimp only [g]
  ring

private theorem elastic_minkowski_raised_basis (r : Lorentz.Vector) (μ : Fin 1 ⊕ Fin 3) :
    ⟪r, minkowskiMatrix μ μ • Lorentz.Vector.basis μ⟫ₘ = r μ := by
  rw [map_smul, Lorentz.Vector.minkowskiProduct_basis_right]
  fin_cases μ <;> simp

private theorem elastic_minkowski_raised_basis_pair (μ ν : Fin 1 ⊕ Fin 3) :
    ⟪minkowskiMatrix μ μ • Lorentz.Vector.basis μ,
      minkowskiMatrix ν ν • Lorentz.Vector.basis ν⟫ₘ = minkowskiMatrix μ ν := by
  rw [elastic_minkowski_raised_basis, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]
  by_cases h : μ = ν
  · subst ν
    simp
  · simp [h, Ne.symm h, minkowskiMatrix.off_diag_zero h]

private theorem elastic_lepton_trace_full_metric (k k' : Lorentz.Vector) :
    (∑ μ : Fin 1 ⊕ Fin 3, ∑ ν : Fin 1 ⊕ Fin 3,
      (minkowskiMatrix μ ν : ℂ) *
        elasticLeptonTrace k k' (Lorentz.Vector.basis μ) (Lorentz.Vector.basis ν)) =
      elasticLeptonMetricTrace k k' := by
  unfold elasticLeptonMetricTrace
  apply Finset.sum_congr rfl
  intro μ _
  rw [Finset.sum_eq_single μ]
  · intro ν _ h
    rw [minkowskiMatrix.off_diag_zero h.symm, Complex.ofReal_zero, zero_mul]
  · simp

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
  intro J q Qsq τ GE GM A
  let base := Lorentz.Vector.basis (d := 3)
  let raised (μ : Fin 1 ⊕ Fin 3) := minkowskiMatrix μ μ • base μ
  let L (μ ν : Fin 1 ⊕ Fin 3) := elasticLeptonTrace k k' (base μ) (base ν)
  have hTerm (μ ν : Fin 1 ⊕ Fin 3) :
      elasticTargetSpinAverage M F₁ F₂ p p' (raised μ) (raised ν) S T *
        elasticLeptonSpinAverage U V (base μ) (base ν) =
      (A : ℂ) * ((J μ : ℂ) * (J ν : ℂ) * L μ ν) -
        (GM : ℂ) ^ 2 * ((q μ : ℂ) * (q ν : ℂ) * L μ ν +
          (Qsq : ℂ) * (((minkowskiMatrix μ ν : ℝ) : ℂ) * L μ ν)) := by
    rw [elastic_target_spin_average_eq_sachs M F₁ F₂ p p' _ _ S T hM hp hp' hQ hS hT,
      elastic_lepton_spin_average_eq_trace k k' _ _ U V hU hV]
    change ((A * ⟪J, raised μ⟫ₘ * ⟪J, raised ν⟫ₘ -
      GM ^ 2 * (⟪q, raised μ⟫ₘ * ⟪q, raised ν⟫ₘ + Qsq * ⟪raised μ, raised ν⟫ₘ) : ℝ) : ℂ) *
      L μ ν = _
    dsimp only [raised, base]
    rw [elastic_minkowski_raised_basis_pair]
    simp only [elastic_minkowski_raised_basis]
    push_cast
    ring
  change (∑ μ, ∑ ν, elasticTargetSpinAverage M F₁ F₂ p p' (raised μ) (raised ν) S T *
    elasticLeptonSpinAverage U V (base μ) (base ν)) = _
  simp_rw [hTerm, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]
  have hJ : (∑ μ, ∑ ν, (J μ : ℂ) * (J ν : ℂ) * L μ ν) =
      elasticLeptonTrace k k' J J := elastic_lepton_trace_basis_square k k' J
  have hq : (∑ μ, ∑ ν, (q μ : ℂ) * (q ν : ℂ) * L μ ν) =
      elasticLeptonTrace k k' q q := elastic_lepton_trace_basis_square k k' q
  have hMetric : (∑ μ, ∑ ν, (minkowskiMatrix μ ν : ℂ) * L μ ν) =
      elasticLeptonMetricTrace k k' := elastic_lepton_trace_full_metric k k'
  rw [hJ, hq, hMetric]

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
  intro E' k k' p p' τ GE GM A K
  have hE' : 0 < E' := by dsimp [E']; positivity
  have hDen : 1 ≤ 1 + 2 * E * s / M := le_add_of_nonneg_right (by positivity)
  have hLe : E' ≤ E := by
    dsimp only [E']
    rw [div_le_iff₀ (by positivity)]
    exact le_mul_of_one_le_right hE.le hDen
  obtain ⟨hk, hk', hp, hkp, _, hTransfer⟩ :=
    lab_four_momenta_invariants M E s E' hs0.le hs1
  have hp' : ⟪p', p'⟫ₘ = M ^ 2 :=
    (lab_recoil_on_shell_iff M E s E' hM hE hs0.le hs1).2 rfl
  have hEnergyOut : 0 < p' (Sum.inl 0) := by
    change 0 < (k + p - k') (Sum.inl 0)
    rw [Lorentz.Vector.apply_sub, Lorentz.Vector.apply_add]
    change 0 < E + M - E'
    linarith
  obtain ⟨U, hU⟩ := parton_massless_spin_pair_exists k hk (show 0 < k (Sum.inl 0) from hE)
  obtain ⟨V, hV⟩ := parton_massless_spin_pair_exists k' hk' (show 0 < k' (Sum.inl 0) from hE')
  let S := elasticMassiveSpinors M p
  let T := elasticMassiveSpinors M p'
  have hS : ElasticMassiveSpinPair M p S :=
    elastic_massive_spinors_complete M p hM (show 0 < p (Sum.inl 0) from hM) hp
  have hT : ElasticMassiveSpinPair M p' T := elastic_massive_spinors_complete M p' hM hEnergyOut hp'
  refine ⟨U, V, S, T, hU, hV, hS, hT, ?_⟩
  have hq : p' - p = k - k' := by dsimp only [p']; abel
  have hQsq : -⟪p' - p, p' - p⟫ₘ = 2 * ⟪k, k'⟫ₘ := by
    have hk0 : ⟪k, k⟫ₘ = 0 := hk
    have hk'0 : ⟪k', k'⟫ₘ = 0 := hk'
    rw [hq]
    simp only [map_sub, ContinuousLinearMap.sub_apply, Lorentz.Vector.minkowskiProduct_symm k' k]
    rw [hk0, hk'0]
    ring
  have hSpace : ⟪p' - p, p' - p⟫ₘ ≤ 0 := by
    rw [← neg_nonneg, hQsq, hTransfer]
    positivity
  have hTau : -⟪p' - p, p' - p⟫ₘ / (4 * M ^ 2) = τ := by
    rw [hQsq]
    dsimp only [τ]
    field_simp [hM.ne']
    <;> ring
  have hFlux : elasticIncidentFlux k p = 4 * M * E := by
    unfold elasticIncidentFlux
    rw [hk, zero_mul, sub_zero, hkp, Real.sqrt_sq (mul_nonneg hM.le hE.le)]
    ring
  have hNum : elasticSpinHalfBornNumerator M F₁ F₂ k k' p p' U V S T =
      (A : ℂ) * elasticLeptonTrace k k' (p + p') (p + p') +
        (GM : ℂ) ^ 2 * (elasticLeptonTrace k k' (k - k') (k - k') -
          ((2 * ⟪k, k'⟫ₘ : ℝ) : ℂ) * elasticLeptonMetricTrace k k') := by
    rw [elastic_spin_half_born_numerator_eq_trace M F₁ F₂ k k' p p' U V S T hM hp hp' hSpace
      hU hV hS hT]
    rw [hTau, hQsq, hq]
    exact elastic_transverse_target_contraction_eq_lab k k' (p + p') A GM hk hk'
  simp only [hNum, hFlux]
  exact rosenbluth_spin_half_cross_section_of_lab_kinematics α M E s GE GM hM hE hs0 hs1

end Coelestis.NuclearPhysics
