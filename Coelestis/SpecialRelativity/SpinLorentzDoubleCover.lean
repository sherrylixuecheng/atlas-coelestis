import Coelestis.SpecialRelativity.SpinLorentzContinuity
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.Covering.Quotient
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.Compact

/-!
# The spin double cover of the restricted Lorentz group (SR-14)

The Pauli homomorphism from determinant-one complex two-by-two matrices to the proper
orthochronous Lorentz group in `1+3` dimensions is a topological covering with exactly two
points in every fiber. Both groups carry the topologies induced by their matrix entries.
Physlib supplies the surjection and the sign kernel. The time-time entry of the Lorentz image
bounds the spin entries on compact sets, so the map is proper. Its discrete kernel then gives
evenly covered neighborhoods and identifies the quotient as a topological group.
-/

set_option autoImplicit false

namespace Coelestis.SpecialRelativity

open Matrix MatrixGroups Lorentz Lorentz.SL2C Set Topology

private lemma spin_lorentz_kernel :
    (toRestrictedLorentzGroup.ker : Set SL(2, ℂ)) = {1, -1} := by
  ext M
  change toRestrictedLorentzGroup M = 1 ↔ M ∈ ({1, -1} : Set SL(2, ℂ))
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff]
  exact (toLorentzGroup_eq_one_iff M).trans
    (or_congr (Subtype.ext_iff (a1 := M) (a2 := (1 : SL(2, ℂ)))).symm
      (Subtype.ext_iff (a1 := M) (a2 := (-1 : SL(2, ℂ)))).symm)

private lemma spin_lorentz_isQuotientMap : IsQuotientMap toRestrictedLorentzGroup := by
  have continuousSpin : Continuous toRestrictedLorentzGroup := spin_lorentz_map_continuous
  suffices properSpin : IsProperMap toRestrictedLorentzGroup from
    properSpin.isClosedMap.isQuotientMap continuousSpin toRestrictedLorentzGroup_surjective
  let _ : FirstCountableTopology (Matrix (Fin 1 ⊕ Fin 3) (Fin 1 ⊕ Fin 3) ℝ) :=
    inferInstanceAs (FirstCountableTopology ((Fin 1 ⊕ Fin 3) → (Fin 1 ⊕ Fin 3) → ℝ))
  let _ : FirstCountableTopology (LorentzGroup 3) :=
    LorentzGroup.isClosedEmbedding_val.isEmbedding.firstCountableTopology
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuousSpin, fun K compactK => ?_⟩
  let timeEntry (Λ : LorentzGroup.restricted 3) := Λ.1.1 (Sum.inl 0) (Sum.inl 0)
  have continuousMatrix : Continuous (fun Λ : LorentzGroup.restricted 3 => Λ.1.1) :=
    LorentzGroup.isClosedEmbedding_val.continuous.comp continuous_subtypeVal
  have continuousTime : Continuous timeEntry :=
    continuousMatrix.matrix_elem (Sum.inl 0) (Sum.inl 0)
  obtain ⟨bound, hBound⟩ := compactK.bddAbove_image continuousTime.continuousOn
  let radius : ℝ := max 1 (2 * bound)
  have hRadius : 1 ≤ radius := le_max_left _ _
  let boundedMatrices : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
    (Metric.closedBall (0 : ℂ) radius).matrix
  have hCompact : IsCompact ((fun M : SL(2, ℂ) => M.1) ⁻¹' boundedMatrices) :=
    SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage
      (isCompact_closedBall (0 : ℂ) radius).matrix
  refine hCompact.of_isClosed_subset (compactK.isClosed.preimage continuousSpin) ?_
  intro M hM
  change ∀ i j : Fin 2, M.1 i j ∈ Metric.closedBall (0 : ℂ) radius
  intro i j
  rw [Metric.mem_closedBall, dist_zero_right]
  have hTime : timeEntry (toRestrictedLorentzGroup M) ≤ bound :=
    hBound ⟨toRestrictedLorentzGroup M, hM, rfl⟩
  change (toLorentzGroup M).1 (Sum.inl 0) (Sum.inl 0) ≤ bound at hTime
  rw [toLorentzGroup_inl_inl] at hTime
  have hSq : ‖M.1 i j‖ ^ 2 ≤ 2 * bound := by
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one] <;>
      nlinarith [sq_nonneg ‖M.1 0 0‖, sq_nonneg ‖M.1 0 1‖,
        sq_nonneg ‖M.1 1 0‖, sq_nonneg ‖M.1 1 1‖]
  by_contra! h
  have hSquare := mul_le_mul_of_nonneg_left hRadius (norm_nonneg (M.1 i j))
  have hStrict := mul_lt_mul_of_pos_left h (show 0 < ‖M.1 i j‖ by linarith)
  have hBoundRadius : 2 * bound ≤ radius := le_max_right _ _
  nlinarith

/-- Each Lorentz transformation has two distinct lifts, related by sign. -/
theorem spin_lorentz_map_two_point_fiber (Λ : LorentzGroup.restricted 3) :
    ∃ M : SL(2, ℂ), M ≠ -M ∧ toRestrictedLorentzGroup ⁻¹' {Λ} = {M, -M} := by
  obtain ⟨M, hM⟩ := toRestrictedLorentzGroup_surjective Λ
  have negOneMul (N : SL(2, ℂ)) : (-1 : SL(2, ℂ)) * N = -N := by
    apply Subtype.ext
    change (-(1 : Matrix (Fin 2) (Fin 2) ℂ)) * N.1 = -N.1
    rw [Matrix.neg_mul, Matrix.one_mul]
  have oneNeNegOne : (1 : SL(2, ℂ)) ≠ -1 := by
    intro eq
    have eqEntry := congrArg (fun N : SL(2, ℂ) => N.1 0 0) eq
    norm_num [SpecialLinearGroup.coe_neg, Matrix.one_apply] at eqEntry
  refine ⟨M, fun eq => oneNeNegOne (mul_right_cancel
    ((one_mul M).trans (eq.trans (negOneMul M).symm))), ?_⟩
  ext N
  change toRestrictedLorentzGroup N ∈ ({Λ} : Set (LorentzGroup.restricted 3)) ↔ _
  rw [Set.mem_singleton_iff, ← hM, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hImage : toRestrictedLorentzGroup N = toRestrictedLorentzGroup M ↔
      N * M⁻¹ ∈ (toRestrictedLorentzGroup.ker : Set SL(2, ℂ)) := by
    change _ ↔ toRestrictedLorentzGroup (N * M⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
  rw [hImage, spin_lorentz_kernel, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, one_mul, negOneMul]

/-- Each restricted Lorentz transformation has an evenly covered neighborhood. -/
theorem spin_lorentz_map_isCoveringMap : IsCoveringMap toRestrictedLorentzGroup := by
  have finiteKernel : (toRestrictedLorentzGroup.ker : Set SL(2, ℂ)).Finite := by
    rw [spin_lorentz_kernel]
    exact (Set.finite_singleton _).insert _
  exact (spin_lorentz_isQuotientMap.isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    finiteKernel.isDiscrete).isCoveringMap

/-- The quotient by the sign kernel is canonically isomorphic as a topological group. -/
theorem spin_lorentz_quotient_topological_group :
    ∃ e : (SL(2, ℂ) ⧸ toRestrictedLorentzGroup.ker) ≃ₜ* LorentzGroup.restricted 3,
      ∀ M : SL(2, ℂ), e (QuotientGroup.mk M) = toRestrictedLorentzGroup M := by
  let e := QuotientGroup.quotientKerEquivOfSurjective _ toRestrictedLorentzGroup_surjective
  have lift (M : SL(2, ℂ)) : e (QuotientGroup.mk M) = toRestrictedLorentzGroup M := rfl
  refine ⟨{ toMulEquiv := e
            continuous_toFun := ?_
            continuous_invFun := ?_ }, lift⟩
  · exact (QuotientGroup.isQuotientMap_mk toRestrictedLorentzGroup.ker).continuous_iff.mpr
      spin_lorentz_map_continuous
  · refine spin_lorentz_isQuotientMap.continuous_iff.mpr ?_
    have eq : (e.symm : LorentzGroup.restricted 3 → _) ∘ toRestrictedLorentzGroup =
        QuotientGroup.mk := funext fun M => by
      change e.symm (toRestrictedLorentzGroup M) = QuotientGroup.mk M
      rw [← lift, e.symm_apply_apply]
    change Continuous ((e.symm : LorentzGroup.restricted 3 → _) ∘ toRestrictedLorentzGroup)
    rw [eq]
    exact (QuotientGroup.isQuotientMap_mk toRestrictedLorentzGroup.ker).continuous

end Coelestis.SpecialRelativity
