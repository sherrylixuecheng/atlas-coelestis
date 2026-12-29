import Coelestis.Electromagnetism.RetardedMaxwellTensorAssembly
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! # EL-08 · Arbitrary past-compact Maxwell tensors in vacuum -/

set_option autoImplicit false

open Coelestis.Electromagnetism Electromagnetism Minkowski SpaceTime minkowskiMatrix
  realLorentzTensor TensorSpecies Tensor TensorProduct Tensorial
open scoped ContDiff

private def unitSpace : FreeSpace := ⟨1, 1, by norm_num, by norm_num⟩

private lemma zero_component (μ ν : Fin 1 ⊕ Fin 1) :
    maxwellTensorComponent (0 : SpaceTime 1 → Lorentz.Vector 1 ⊗[ℝ] Lorentz.Vector 1) μ ν = 0 := by
  funext x
  simp only [maxwellTensorComponent, Pi.zero_apply, LinearEquiv.map_zero, LinearMap.map_zero]

/-- In vacuum any smooth past-compact skew tensor satisfying the divergence
and cyclic equations vanishes, independently of whether a potential has
been supplied. The zero tensor realizes this support class. -/
example (G : SpaceTime 1 → Lorentz.Vector 1 ⊗[ℝ] Lorentz.Vector 1)
    (hSmooth : ∀ μ ν, ContDiff ℝ ∞ (maxwellTensorComponent G μ ν))
    (hSkew : ∀ μ ν x, maxwellTensorComponent G μ ν x = -maxwellTensorComponent G ν μ x)
    (hPast : ∀ μ ν, (causalRelation 1).IsPastCompact (tsupport (maxwellTensorComponent G μ ν)))
    (hDiv : ∀ ν x, ∑ μ, ∂_ μ (maxwellTensorComponent G μ ν) x = 0)
    (hCyclic : ∀ κ μ ν x, η κ κ * ∂_ κ (maxwellTensorComponent G μ ν) x +
      η μ μ * ∂_ μ (maxwellTensorComponent G ν κ) x +
      η ν ν * ∂_ ν (maxwellTensorComponent G κ μ) x = 0) : G = 0 := by
  let J : LorentzCurrentDensity 1 := 0
  have hJ : ContDiff ℝ ∞ J := contDiff_const
  have hJPC : (causalRelation 1).IsPastCompact (tsupport J) := by
    simpa [J] using (causalRelation 1).isPastCompact_empty
  have hConserved (x : SpaceTime 1) : ∑ μ, ∂_ μ (fun y => J y μ) x = 0 := by
    simp [J, SpaceTime.deriv_const]
  obtain ⟨F, _, _, _, _, _, hUnique⟩ :=
    retarded_maxwell_tensor_exists_unique unitSpace J hJ hJPC hConserved
  have hG := hUnique G hSmooth hSkew hPast (by simpa [J] using hDiv) hCyclic
  have hZero := hUnique 0
    (fun μ ν => by rw [zero_component]; exact contDiff_const)
    (by simp [zero_component])
    (by simp [zero_component, (causalRelation 1).isPastCompact_empty])
    (by simp [zero_component, J, SpaceTime.deriv_eq])
    (by simp [zero_component, SpaceTime.deriv_eq])
  exact hG.trans hZero.symm

private noncomputable def switchedCurrent : LorentzCurrentDensity 1 :=
  fun x => Real.smoothTransition (x (Sum.inl 0)) • Lorentz.Vector.basis (Sum.inr 0)

private lemma switchedCurrent_time (x : SpaceTime 1) : switchedCurrent x (Sum.inl 0) = 0 := by
  simp [switchedCurrent, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]

private lemma switchedCurrent_space (x : SpaceTime 1) :
    switchedCurrent x (Sum.inr 0) = Real.smoothTransition (x (Sum.inl 0)) := by
  simp [switchedCurrent, Lorentz.Vector.apply_smul, Lorentz.Vector.basis_apply]

private lemma switchedCurrent_pastCompact :
    (causalRelation 1).IsPastCompact (tsupport switchedCurrent) := by
  let t := Lorentz.Vector.coordCLM (d := 1) (Sum.inl 0)
  have hTime : tsupport switchedCurrent ⊆ {x | 0 ≤ t x} := by
    apply closure_minimal _ (isClosed_le continuous_const t.continuous)
    intro x hx
    change 0 ≤ x (Sum.inl 0)
    by_contra! hNeg
    exact hx (by simp [switchedCurrent, Real.smoothTransition.zero_of_nonpos hNeg.le])
  intro K hK
  obtain ⟨B, hB, hBound⟩ := hK.isBounded.exists_pos_norm_le
  let E := Lorentz.Vector.equivPi 1
  let K' : Set (SpaceTime 1) := E.symm '' Metric.closedBall (0 : Fin 1 ⊕ Fin 1 → ℝ) (2 * B)
  have hK' : IsCompact K' := (isCompact_closedBall _ _).image E.symm.continuous
  apply hK'.of_isClosed_subset ((isClosed_tsupport _).inter (isClosed_causalPast hK))
  rintro q ⟨hq, p, hp, hqp⟩
  refine ⟨E q, ?_, E.symm_apply_apply q⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change |q i| ≤ 2 * B
  have hq0 : 0 ≤ q (Sum.inl 0) := hTime hq
  have hCausal := (causallyFollows_iff_norm q p).mp hqp
  change ‖(p - q).spatialPart‖ ≤ p (Sum.inl 0) - q (Sum.inl 0) at hCausal
  have hp0 := (Lorentz.Vector.abs_component_le_norm p (Sum.inl 0)).trans (hBound p hp)
  cases i with
  | inl i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [abs_of_nonneg hq0]
    linarith [norm_nonneg (p - q).spatialPart, (abs_le.mp hp0).2]
  | inr i =>
    have hd : |p (Sum.inr i) - q (Sum.inr i)| ≤ ‖(p - q).spatialPart‖ := by
      simpa only [Real.norm_eq_abs, Lorentz.Vector.apply_sub] using
        PiLp.norm_apply_le (p - q).spatialPart i
    have hpi := (Lorentz.Vector.abs_component_le_norm p (Sum.inr i)).trans (hBound p hp)
    have hqi : |q (Sum.inr i)| ≤ |q (Sum.inr i) - p (Sum.inr i)| + |p (Sum.inr i)| := by
      simpa only [sub_add_cancel] using abs_add_le (q (Sum.inr i) - p (Sum.inr i)) (p (Sum.inr i))
    rw [abs_sub_comm] at hqi
    linarith [(abs_le.mp hp0).2]

/-- At unit time the switched spatial current is one. With unit permeability
the divergence of the retarded native tensor has exactly that spatial
component. -/
example :
    ∃ F : SpaceTime 1 → Lorentz.Vector 1 ⊗[ℝ] Lorentz.Vector 1,
      (∑ μ, ∂_ μ (maxwellTensorComponent F μ (Sum.inr 0))
        (Lorentz.Vector.basis (Sum.inl 0))) = 1 := by
  let t := Lorentz.Vector.coordCLM (d := 1) (Sum.inl 0)
  have hSmooth : ContDiff ℝ ∞ switchedCurrent :=
    (Real.smoothTransition.contDiff.comp t.contDiff).smul contDiff_const
  have hConserved : ∀ x, ∑ μ, ∂_ μ (fun y => switchedCurrent y μ) x = 0 := by
    intro x
    rw [Fintype.sum_sum_type, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [switchedCurrent_time, switchedCurrent_space, SpaceTime.deriv_const, Pi.zero_apply,
      zero_add]
    change fderiv ℝ (Real.smoothTransition ∘ t) x (Lorentz.Vector.basis (Sum.inr 0)) = 0
    have hTransition : Differentiable ℝ Real.smoothTransition :=
      (Real.smoothTransition.contDiff (n := ⊤)).differentiable (by simp)
    rw [fderiv_comp _ hTransition.differentiableAt t.differentiableAt,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.fderiv]
    simp [t, Lorentz.Vector.coordCLM_apply, Lorentz.Vector.basis_apply]
  obtain ⟨F, _, _, _, hDiv, _, _⟩ :=
    retarded_maxwell_tensor_exists_unique unitSpace switchedCurrent hSmooth
      switchedCurrent_pastCompact hConserved
  refine ⟨F, ?_⟩
  rw [hDiv (Sum.inr 0), switchedCurrent_space]
  change 1 * Real.smoothTransition ((Lorentz.Vector.basis (d := 1) (Sum.inl 0)) (Sum.inl 0)) = 1
  rw [one_mul]
  apply Real.smoothTransition.one_of_one_le
  simp [Lorentz.Vector.basis_apply]
